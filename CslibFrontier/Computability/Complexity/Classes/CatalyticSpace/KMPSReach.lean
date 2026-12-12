/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.KMPSStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# KMPS reachability core, startup parameter phase, and bit-slice operations

Establishes the foundational reachability judgment (`KMPSReaches`), parameter inequalities
(`kmpsParams_props`, `kmpsParams_bounds`), projection-free
`KMPSState.Bounded` update/accessor lemmas, global physical head alignment (`reaches_align`,
`kmpsSingle_aligned`, `reaches_align_step`), startup parameter computation (`reaches_init`,
modes `0..4`), and catalytic bit-slice read/write subroutines (`reaches_readBits`,
`reaches_writeBits`, modes `14..17`).

Consumed by `KMPSTour.lean`, `KMPSQuery.lean`, `KMPSMatrix.lean`, and `CompressOrCompute.lean`.

## Main definitions

* `Cslib.Complexity.CatalyticStep.kmpsParams`: exact parameter record computed during Phase 0.
* `Cslib.Complexity.CatalyticStep.catSlice`, `Cslib.Complexity.CatalyticStep.readBitsVal`:
  catalytic bit-slice views and little-endian value extraction.
* `Cslib.Complexity.CatalyticStep.nodeOf`, `Cslib.Complexity.CatalyticStep.valOf`: encoding between
  `Option (Fin W)` forest nodes and natural numbers.
* `Cslib.Complexity.CatalyticStep.kmpsCfg`, `Cslib.Complexity.CatalyticStep.KMPSReaches`: running
  configuration and bounded macro-step reachability judgment for `kmpsStepMachine`.

## Main results

* `Cslib.Complexity.CatalyticStep.reaches_align`, `Cslib.Complexity.CatalyticStep.reaches_init`:
  head alignment and Phase 0 startup parameter computation.
* `Cslib.Complexity.CatalyticStep.reaches_readBits`,
  `Cslib.Complexity.CatalyticStep.reaches_writeBits`: catalytic bit-slice read/clear and XOR-write.
-/

public section

namespace Cslib.Complexity.CatalyticStep

open Cslib.Complexity
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeMachine

/-! ### Exact computed parameters, catalytic-slice views, and reachability judgment -/

/-- Exact parameter record computed by Phase 0 (`modes 0..4`) on input `w`. -/
@[expose] def kmpsParams {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) (w : List Bool) : KMPSParams :=
  let n := w.length
  let s := dM * (Nat.log2 n + 1)
  let c := pM.eval n
  let pow3 := pow3Window s
  let wCard := ptmWCard k (Fintype.card State) n s c
  let b := Nat.clog 2 (wCard + 1) + 1
  let kThr := 2 ^ (2 * b)
  let mSteps := c / b + 2
  let dPow := Nat.clog 2 (kThr + 1)
  let lPow := 2 ^ dPow
  let bitW := ptmBitWidth kThr
  let extraBase := c + mSteps * b
  let initCode := initCleanCode (k := k) eS n s c M.initial
  ⟨n, s, c, pow3, wCard, b, kThr, mSteps, dPow, lPow, bitW, extraBase, initCode⟩

theorem kmpsParams_s_eq {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) (w : List Bool) :
    (kmpsParams M eS dM pM w).s = dM * (Nat.log2 w.length + 1) := rfl

theorem kmpsParams_c_eq {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) (w : List Bool) :
    (kmpsParams M eS dM pM w).c = pM.eval w.length := rfl

theorem kmpsParams_wCard_eq {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) (w : List Bool) :
    (kmpsParams M eS dM pM w).wCard =
      ptmWCard k (Fintype.card State) w.length (kmpsParams M eS dM pM w).s
        (kmpsParams M eS dM pM w).c := rfl

theorem kmpsParams_kThr_eq {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) (w : List Bool) :
    (kmpsParams M eS dM pM w).kThr = 2 ^ (2 * (kmpsParams M eS dM pM w).b) := rfl

theorem kmpsParams_mSteps_pos {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) (w : List Bool) :
    0 < (kmpsParams M eS dM pM w).mSteps :=
  Nat.succ_pos _

theorem kmpsParams_dPow_eq {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) (w : List Bool) :
    (kmpsParams M eS dM pM w).dPow = Nat.clog 2 ((kmpsParams M eS dM pM w).kThr + 1) := rfl

theorem kmpsParams_lPow_eq {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) (w : List Bool) :
    (kmpsParams M eS dM pM w).lPow = 2 ^ (kmpsParams M eS dM pM w).dPow := rfl

theorem kmpsParams_bitW_eq {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) (w : List Bool) :
    (kmpsParams M eS dM pM w).bitW = ptmBitWidth (kmpsParams M eS dM pM w).kThr := rfl

theorem kmpsParams_extraBase_eq {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) (w : List Bool) :
    (kmpsParams M eS dM pM w).extraBase =
      (kmpsParams M eS dM pM w).c +
        (kmpsParams M eS dM pM w).mSteps * (kmpsParams M eS dM pM w).b := rfl

theorem kmpsParams_initCode_eq {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) (w : List Bool) :
    (kmpsParams M eS dM pM w).initCode =
      initCleanCode (k := k) eS w.length (kmpsParams M eS dM pM w).s
        (kmpsParams M eS dM pM w).c M.initial := rfl

/-- Extract the `c`-bit slice starting at `off` from `cat : List Bool`. -/
@[expose] def catSlice (cat : List Bool) (off c : ℕ) : Fin c → Bool :=
  fun i => cat.getD (off + i.val) false

/-- Binary value of the `len`-bit slice starting at `off` in `cat` (LSB first). -/
@[expose] def readBitsVal (cat : List Bool) (off : ℕ) : ℕ → ℕ
  | 0 => 0
  | len + 1 => readBitsVal cat off len + if cat.getD (off + len) false then 2 ^ len else 0

/-- Decode a node index `n ≤ W` (`0` = super-root `none`, `w + 1` = `some ⟨w, _⟩`). -/
@[expose] def nodeOf (W n : ℕ) (hn : n ≤ W) : Option (Fin W) :=
  if h : n = 0 then none else some ⟨n - 1, by omega⟩

/-- Encode an `Option (Fin W)` node back to `ℕ` (`none ↦ 0`, `some v ↦ v.val + 1`). -/
@[expose] def valOf {W : ℕ} : Option (Fin W) → ℕ
  | none => 0
  | some v => v.val + 1

theorem valOf_le {W : ℕ} (o : Option (Fin W)) : valOf o ≤ W := by
  cases o with
  | none => exact Nat.zero_le _
  | some v => exact v.isLt

theorem nodeOf_valOf {W : ℕ} (o : Option (Fin W)) :
    nodeOf W (valOf o) (valOf_le o) = o := by
  cases o with
  | none => rfl
  | some v => simp [nodeOf, valOf]

theorem valOf_nodeOf {W n : ℕ} (hn : n ≤ W) : valOf (nodeOf W n hn) = n := by
  unfold nodeOf
  split_ifs with h
  · exact h.symm
  · dsimp only [valOf]
    omega

/-- Running configuration of `kmpsStepMachine` with binary catalytic tape `cat` whose physical
heads agree with `st.head.inPos` and `st.head.catPos`. -/
@[expose] def kmpsCfg (w : List Bool) (st : KMPSState) (hin : st.head.inPos < w.length + 2)
    (cat : List Bool) : CatalyticStepCfg KMPSState w where
  state := some st
  out := none
  inPos := ⟨st.head.inPos, hin⟩
  catTape := catalyticTape cat
  catPos := (st.head.catPos : ℤ)

/-- Compositional reachability judgment for `kmpsStepMachine`: `c₁` reaches `c₂` in `T` macro-steps
with every intermediate clean state (`t < T`) bounded by `B` and `0 ≤ catPos ≤ cTot` throughout. -/
@[expose] def KMPSReaches {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) (w : List Bool) (B cTot : ℕ)
    (c₁ c₂ : CatalyticStepCfg KMPSState w) : Prop :=
  ∃ T : ℕ,
    ((kmpsStepMachine M eS dM pM).macroStep w)^[T] c₁ = c₂ ∧
    (∀ t < T, ∃ st,
      (((kmpsStepMachine M eS dM pM).macroStep w)^[t] c₁).state = some st ∧
      (((kmpsStepMachine M eS dM pM).macroStep w)^[t] c₁).out = none ∧
      st.Bounded B) ∧
    (∀ t ≤ T,
      0 ≤ (((kmpsStepMachine M eS dM pM).macroStep w)^[t] c₁).catPos ∧
      (((kmpsStepMachine M eS dM pM).macroStep w)^[t] c₁).catPos ≤ cTot)

section ReachHelpers

variable {k : ℕ} {State : Type} [Fintype State]
  {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
  {dM : ℕ} {pM : Polynomial ℕ} {w : List Bool} {B cTot : ℕ}

theorem KMPSReaches.refl {c : CatalyticStepCfg KMPSState w}
    (h0 : 0 ≤ c.catPos) (h1 : c.catPos ≤ cTot) :
    KMPSReaches M eS dM pM w B cTot c c :=
  ⟨0, rfl, fun _ ht => absurd ht (Nat.not_lt_zero _), fun t ht => by
    obtain rfl : t = 0 := Nat.eq_zero_of_le_zero ht
    exact ⟨h0, h1⟩⟩

theorem KMPSReaches.trans {c₁ c₂ c₃ : CatalyticStepCfg KMPSState w}
    (h₁ : KMPSReaches M eS dM pM w B cTot c₁ c₂)
    (h₂ : KMPSReaches M eS dM pM w B cTot c₂ c₃) :
    KMPSReaches M eS dM pM w B cTot c₁ c₃ := by
  obtain ⟨T₁, hE₁, hB₁, hP₁⟩ := h₁
  obtain ⟨T₂, hE₂, hB₂, hP₂⟩ := h₂
  refine ⟨T₁ + T₂, ?_, ?_, ?_⟩
  · rw [add_comm, Function.iterate_add_apply, hE₁, hE₂]
  · intro t ht
    by_cases hlt : t < T₁
    · exact hB₁ t hlt
    · have hEq : t = (t - T₁) + T₁ := by omega
      rw [hEq, Function.iterate_add_apply, hE₁]
      exact hB₂ (t - T₁) (by omega)
  · intro t ht
    by_cases hle : t ≤ T₁
    · exact hP₁ t hle
    · have hEq : t = (t - T₁) + T₁ := by omega
      rw [hEq, Function.iterate_add_apply, hE₁]
      exact hP₂ (t - T₁) (by omega)

theorem KMPSReaches.single {c₁ c₂ : CatalyticStepCfg KMPSState w} {st : KMPSState}
    (hstep : (kmpsStepMachine M eS dM pM).macroStep w c₁ = c₂)
    (hst : c₁.state = some st) (hout : c₁.out = none) (hB : st.Bounded B)
    (h0₁ : 0 ≤ c₁.catPos) (h1₁ : c₁.catPos ≤ cTot)
    (h0₂ : 0 ≤ c₂.catPos) (h1₂ : c₂.catPos ≤ cTot) :
    KMPSReaches M eS dM pM w B cTot c₁ c₂ := by
  refine ⟨1, by simpa using hstep, fun t ht => ?_, fun t ht => ?_⟩
  · obtain rfl : t = 0 := by omega
    exact ⟨st, hst, hout, hB⟩
  · rcases Nat.eq_zero_or_pos t with rfl | hpos
    · exact ⟨h0₁, h1₁⟩
    · obtain rfl : t = 1 := by omega
      simpa [hstep] using ⟨h0₂, h1₂⟩

private theorem KMPSReaches.kmpsSingle {st st' : KMPSState} {hin : st.head.inPos < w.length + 2}
    {hin' : st'.head.inPos < w.length + 2} {cat cat' : List Bool}
    (hstep : (kmpsStepMachine M eS dM pM).macroStep w (kmpsCfg w st hin cat) =
      kmpsCfg w st' hin' cat')
    (hB : st.Bounded B) (hc₁ : st.head.catPos ≤ cTot) (hc₂ : st'.head.catPos ≤ cTot) :
    KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' hin' cat') :=
  KMPSReaches.single hstep rfl rfl hB (Int.natCast_nonneg _) (Int.ofNat_le.mpr hc₁)
    (Int.natCast_nonneg _) (Int.ofNat_le.mpr hc₂)

private theorem kmpsCfg_ext {st₁ st₂ : KMPSState} {hin₁ : st₁.head.inPos < w.length + 2}
    {hin₂ : st₂.head.inPos < w.length + 2} {cat₁ cat₂ : List Bool}
    (hs : st₁ = st₂) (hc : cat₁ = cat₂) :
    kmpsCfg w st₁ hin₁ cat₁ = kmpsCfg w st₂ hin₂ cat₂ := by
  subst hs
  subst hc
  rfl

private theorem moveInputPos_stay {n : ℕ} (p : Fin (n + 2)) :
    moveInputPos p StepDir.stay.toSign = p := by
  apply Fin.ext
  simp [moveInputPos, StepDir.toSign, p.isLt]

private theorem moveInputPos_right {n p : ℕ} (hp : p + 1 < n + 2) :
    moveInputPos ⟨p, by omega⟩ StepDir.right.toSign = ⟨p + 1, hp⟩ := by
  apply Fin.ext
  have hcast : ((p : ℤ) + 1).toNat = p + 1 := by omega
  simp [moveInputPos, StepDir.toSign, hcast, hp]

private theorem moveInputPos_left {n p : ℕ} (hpos : 0 < p) (hp : p < n + 2) :
    moveInputPos ⟨p, hp⟩ StepDir.left.toSign = ⟨p - 1, by omega⟩ := by
  apply Fin.ext
  have hcast : ((p : ℤ) + (-1 : ℤ)).toNat = p - 1 := by omega
  simp [moveInputPos, StepDir.toSign, SignType.cast, hcast, show p - 1 < n + 2 by omega]

theorem catalyticTape_at_nat {cat : List Bool} {j : ℕ} (hj : j < cat.length) :
    catalyticTape cat (j : ℤ) = some (cat.getD j false) := by
  simp [catalyticTape, List.getD_eq_getElem?_getD, hj]

private theorem flipCell_catalyticTape_ite (cat : List Bool) (j : ℕ) (fl : Bool) :
    (if fl then flipCell (catalyticTape cat) (j : ℤ) else catalyticTape cat) =
      catalyticTape (if fl then flipBitList cat j else cat) := by
  cases fl <;> simp [catalyticTape_flipBitList]

theorem length_ite_flipBitList (cat : List Bool) (j : ℕ) (fl : Bool) :
    (if fl then flipBitList cat j else cat).length = cat.length := by
  cases fl <;> simp

theorem getD_ite_flipBitList {cat : List Bool} {idx j : ℕ} {fl : Bool} (hidx : idx < cat.length) :
    (if fl then flipBitList cat idx else cat).getD j false =
      if j = idx then (cat.getD j false) ^^ fl else cat.getD j false := by
  cases fl
  · simp
  · simp only [↓reduceIte, getD_flipBitList hidx]
    by_cases h : j = idx
    · subst h
      simp
    · simp [h]

theorem list_eq_of_length_and_getD {l₁ l₂ : List Bool} (hlen : l₁.length = l₂.length)
    (hget : ∀ j < l₁.length, l₁.getD j false = l₂.getD j false) : l₁ = l₂ := by
  refine List.ext_getElem hlen fun i hi₁ hi₂ => ?_
  have h := hget i hi₁
  simpa [List.getD_eq_getElem?_getD, hi₁, hi₂] using h

theorem flipBitList_flipBitList {cat : List Bool} {idx : ℕ} (hidx : idx < cat.length) :
    flipBitList (flipBitList cat idx) idx = cat := by
  refine list_eq_of_length_and_getD (by simp) fun j hj => ?_
  rw [getD_flipBitList (by simpa using hidx)]
  by_cases hjc : j = idx
  · subst hjc
    rw [ite_eq_left rfl, getD_flipBitList hidx, ite_eq_left rfl]
    simp
  · rw [ite_eq_right hjc, getD_flipBitList hidx, ite_eq_right hjc]

theorem list_eq_of_slice_and_outside {cat cat' : List Bool} {off c cTot : ℕ}
    (hlen : cat.length = cTot) (hlen' : cat'.length = cTot)
    (hslice : catSlice cat' off c = catSlice cat off c)
    (hout : ∀ j < cTot, (j < off ∨ off + c ≤ j) → cat'.getD j false = cat.getD j false) :
    cat' = cat := by
  refine list_eq_of_length_and_getD (hlen'.trans hlen.symm) fun j hj => ?_
  rw [hlen'] at hj
  by_cases hinS : off ≤ j ∧ j < off + c
  · have hget := congrFun hslice ⟨j - off, by omega⟩
    dsimp only [catSlice] at hget
    rwa [show off + (j - off) = j by omega] at hget
  · exact hout j hj (by omega)

theorem readBitsVal_lt (cat : List Bool) (off : ℕ) :
    ∀ len : ℕ, readBitsVal cat off len < 2 ^ len
  | 0 => by simp [readBitsVal]
  | len + 1 => by
    have ih := readBitsVal_lt cat off len
    simp only [readBitsVal, pow_succ]
    cases cat.getD (off + len) false <;> simp <;> omega

theorem testBit_readBitsVal (cat : List Bool) (off : ℕ) :
    ∀ (len i : ℕ), (readBitsVal cat off len).testBit i =
      if i < len then cat.getD (off + i) false else false
  | 0, i => by simp [readBitsVal]
  | len + 1, i => by
    have hlt := readBitsVal_lt cat off len
    simp only [readBitsVal]
    by_cases hi : i < len
    · have hadd : (readBitsVal cat off len +
          if cat.getD (off + len) false then 2 ^ len else 0).testBit i =
          (readBitsVal cat off len).testBit i := by
        cases cat.getD (off + len) false
        · simp
        · simp only [↓reduceIte, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
          have hpow : 2 ^ len = 2 ^ i * (2 * 2 ^ (len - i - 1)) := by
            rw [← pow_succ', ← pow_add]
            congr 1
            omega
          rw [hpow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i), Nat.add_mul_mod_self_left]
      rw [hadd, testBit_readBitsVal cat off len i]
      simp [hi, show i < len + 1 by omega]
    · by_cases heq : i = len
      · subst heq
        simp only [Nat.lt_succ_self, ↓reduceIte]
        cases hb : cat.getD (off + i) false
        · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
          exact Nat.testBit_lt_two_pow hlt
        · simp only [↓reduceIte, Nat.testBit, Nat.shiftRight_eq_div_pow]
          have hdiv : (readBitsVal cat off i + 2 ^ i) / 2 ^ i = 1 :=
            Nat.div_eq_of_lt_le (by omega) (by rw [show 1 + 1 = 2 from rfl, two_mul]; omega)
          rw [hdiv]
          rfl
      · have hgt : len + 1 ≤ i := by omega
        simp only [show ¬i < len + 1 by omega, ↓reduceIte]
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (readBitsVal_lt cat off (len + 1))
          (Nat.pow_le_pow_right (by decide) hgt))

end ReachHelpers

/-! ### Projection-free `KMPSState.Bounded` update/accessor helpers and `kmpsParams` inequalities -/

theorem KMPSState.Bounded.with_head {st : KMPSState} {B m ip ti cp tc : ℕ} (h : st.Bounded B)
    (h1 : m ≤ B) (h2 : ip ≤ B) (h3 : ti ≤ B) (h4 : cp ≤ B) (h5 : tc ≤ B) :
    ({ st with head := ⟨m, ip, ti, cp, tc⟩ } : KMPSState).Bounded B := by
  rcases h with ⟨_, _, _, _, _, rest⟩
  exact ⟨h1, h2, h3, h4, h5, rest⟩

theorem KMPSState.Bounded.with_head_mode {st : KMPSState} {B m : ℕ} (h : st.Bounded B)
    (hm : m ≤ B) :
    ({ st with head := { st.head with mode := m } } : KMPSState).Bounded B := by
  rcases h with ⟨_, h2, h3, h4, h5, rest⟩
  exact ⟨hm, h2, h3, h4, h5, rest⟩

theorem KMPSState.Bounded.with_head_align {st : KMPSState} {B : ℕ} (h : st.Bounded B) :
    ({ st with head := { st.head with inPos := st.head.tgtIn, catPos := st.head.tgtCat } } :
      KMPSState).Bounded B := by
  rcases h with ⟨h1, _, h3, _, h5, rest⟩
  exact ⟨h1, h3, h3, h5, h5, rest⟩

theorem KMPSState.Bounded.with_comp {st : KMPSState} {B ct ao bi : ℕ} {ib an : Bool}
    (h : st.Bounded B) (h1 : ct ≤ B) (h2 : ao ≤ B) (h3 : bi ≤ B) :
    ({ st with comp := ⟨ct, ao, bi, ib, an⟩ } : KMPSState).Bounded B := by
  rcases h with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
    _, _, _, rest⟩
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
    h1, h2, h3, rest⟩

theorem KMPSState.Bounded.with_tour {st : KMPSState} {B nd si rt sp cn gl lr : ℕ}
    {fw dr su : Bool} (h : st.Bounded B) (h1 : nd ≤ B) (h2 : si ≤ B) (h3 : rt ≤ B)
    (h4 : sp ≤ B) (h5 : cn ≤ B) (h6 : gl ≤ B) (h7 : lr ≤ B) :
    ({ st with tour := ⟨fw, nd, dr, su, si, rt, sp, cn, gl, lr⟩ } : KMPSState).Bounded B := by
  rcases h with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
    a19, a20, a21, _, _, _, _, _, _, _, rest⟩
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
    a19, a20, a21, h1, h2, h3, h4, h5, h6, h7, rest⟩

theorem KMPSState.Bounded.with_bits {st : KMPSState} {B of ln ix ac p2 rt : ℕ} {cl : Bool}
    (h : st.Bounded B) (h1 : of ≤ B) (h2 : ln ≤ B) (h3 : ix ≤ B) (h4 : ac ≤ B) (h5 : p2 ≤ B)
    (h6 : rt ≤ B) :
    ({ st with bits := ⟨of, ln, ix, ac, p2, cl, rt⟩ } : KMPSState).Bounded B := by
  rcases h with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
    a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, _, _, _, _, _, _, rest⟩
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
    a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, h1, h2, h3, h4, h5, h6, rest⟩

theorem KMPSState.Bounded.with_query {st : KMPSState} {B qu qv qva sn ss sc : ℕ} {cn sf : Bool}
    (h : st.Bounded B) (h1 : qu ≤ B) (h2 : qv ≤ B) (h3 : qva ≤ B) (h4 : sn ≤ B) (h5 : ss ≤ B)
    (h6 : sc ≤ B) :
    ({ st with query := ⟨qu, qv, qva, cn, sn, ss, sf, sc⟩ } : KMPSState).Bounded B := by
  rcases h with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
    a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34,
    _, _, _, _, _, _, rest⟩
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
    a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34,
    h1, h2, h3, h4, h5, h6, rest⟩

theorem KMPSState.Bounded.with_stream {st : KMPSState} {B is jb : ℕ}
    {tb cr sl bt sh ps : Bool} (h : st.Bounded B) (h1 : is ≤ B) (h2 : jb ≤ B) :
    ({ st with stream := ⟨is, jb, tb, cr, sl, bt, sh, ps⟩ } : KMPSState).Bounded B := by
  rcases h with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
    a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34,
    a35, a36, a37, a38, a39, a40, _, _, rest⟩
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
    a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34,
    a35, a36, a37, a38, a39, a40, h1, h2, rest⟩

theorem KMPSState.Bounded.with_pow {st : KMPSState} {B sk sl ds rA rB pu pv pw bi bj : ℕ}
    {sg : Bool} (h : st.Bounded B) (h1 : sk ≤ B) (h2 : sl ≤ B) (h3 : ds ≤ B) (h4 : rA ≤ B)
    (h5 : rB ≤ B) (h6 : pu ≤ B) (h7 : pv ≤ B) (h8 : pw ≤ B) (h9 : bi ≤ B) (h10 : bj ≤ B) :
    ({ st with pow := ⟨sk, sl, ds, rA, rB, sg, pu, pv, pw, bi, bj⟩ } : KMPSState).Bounded B := by
  rcases h with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
    a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34,
    a35, a36, a37, a38, a39, a40, a41, a42, _, _, _, _, _, _, _, _, _, _, rest⟩
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
    a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34,
    a35, a36, a37, a38, a39, a40, a41, a42, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, rest⟩

theorem KMPSState.Bounded.with_rip {st : KMPSState} {B bs ps rt : ℕ} {sg : Bool}
    (h : st.Bounded B) (h1 : bs ≤ B) (h2 : ps ≤ B) (h3 : rt ≤ B) :
    ({ st with rip := ⟨bs, ps, sg, rt⟩ } : KMPSState).Bounded B := by
  rcases h with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
    a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34,
    a35, a36, a37, a38, a39, a40, a41, a42, a43, a44, a45, a46, a47, a48, a49, a50, a51, a52, _⟩
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
    a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34,
    a35, a36, a37, a38, a39, a40, a41, a42, a43, a44, a45, a46, a47, a48, a49, a50, a51, a52,
    h1, h2, h3⟩

theorem KMPSState.Bounded.head_le {st : KMPSState} {B : ℕ} (h : st.Bounded B) :
    st.head.mode ≤ B ∧ st.head.inPos ≤ B ∧ st.head.tgtIn ≤ B ∧
    st.head.catPos ≤ B ∧ st.head.tgtCat ≤ B := by
  rcases h with ⟨h1, h2, h3, h4, h5, _⟩
  exact ⟨h1, h2, h3, h4, h5⟩

theorem KMPSState.Bounded.comp_le {st : KMPSState} {B : ℕ} (h : st.Bounded B) :
    st.comp.compT ≤ B ∧ st.comp.actOff ≤ B ∧ st.comp.brIdx ≤ B := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h1, h2, h3, _⟩
  exact ⟨h1, h2, h3⟩

theorem KMPSState.Bounded.tour_le {st : KMPSState} {B : ℕ} (h : st.Bounded B) :
    st.tour.node ≤ B ∧ st.tour.scanIdx ≤ B ∧ st.tour.ret ≤ B ∧
    st.tour.steps ≤ B ∧ st.tour.cnt ≤ B ∧ st.tour.goal ≤ B ∧ st.tour.loopRet ≤ B := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    h1, h2, h3, h4, h5, h6, h7, _⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

theorem KMPSState.Bounded.bits_le {st : KMPSState} {B : ℕ} (h : st.Bounded B) :
    st.bits.off ≤ B ∧ st.bits.len ≤ B ∧ st.bits.idx ≤ B ∧
    st.bits.acc ≤ B ∧ st.bits.pow2 ≤ B ∧ st.bits.ret ≤ B := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, h1, h2, h3, h4, h5, h6, _⟩
  exact ⟨h1, h2, h3, h4, h5, h6⟩

theorem KMPSState.Bounded.query_le {st : KMPSState} {B : ℕ} (h : st.Bounded B) :
    st.query.u ≤ B ∧ st.query.v ≤ B ∧ st.query.val ≤ B ∧
    st.query.savedNode ≤ B ∧ st.query.savedSteps ≤ B ∧ st.query.savedCell ≤ B := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, h1, h2, h3, h4, h5, h6, _⟩
  exact ⟨h1, h2, h3, h4, h5, h6⟩

theorem KMPSState.Bounded.stream_le {st : KMPSState} {B : ℕ} (h : st.Bounded B) :
    st.stream.iStart ≤ B ∧ st.stream.jBit ≤ B := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h1, h2, _⟩
  exact ⟨h1, h2⟩

theorem KMPSState.Bounded.pow_le {st : KMPSState} {B : ℕ} (h : st.Bounded B) :
    st.pow.stk ≤ B ∧ st.pow.stkLen ≤ B ∧ st.pow.dst ≤ B ∧ st.pow.regA ≤ B ∧
    st.pow.regB ≤ B ∧ st.pow.u ≤ B ∧ st.pow.v ≤ B ∧ st.pow.w ≤ B ∧
    st.pow.bi ≤ B ∧ st.pow.bj ≤ B := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, _⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

theorem KMPSState.Bounded.rip_le {st : KMPSState} {B : ℕ} (h : st.Bounded B) :
    st.rip.base ≤ B ∧ st.rip.pos ≤ B ∧ st.rip.ret ≤ B := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, h1, h2, h3⟩
  exact ⟨h1, h2, h3⟩

/-- Basic structural inequalities for `kmpsParams`. -/
theorem kmpsParams_props {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) (w : List Bool) :
    let p := kmpsParams M eS dM pM w
    let cNeed := kmpsCNeed k (Fintype.card State) dM pM w.length
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    1 ≤ p.b ∧ 4 ≤ p.kThr ∧ 2 * (p.wCard + 1) ≤ 2 ^ p.b ∧
    2 ^ p.b ≤ p.kThr ∧ p.c + p.b ≤ p.mSteps * p.b ∧
    p.extraBase + (2 * p.dPow + 1) * (p.kThr + 1) ^ 2 * p.bitW = cNeed ∧
    cNeed ≤ B ∧ 64 ≤ B ∧ 37 ^ (p.dPow + 1) ≤ B ∧ p.pow3 ≤ B ∧
    p.n + 2 ≤ p.wCard ∧ 2 * p.s + 1 ≤ p.pow3 ∧
    2 * p.kThr ≤ cNeed ∧ 2 * p.bitW ≤ cNeed ∧ p.initCode < p.wCard := by
  intro p cNeed B
  have hb1 : 1 ≤ p.b := by
    dsimp only [p, kmpsParams]
    omega
  have hclog : p.wCard + 1 ≤ 2 ^ Nat.clog 2 (p.wCard + 1) := Nat.le_pow_clog (by decide) _
  have h2b : 2 * (p.wCard + 1) ≤ 2 ^ p.b := by
    have : 2 ^ p.b = 2 * 2 ^ Nat.clog 2 (p.wCard + 1) := by
      dsimp only [p, kmpsParams]
      rw [pow_succ, mul_comm]
    omega
  have h2b_ge2 : 2 ≤ 2 ^ p.b := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) hb1
  have hkThr_eq : p.kThr = (2 ^ p.b) ^ 2 := by
    dsimp only [p, kmpsParams]
    rw [← pow_mul, mul_comm _ 2]
  have hkThr4 : 4 ≤ p.kThr := by nlinarith
  have h2b_le_k : 2 ^ p.b ≤ p.kThr := by nlinarith
  have hmb : p.c + p.b ≤ p.mSteps * p.b := by
    have hdm := Nat.div_add_mod p.c p.b
    have hlt := Nat.mod_lt p.c (by omega : 0 < p.b)
    have : p.mSteps * p.b = p.b * (p.c / p.b) + 2 * p.b := by
      dsimp only [p, kmpsParams]
      ring
    omega
  have hcNeed_eq : p.extraBase + (2 * p.dPow + 1) * (p.kThr + 1) ^ 2 * p.bitW = cNeed := rfl
  have hB_def : B = cNeed + 37 ^ (p.dPow + 1) + p.pow3 + 64 := rfl
  have hcNeed_le_B : cNeed ≤ B := by
    rw [hB_def]
    exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have h64 : 64 ≤ B := by
    rw [hB_def]
    exact Nat.le_add_left _ _
  have h37 : 37 ^ (p.dPow + 1) ≤ B := by
    rw [hB_def]
    exact (Nat.le_add_left _ cNeed).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have hp3B : p.pow3 ≤ B := by
    rw [hB_def]
    exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ 64)
  have h2s_le_p3 : 2 * p.s + 1 ≤ p.pow3 := by
    dsimp only [p, kmpsParams, pow3Window]
    exact (Nat.lt_pow_self (by decide : 1 < 3)).le
  have htbk_pos : 1 ≤ cleanTapeBase p.s ^ k := Nat.one_le_pow _ _ (cleanTapeBase_pos p.s)
  have hn2_le_W : p.n + 2 ≤ p.wCard := by
    have hW : p.wCard = (Fintype.card State + 1) * 3 * (p.n + 2) * (p.c + 2) *
        cleanTapeBase p.s ^ k := rfl
    have h1 : p.n + 2 ≤ (Fintype.card State + 1) * 3 * (p.n + 2) :=
      Nat.le_mul_of_pos_left _ (by omega)
    have h2 : (Fintype.card State + 1) * 3 * (p.n + 2) ≤
        (Fintype.card State + 1) * 3 * (p.n + 2) * (p.c + 2) :=
      Nat.le_mul_of_pos_right _ (by omega)
    have h3 : (Fintype.card State + 1) * 3 * (p.n + 2) * (p.c + 2) ≤ p.wCard := by
      rw [hW]
      exact Nat.le_mul_of_pos_right _ htbk_pos
    exact h1.trans (h2.trans h3)
  have hbitW_ge : 2 ≤ p.bitW := by
    dsimp only [p, kmpsParams, ptmBitWidth]
    exact Nat.le_add_left 2 _
  have h2k_le : 2 * p.kThr ≤ cNeed := by
    have h2 : 2 * p.kThr ≤ (p.kThr + 1) ^ 2 := by nlinarith
    have h3 : (p.kThr + 1) ^ 2 ≤ (2 * p.dPow + 1) * (p.kThr + 1) ^ 2 :=
      Nat.le_mul_of_pos_left _ (by omega)
    have h4 : (2 * p.dPow + 1) * (p.kThr + 1) ^ 2 ≤
        (2 * p.dPow + 1) * (p.kThr + 1) ^ 2 * p.bitW :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  have h2bw_le : 2 * p.bitW ≤ cNeed := by
    have h2 : 2 ≤ (p.kThr + 1) ^ 2 := by nlinarith
    have h3 : 2 ≤ (2 * p.dPow + 1) * (p.kThr + 1) ^ 2 :=
      h2.trans (Nat.le_mul_of_pos_left _ (by omega))
    have h4 : 2 * p.bitW ≤ (2 * p.dPow + 1) * (p.kThr + 1) ^ 2 * p.bitW :=
      Nat.mul_le_mul_right p.bitW h3
    omega
  have hinit : p.initCode < p.wCard := by
    dsimp only [p, kmpsParams, initCleanCode]
    refine packW_lt (Nat.succ_lt_succ (eS M.initial).isLt) (by decide) (by omega) (by omega) ?_
    simpa only [List.length_replicate] using
      Nat.ofDigits_lt_base_pow_length_of_pos (List.replicate k (packCleanTape _ _ 0))
        fun a ha => by
          rw [List.mem_replicate] at ha
          rw [ha.2]
          exact packCleanTape_lt (by omega) (Nat.pow_pos (by decide : 0 < 3))
  exact ⟨hb1, hkThr4, h2b, h2b_le_k, hmb, hcNeed_eq, hcNeed_le_B, h64, h37, hp3B,
    hn2_le_W, h2s_le_p3, h2k_le, h2bw_le, hinit⟩

/-- Convenient derived inequalities for `kmpsParams` and `kmpsRegBound`. -/
theorem kmpsParams_bounds {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) (w : List Bool) :
    let p := kmpsParams M eS dM pM w
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    w.length + 2 ≤ B ∧ 2 * p.wCard ≤ B ∧ 2 * p.kThr ≤ B ∧
    kmpsCNeed k (Fintype.card State) dM pM w.length ≤ B ∧ 64 ≤ B := by
  intro p B
  obtain ⟨_, _, h2W, h2bk, _, _, hcNeed_B, h64, _, _, hn2W, _, h2kC, _, _⟩ :=
    kmpsParams_props M eS dM pM w
  have hpn : p.n = w.length := rfl
  dsimp only [p, B] at hpn h2W h2bk hcNeed_B h64 hn2W h2kC ⊢
  omega

/-- Every field of `kmpsParams` (plus `2 ^ p.b`, `2 * p.s + 1`, and `64`) is bounded by
`kmpsRegBound`. -/
private theorem kmpsParams_le_regBound {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) (w : List Bool) :
    let p := kmpsParams M eS dM pM w
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    p.n + 2 ≤ B ∧ 2 * p.s + 1 ≤ B ∧ p.c ≤ B ∧ p.pow3 ≤ B ∧ p.wCard ≤ B ∧ p.b ≤ B ∧
    2 ^ p.b ≤ B ∧ p.kThr ≤ B ∧ p.mSteps ≤ B ∧ p.dPow ≤ B ∧ p.lPow ≤ B ∧ p.bitW ≤ B ∧
    p.extraBase ≤ B ∧ p.initCode ≤ B ∧ 64 ≤ B := by
  intro p B
  obtain ⟨hb1, _, h2W, h2bk, _, hcNeed_eq, hcNeed_B, h64, _, hp3B, hn2W, h2sp3, h2kC, h2bwC,
    hinit⟩ := kmpsParams_props M eS dM pM w
  dsimp only [p, B] at *
  have hexB : p.extraBase ≤ B := by
    dsimp only [p, B]
    omega
  have hcB : p.c ≤ B := (Nat.le_add_right p.c (p.mSteps * p.b)).trans hexB
  have h2bB : 2 ^ p.b ≤ B := by
    dsimp only [p, B]
    omega
  have hmB : p.mSteps ≤ B :=
    (Nat.le_mul_of_pos_right p.mSteps hb1).trans ((Nat.le_add_left _ p.c).trans hexB)
  have hbB : p.b ≤ B := (Nat.lt_two_pow_self (n := p.b)).le.trans h2bB
  have hlB : p.lPow ≤ B := by
    have h1 : p.lPow ≤ p.bitW := by
      dsimp only [p, kmpsParams, ptmBitWidth]
      exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ 2)
    dsimp only [p, B] at h1 ⊢
    omega
  have hdB : p.dPow ≤ B := (Nat.lt_two_pow_self (n := p.dPow)).le.trans hlB
  dsimp only [p, B] at hexB hcB h2bB hmB hbB hlB hdB ⊢
  exact ⟨by omega, by omega, hcB, hp3B, by omega, hbB, h2bB, by omega, hmB, hdB, hlB, by omega,
    hexB, by omega, h64⟩

/-! ### Phase 1: Global physical head alignment (`reaches_align`) and aligned-step helpers -/

/-- Generic counted-loop reachability helper for catalytic-tape-preserving transitions. -/
private theorem reaches_iter_noFlip {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w cat : List Bool} {B cTot : ℕ}
    (N : ℕ) (f : ℕ → KMPSState) (hfin : ∀ r ≤ N, (f r).head.inPos < w.length + 2)
    (hfcat : ∀ r ≤ N, (f r).head.catPos ≤ cTot)
    (hstep : ∀ r (hr : r < N),
      (kmpsStepMachine M eS dM pM).macroStep w (kmpsCfg w (f r) (hfin r (by omega)) cat) =
        kmpsCfg w (f (r + 1)) (hfin (r + 1) (by omega)) cat ∧ (f r).Bounded B) :
    KMPSReaches M eS dM pM w B cTot
      (kmpsCfg w (f 0) (hfin 0 (Nat.zero_le _)) cat)
      (kmpsCfg w (f N) (hfin N le_rfl) cat) := by
  induction N with
  | zero => exact KMPSReaches.refl (Int.natCast_nonneg _) (Int.ofNat_le.mpr (hfcat 0 le_rfl))
  | succ N ih =>
    obtain ⟨hs, hBN⟩ := hstep N (Nat.lt_succ_self N)
    exact (ih (fun r hr => hfin r (by omega)) (fun r hr => hfcat r (by omega))
      (fun r hr => hstep r (by omega))).trans
      (KMPSReaches.kmpsSingle hs hBN (hfcat N (by omega)) (hfcat (N + 1) le_rfl))

/-- Global head-alignment macro-step lemma: whenever `mode ≠ 0`, `kmpsStep` moves `(inPos, catPos)`
to `(tgtIn, tgtCat)` without mutating `cat` or any other register. -/
theorem reaches_align {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {B cTot : ℕ}
    (st : KMPSState) (cat : List Bool)
    (hmode : st.head.mode ≠ 0) (hB : st.Bounded B)
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat)
      (kmpsCfg w
        { st with head := { st.head with inPos := st.head.tgtIn, catPos := st.head.tgtCat } }
        htgtIn cat) := by
  obtain ⟨hmB, hiB, htiB, hcB, htcB⟩ := hB.head_le
  let dIn := st.head.inPos - st.head.tgtIn + (st.head.tgtIn - st.head.inPos)
  let fIn : ℕ → KMPSState := fun r =>
    { st with head := { st.head with
      inPos := if st.head.inPos ≤ st.head.tgtIn then st.head.inPos + r else st.head.inPos - r } }
  have hfin : ∀ r ≤ dIn, (fIn r).head.inPos < w.length + 2 := fun r hr => by
    dsimp only [fIn, dIn] at hr ⊢
    split_ifs <;> omega
  have hIn := reaches_iter_noFlip M eS dM pM (B := B) (cTot := cTot) (cat := cat) dIn fIn hfin
    (fun _ _ => hcat) fun r hr => by
      have hiB' : (fIn r).head.inPos ≤ B := by
        dsimp only [fIn, dIn] at hr ⊢
        split_ifs <;> omega
      refine ⟨?_, hB.with_head hmB hiB' htiB hcB htcB⟩
      by_cases hle : st.head.inPos ≤ st.head.tgtIn
      · have hlt : (fIn r).head.inPos < (fIn r).head.tgtIn := by
          simp only [fIn, dIn, hle, ↓reduceIte] at hr ⊢
          omega
        have heq : (fIn (r + 1)).head.inPos = (fIn r).head.inPos + 1 := by
          simp only [fIn, hle, ↓reduceIte]
          omega
        have hin' : (fIn r).head.inPos + 1 < w.length + 2 := heq ▸ hfin (r + 1) (by omega)
        have hstep : kmpsStep M eS dM pM
            ⟨fIn r, inputSymAt w ⟨(fIn r).head.inPos, hfin r (by omega)⟩,
              catalyticTape cat ((fIn r).head.catPos : ℤ)⟩ =
            .cont (fIn (r + 1)) .right false .stay := by
          simp only [kmpsStep, show (fIn r).head.mode ≠ 0 from hmode, hlt, ↓reduceIte]
          simp [fIn, hle, Nat.add_assoc]
        simp only [CatalyticStepMachine.macroStep, kmpsStepMachine, kmpsCfg, hstep,
          moveInputPos_right hin', Bool.false_eq_true, ↓reduceIte, StepDir.toInt, add_zero]
        congr 1
        exact Fin.ext heq.symm
      · have hgt : (fIn r).head.tgtIn < (fIn r).head.inPos := by
          simp only [fIn, dIn, hle, ↓reduceIte] at hr ⊢
          omega
        have hlt : ¬ (fIn r).head.inPos < (fIn r).head.tgtIn := by omega
        have heq : (fIn (r + 1)).head.inPos = (fIn r).head.inPos - 1 := by
          simp only [fIn, hle, ↓reduceIte]
          omega
        have hstep : kmpsStep M eS dM pM
            ⟨fIn r, inputSymAt w ⟨(fIn r).head.inPos, hfin r (by omega)⟩,
              catalyticTape cat ((fIn r).head.catPos : ℤ)⟩ =
            .cont (fIn (r + 1)) .left false .stay := by
          simp only [kmpsStep, show (fIn r).head.mode ≠ 0 from hmode, hlt, hgt, ↓reduceIte]
          simp [fIn, hle, Nat.sub_sub]
        simp only [CatalyticStepMachine.macroStep, kmpsStepMachine, kmpsCfg, hstep,
          moveInputPos_left (show 0 < (fIn r).head.inPos by omega) (hfin r (by omega)),
          Bool.false_eq_true, ↓reduceIte, StepDir.toInt, add_zero]
        congr 1
        exact Fin.ext heq.symm
  let st1 : KMPSState := { st with head := { st.head with inPos := st.head.tgtIn } }
  have h0In : fIn 0 = st := by
    rcases st with ⟨⟨m, ip, ti, cp, tc⟩, p, co, tr, bs, q, sr, pw, rp⟩
    simp [fIn]
  have hdIn : fIn dIn = st1 := by
    rcases st with ⟨⟨m, ip, ti, cp, tc⟩, p, co, tr, bs, q, sr, pw, rp⟩
    dsimp only [fIn, st1, dIn]
    congr 2
    split_ifs <;> omega
  rw [kmpsCfg_ext (hin₂ := hin) h0In rfl, kmpsCfg_ext (hin₂ := htgtIn) hdIn rfl] at hIn
  let dCat := st.head.catPos - st.head.tgtCat + (st.head.tgtCat - st.head.catPos)
  let fCat : ℕ → KMPSState := fun r =>
    { st1 with head := { st1.head with
      catPos := if st.head.catPos ≤ st.head.tgtCat then st.head.catPos + r
        else st.head.catPos - r } }
  have hfcat : ∀ r ≤ dCat, (fCat r).head.catPos ≤ cTot := fun r hr => by
    dsimp only [fCat, st1, dCat] at hr ⊢
    split_ifs <;> omega
  have hCat := reaches_iter_noFlip M eS dM pM (B := B) (cTot := cTot) (cat := cat) dCat fCat
    (fun _ _ => htgtIn) hfcat fun r hr => by
      have hcB' : (fCat r).head.catPos ≤ B := by
        dsimp only [fCat, st1, dCat] at hr ⊢
        split_ifs <;> omega
      refine ⟨?_, hB.with_head hmB htiB htiB hcB' htcB⟩
      by_cases hle : st.head.catPos ≤ st.head.tgtCat
      · have hlt : (fCat r).head.catPos < (fCat r).head.tgtCat := by
          simp only [fCat, st1, dCat, hle, ↓reduceIte] at hr ⊢
          omega
        have hstep : kmpsStep M eS dM pM ⟨fCat r, inputSymAt w ⟨(fCat r).head.inPos, htgtIn⟩,
            catalyticTape cat ((fCat r).head.catPos : ℤ)⟩ =
            .cont (fCat (r + 1)) .stay false .right := by
          simp only [kmpsStep, show (fCat r).head.mode ≠ 0 from hmode, hlt, ↓reduceIte]
          simp [fCat, st1, hle, Nat.add_assoc]
        have hadd : ((fCat r).head.catPos : ℤ) + 1 = ((fCat (r + 1)).head.catPos : ℤ) := by
          simp only [fCat, hle, ↓reduceIte]
          omega
        simp only [CatalyticStepMachine.macroStep, kmpsStepMachine, kmpsCfg, hstep,
          moveInputPos_stay, Bool.false_eq_true, ↓reduceIte, StepDir.toInt, hadd]
        rfl
      · have hgt : (fCat r).head.tgtCat < (fCat r).head.catPos := by
          simp only [fCat, st1, dCat, hle, ↓reduceIte] at hr ⊢
          omega
        have hlt : ¬ (fCat r).head.catPos < (fCat r).head.tgtCat := by omega
        have hstep : kmpsStep M eS dM pM ⟨fCat r, inputSymAt w ⟨(fCat r).head.inPos, htgtIn⟩,
            catalyticTape cat ((fCat r).head.catPos : ℤ)⟩ =
            .cont (fCat (r + 1)) .stay false .left := by
          simp only [kmpsStep, show (fCat r).head.mode ≠ 0 from hmode, hlt, hgt, ↓reduceIte]
          simp [fCat, st1, hle, Nat.sub_sub]
        have hsub : ((fCat r).head.catPos : ℤ) + (-1 : ℤ) = ((fCat (r + 1)).head.catPos : ℤ) := by
          simp only [fCat, hle, ↓reduceIte] at hgt hr ⊢
          omega
        simp only [CatalyticStepMachine.macroStep, kmpsStepMachine, kmpsCfg, hstep,
          moveInputPos_stay, Bool.false_eq_true, ↓reduceIte, StepDir.toInt, hsub]
        rfl
  have h0Cat : fCat 0 = st1 := by
    rcases st with ⟨⟨m, ip, ti, cp, tc⟩, p, co, tr, bs, q, sr, pw, rp⟩
    simp [fCat, st1]
  have hdCat : fCat dCat =
      { st with head := { st.head with inPos := st.head.tgtIn, catPos := st.head.tgtCat } } := by
    rcases st with ⟨⟨m, ip, ti, cp, tc⟩, p, co, tr, bs, q, sr, pw, rp⟩
    dsimp only [fCat, st1, dCat]
    congr 2
    split_ifs <;> omega
  rw [kmpsCfg_ext (hin₂ := htgtIn) h0Cat rfl, kmpsCfg_ext (hin₂ := htgtIn) hdCat rfl] at hCat
  exact hIn.trans hCat

/-- Single `.stay`-head macro-step from an aligned configuration with optional bit flip. -/
theorem kmpsSingle_aligned {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {B cTot : ℕ}
    {st st' : KMPSState} {hin : st.head.inPos < w.length + 2} {cat : List Bool} {fl : Bool}
    (hstep : kmpsStep M eS dM pM
        ⟨st, inputSymAt w ⟨st.head.inPos, hin⟩, catalyticTape cat (st.head.catPos : ℤ)⟩ =
      .cont st' .stay fl .stay)
    (hB : st.Bounded B) (hc : st.head.catPos ≤ cTot)
    (hin' : st'.head.inPos = st.head.inPos) (hcat' : st'.head.catPos = st.head.catPos) :
    KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat)
      (kmpsCfg w st' (hin' ▸ hin) (if fl then flipBitList cat st.head.catPos else cat)) := by
  refine KMPSReaches.kmpsSingle ?_ hB hc (hcat' ▸ hc)
  simp only [CatalyticStepMachine.macroStep, kmpsStepMachine, kmpsCfg, hstep, moveInputPos_stay,
    flipCell_catalyticTape_ite, StepDir.toInt, add_zero]
  congr 1
  · exact Fin.ext hin'.symm
  · exact congrArg Int.ofNat hcat'.symm

/-- Align physical heads `(inPos, catPos) ↦ (tgtIn, tgtCat)` and execute one `.stay`-head step. -/
theorem reaches_align_step {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {B cTot : ℕ}
    {st st' : KMPSState} {hin : st.head.inPos < w.length + 2}
    {htgtIn : st.head.tgtIn < w.length + 2} {cat : List Bool} {fl : Bool}
    (hmode : st.head.mode ≠ 0) (hB : st.Bounded B)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot)
    (hstep : kmpsStep M eS dM pM
        ⟨{ st with head := { st.head with inPos := st.head.tgtIn, catPos := st.head.tgtCat } },
          inputSymAt w ⟨st.head.tgtIn, htgtIn⟩, catalyticTape cat (st.head.tgtCat : ℤ)⟩ =
      .cont st' .stay fl .stay)
    (hin' : st'.head.inPos = st.head.tgtIn) (hcat' : st'.head.catPos = st.head.tgtCat) :
    KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat)
      (kmpsCfg w st' (hin' ▸ htgtIn) (if fl then flipBitList cat st.head.tgtCat else cat)) :=
  (reaches_align M eS dM pM st cat hmode hB hin htgtIn hcat htgtCat).trans
    (kmpsSingle_aligned M eS dM pM hstep hB.with_head_align htgtCat hin' hcat')

/-- Single non-flipping `.stay`-head macro-step from an aligned configuration. -/
theorem kmpsSingle_noflip {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {B cTot : ℕ}
    {st st' : KMPSState} {hin : st.head.inPos < w.length + 2} {cat : List Bool}
    (hstep : kmpsStep M eS dM pM
        ⟨st, inputSymAt w ⟨st.head.inPos, hin⟩, catalyticTape cat (st.head.catPos : ℤ)⟩ =
      .cont st' .stay false .stay)
    (hB : st.Bounded B) (hc : st.head.catPos ≤ cTot)
    (hin' : st'.head.inPos = st.head.inPos) (hcat' : st'.head.catPos = st.head.catPos) :
    KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' (hin' ▸ hin) cat) :=
  kmpsSingle_aligned M eS dM pM hstep hB hc hin' hcat'

/-- Align physical heads `(inPos, catPos) ↦ (tgtIn, tgtCat)` and execute one non-flipping step. -/
theorem reaches_align_noflip {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {B cTot : ℕ}
    {st st' : KMPSState} {hin : st.head.inPos < w.length + 2}
    {htgtIn : st.head.tgtIn < w.length + 2} {cat : List Bool}
    (hmode : st.head.mode ≠ 0) (hB : st.Bounded B)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot)
    (hstep : kmpsStep M eS dM pM
        ⟨{ st with head := { st.head with inPos := st.head.tgtIn, catPos := st.head.tgtCat } },
          inputSymAt w ⟨st.head.tgtIn, htgtIn⟩, catalyticTape cat (st.head.tgtCat : ℤ)⟩ =
      .cont st' .stay false .stay)
    (hin' : st'.head.inPos = st.head.tgtIn) (hcat' : st'.head.catPos = st.head.tgtCat) :
    KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' (hin' ▸ htgtIn) cat) :=
  reaches_align_step M eS dM pM hmode hB hcat htgtCat hstep hin' hcat'

/-! ### Phase 0: Startup parameter computation (`reaches_init`, modes `0..4`) -/

private theorem reaches_init_mode0 {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w cat : List Bool} {B cTot : ℕ}
    (hB64 : 64 ≤ B) (hnB : w.length + 1 ≤ B) :
    KMPSReaches M eS dM pM w B cTot
      ((kmpsStepMachine M eS dM pM).initCfg w cat)
      (kmpsCfg w
        { kmpsInitState with
          head := { kmpsInitState.head with
            mode := 1, inPos := w.length + 1, tgtIn := 1, tgtCat := 0 },
          params := { kmpsInitState.params with
            n := w.length, s := 0, c := pM.eval w.length, pow3 := 1 } }
        (by dsimp only; omega) cat) := by
  have hloop : ∀ r (hr : r ≤ w.length),
      let stR : KMPSState :=
        { kmpsInitState with
          head := { kmpsInitState.head with inPos := r + 1 },
          params := { kmpsInitState.params with n := r } }
      KMPSReaches M eS dM pM w B cTot
        ((kmpsStepMachine M eS dM pM).initCfg w cat)
        (kmpsCfg w stR (by dsimp only [stR]; omega) cat) := by
    intro r
    induction r with
    | zero =>
      intro _
      exact KMPSReaches.refl (Int.natCast_nonneg 0) (Int.ofNat_le.mpr (Nat.zero_le cTot))
    | succ r ih =>
      intro hr
      let stR : KMPSState :=
        { kmpsInitState with
          head := { kmpsInitState.head with inPos := r + 1 },
          params := { kmpsInitState.params with n := r } }
      let stR' : KMPSState :=
        { kmpsInitState with
          head := { kmpsInitState.head with inPos := r + 2 },
          params := { kmpsInitState.params with n := r + 1 } }
      have hsym : (inputSymAt w ⟨r + 1, by omega⟩).isSome = true := by
        simp [inputSymAt, show 1 ≤ r + 1 ∧ r + 1 ≤ w.length by omega]
      have hstep : (kmpsStepMachine M eS dM pM).macroStep w
          (kmpsCfg w stR (by dsimp only [stR]; omega) cat) =
          kmpsCfg w stR' (by dsimp only [stR']; omega) cat := by
        simp [CatalyticStepMachine.macroStep, kmpsStepMachine, kmpsStep, kmpsStepInit, kmpsCfg,
          kmpsInitState, stR, stR', hsym,
          moveInputPos_right (show r + 1 + 1 < w.length + 2 by omega), StepDir.toInt]
      have hBR : stR.Bounded B := by
        simp only [KMPSState.Bounded, stR, kmpsInitState]
        omega
      exact (ih (by omega)).trans (KMPSReaches.kmpsSingle hstep hBR (Nat.zero_le _) (Nat.zero_le _))
  let stEnd : KMPSState :=
    { kmpsInitState with
      head := { kmpsInitState.head with inPos := w.length + 1 },
      params := { kmpsInitState.params with n := w.length } }
  let stOut : KMPSState :=
    { kmpsInitState with
      head := { kmpsInitState.head with
        mode := 1, inPos := w.length + 1, tgtIn := 1, tgtCat := 0 },
      params := { kmpsInitState.params with
        n := w.length, s := 0, c := pM.eval w.length, pow3 := 1 } }
  have hsym : (inputSymAt w ⟨w.length + 1, by omega⟩).isSome = false := by
    simp [inputSymAt]
  have hBE : stEnd.Bounded B := by
    simp only [KMPSState.Bounded, stEnd, kmpsInitState]
    omega
  exact (hloop w.length le_rfl).trans
    (kmpsSingle_aligned M eS dM pM (st' := stOut) (fl := false)
      (by simp [kmpsStep, kmpsStepInit, kmpsInitState, stEnd, stOut, hsym]) hBE (Nat.zero_le _)
      rfl rfl)

/-- Generic aligned counted-loop helper for Phase 0 startup modes (`inPos = 1`, `catPos = 0`). -/
private theorem reaches_init_loop {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w cat : List Bool} {B cTot : ℕ}
    (N : ℕ) (f : ℕ → KMPSState) (stOut : KMPSState)
    (hfin : ∀ r ≤ N, (f r).head.inPos = 1 ∧ (f r).head.catPos = 0)
    (hout : stOut.head.inPos = 1 ∧ stOut.head.catPos = 0)
    (hstep : ∀ r < N,
      kmpsStep M eS dM pM ⟨f r, inputSymAt w ⟨1, by omega⟩, (catalyticTape cat) 0⟩ =
        .cont (f (r + 1)) .stay false .stay ∧ (f r).Bounded B)
    (hexit :
      kmpsStep M eS dM pM ⟨f N, inputSymAt w ⟨1, by omega⟩, (catalyticTape cat) 0⟩ =
        .cont stOut .stay false .stay ∧ (f N).Bounded B) :
    KMPSReaches M eS dM pM w B cTot
      (kmpsCfg w (f 0) (by rw [(hfin 0 (Nat.zero_le _)).1]; omega) cat)
      (kmpsCfg w stOut (by rw [hout.1]; omega) cat) := by
  have hfinLt : ∀ r ≤ N, (f r).head.inPos < w.length + 2 := fun r hr => by rw [(hfin r hr).1]; omega
  have hcatLe : ∀ r ≤ N, (f r).head.catPos ≤ cTot := fun r hr => by rw [(hfin r hr).2]; omega
  have hloop := reaches_iter_noFlip M eS dM pM (B := B) (cTot := cTot) (cat := cat) N f hfinLt
    hcatLe fun r hr => by
      obtain ⟨hs, hBr⟩ := hstep r hr
      refine ⟨?_, hBr⟩
      have h1 := hfin r (by omega)
      have h2 := hfin (r + 1) (by omega)
      have hEq : (⟨(f r).head.inPos, hfinLt r (by omega)⟩ : Fin (w.length + 2)) = ⟨1, by omega⟩ :=
        Fin.ext h1.1
      simp only [CatalyticStepMachine.macroStep, kmpsStepMachine, kmpsCfg, hEq, h1.2, Nat.cast_zero,
        hs, moveInputPos_stay, Bool.false_eq_true, ↓reduceIte, StepDir.toInt, add_zero]
      congr 1
      · exact Fin.ext h2.1.symm
      · simp [h2.2]
  have hN := hfin N le_rfl
  have hEqN : (⟨(f N).head.inPos, hfinLt N le_rfl⟩ : Fin (w.length + 2)) = ⟨1, by omega⟩ :=
    Fin.ext hN.1
  have hsEnd : (kmpsStepMachine M eS dM pM).macroStep w (kmpsCfg w (f N) (hfinLt N le_rfl) cat) =
      kmpsCfg w stOut (by rw [hout.1]; omega) cat := by
    simp only [CatalyticStepMachine.macroStep, kmpsStepMachine, kmpsCfg, hEqN, hN.2, Nat.cast_zero,
      hexit.1, moveInputPos_stay, Bool.false_eq_true, ↓reduceIte, StepDir.toInt, add_zero]
    congr 1
    · exact Fin.ext hout.1.symm
    · simp [hout.2]
  exact hloop.trans (KMPSReaches.kmpsSingle hsEnd hexit.2 (hcatLe N le_rfl) (by rw [hout.2]; omega))

private theorem reaches_init_mode1 {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w cat : List Bool} {cTot : ℕ} :
    let p := kmpsParams M eS dM pM w
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    let st1 : KMPSState :=
      { kmpsInitState with
        head := { kmpsInitState.head with mode := 1, inPos := 1, tgtIn := 1, tgtCat := 0 },
        params := { kmpsInitState.params with n := p.n, s := 0, c := p.c, pow3 := 1 } }
    let st2 : KMPSState :=
      { st1 with
        head := { st1.head with mode := 2 },
        params := { st1.params with s := p.s, pow3 := 1 },
        tour := { kmpsInitState.tour with steps := 0 } }
    KMPSReaches M eS dM pM w B cTot (kmpsCfg w st1 (by dsimp only [st1]; omega) cat)
      (kmpsCfg w st2 (by dsimp only [st2, st1]; omega) cat) := by
  intro p B st1 st2
  obtain ⟨hnB, _, hcB, _, _, _, _, _, _, _, _, _, _, _, h64⟩ := kmpsParams_le_regBound M eS dM pM w
  let f : ℕ → KMPSState := fun r => { st1 with params := { st1.params with s := r, pow3 := 2 ^ r } }
  have hbd : ∀ r ≤ Nat.log2 p.n, (f r).Bounded B := fun r hr => by
    have h1 : r ≤ p.n := hr.trans (Nat.log2_le_self p.n)
    have h2 : 2 ^ r ≤ p.n + 1 := by
      rcases Nat.eq_zero_or_pos p.n with h0 | hpos
      · rw [h0, Nat.log2_zero] at hr
        obtain rfl : r = 0 := by omega
        simp
      · exact ((Nat.pow_le_pow_right (by decide) hr).trans (Nat.log2_self_le hpos.ne')).trans
          (by omega)
    simp only [KMPSState.Bounded, f, st1, kmpsInitState]; dsimp only [p, B] at *; omega
  exact reaches_init_loop M eS dM pM (Nat.log2 p.n) f st2 (fun _ _ => ⟨rfl, rfl⟩) ⟨rfl, rfl⟩
    (fun r hr => by
      have hpos : p.n ≠ 0 := fun h0 => by rw [h0, Nat.log2_zero] at hr; omega
      have hle : 2 * 2 ^ r ≤ p.n := by
        rw [mul_comm, ← pow_succ]
        exact (Nat.pow_le_pow_right (by decide : 0 < 2) hr).trans (Nat.log2_self_le hpos)
      exact ⟨by simp [kmpsStep, kmpsStepInit, kmpsInitState, f, st1, hle, pow_succ, mul_comm],
        hbd r (by omega)⟩)
    ⟨by
      have hnotle : ¬ 2 * 2 ^ Nat.log2 p.n ≤ p.n := by
        have := Nat.lt_log2_self (n := p.n); rw [pow_succ, mul_comm] at this; omega
      simp only [kmpsStep, kmpsStepInit, kmpsInitState, f, st1, st2, hnotle, ↓reduceIte]
      simp [p, kmpsParams],
      hbd (Nat.log2 p.n) le_rfl⟩

private theorem reaches_init_mode2 {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w cat : List Bool} {cTot : ℕ} :
    let p := kmpsParams M eS dM pM w
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    let st2 : KMPSState :=
      { kmpsInitState with
        head := { kmpsInitState.head with mode := 2, inPos := 1, tgtIn := 1, tgtCat := 0 },
        params := { kmpsInitState.params with n := p.n, s := p.s, c := p.c, pow3 := 1 },
        tour := { kmpsInitState.tour with steps := 0 } }
    let st3 : KMPSState :=
      { kmpsInitState with
        head := { kmpsInitState.head with mode := 3, inPos := 1, tgtIn := 1, tgtCat := 0 },
        params := { kmpsInitState.params with
          n := p.n, s := p.s, c := p.c, pow3 := p.pow3,
          wCard := p.wCard, b := 1, kThr := 1, initCode := p.initCode },
        tour := { kmpsInitState.tour with steps := 2 * p.s + 1 } }
    KMPSReaches M eS dM pM w B cTot (kmpsCfg w st2 (by dsimp only [st2]; omega) cat)
      (kmpsCfg w st3 (by dsimp only [st3]; omega) cat) := by
  intro p B st2 st3
  obtain ⟨hnB, h2sB, hcB, hp3B, _, _, _, _, _, _, _, _, _, _, h64⟩ :=
    kmpsParams_le_regBound M eS dM pM w
  let f : ℕ → KMPSState := fun r =>
    { st2 with
      params := { st2.params with pow3 := 3 ^ r },
      tour := { kmpsInitState.tour with steps := r } }
  have hbd : ∀ r ≤ 2 * p.s + 1, (f r).Bounded B := fun r hr => by
    have hp3r : 3 ^ r ≤ p.pow3 := Nat.pow_le_pow_right (by decide) hr
    simp only [KMPSState.Bounded, f, st2, kmpsInitState]; dsimp only [p, B] at *; omega
  exact reaches_init_loop M eS dM pM (2 * p.s + 1) f st3 (fun _ _ => ⟨rfl, rfl⟩) ⟨rfl, rfl⟩
    (fun r hr => ⟨by simp [kmpsStep, kmpsStepInit, kmpsInitState, f, st2, hr, pow_succ, mul_comm],
      hbd r (by omega)⟩)
    ⟨by simp [kmpsStep, kmpsStepInit, kmpsInitState, f, st2, st3, p, kmpsParams, pow3Window,
      cleanTapeBase, ptmWCard, initCleanCode], hbd (2 * p.s + 1) le_rfl⟩

private theorem reaches_init_mode3 {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w cat : List Bool} {cTot : ℕ} :
    let p := kmpsParams M eS dM pM w
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    let st3 : KMPSState :=
      { kmpsInitState with
        head := { kmpsInitState.head with mode := 3, inPos := 1, tgtIn := 1, tgtCat := 0 },
        params := { kmpsInitState.params with
          n := p.n, s := p.s, c := p.c, pow3 := p.pow3,
          wCard := p.wCard, b := 1, kThr := 1, initCode := p.initCode },
        tour := { kmpsInitState.tour with steps := 2 * p.s + 1 } }
    let st4 : KMPSState :=
      { st3 with
        head := { st3.head with mode := 4 },
        params := { st3.params with
          b := p.b, kThr := p.kThr, mSteps := p.mSteps,
          extraBase := p.extraBase, dPow := 0, lPow := 1 } }
    KMPSReaches M eS dM pM w B cTot (kmpsCfg w st3 (by dsimp only [st3]; omega) cat)
      (kmpsCfg w st4 (by dsimp only [st4, st3]; omega) cat) := by
  intro p B st3 st4
  obtain ⟨hnB, h2sB, hcB, hp3B, hWB, hbB, h2bB, _, _, _, _, _, _, hinitB, h64⟩ :=
    kmpsParams_le_regBound M eS dM pM w
  set clogW := Nat.clog 2 (p.wCard + 1)
  let f : ℕ → KMPSState := fun r =>
    { st3 with params := { st3.params with b := r + 1, kThr := 2 ^ r } }
  have hbd : ∀ r ≤ clogW, (f r).Bounded B := fun r hr => by
    have h2r : 2 ^ r ≤ 2 ^ p.b := Nat.pow_le_pow_right (by decide)
      (by dsimp only [p, kmpsParams, clogW] at hr ⊢; omega)
    have hrb : r + 1 ≤ p.b := by dsimp only [p, kmpsParams, clogW] at hr ⊢; omega
    simp only [KMPSState.Bounded, f, st3, kmpsInitState]; dsimp only [p, B] at *; omega
  exact reaches_init_loop M eS dM pM clogW f st4 (fun _ _ => ⟨rfl, rfl⟩) ⟨rfl, rfl⟩
    (fun r hr => by
      have hlt : 2 ^ r < p.wCard + 1 :=
        by_contra fun hge =>
          absurd ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
            (show p.wCard + 1 ≤ 2 ^ r by omega)) (by omega)
      exact ⟨by simp [kmpsStep, kmpsStepInit, kmpsInitState, f, st3, hlt, pow_succ, mul_comm],
        hbd r (by omega)⟩)
    ⟨by
      have hge3 : ¬ 2 ^ clogW < p.wCard + 1 := not_lt.mpr (Nat.le_pow_clog (by decide) _)
      have hkt_eq : (2 * 2 ^ clogW) * (2 * 2 ^ clogW) = p.kThr := by
        have h1 : 2 * 2 ^ clogW = 2 ^ p.b := by
          dsimp only [p, kmpsParams, clogW]; rw [pow_succ, mul_comm]
        rw [h1, ← sq, ← pow_mul, mul_comm p.b 2]; rfl
      have hb_eq : clogW + 1 = p.b := rfl
      simp only [kmpsStep, kmpsStepInit, kmpsInitState, f, st3, st4, hge3, ↓reduceIte,
        hkt_eq, hb_eq]
      simp [p, kmpsParams],
      hbd clogW le_rfl⟩

private theorem reaches_init_mode4 {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w cat : List Bool} {cTot : ℕ} :
    let p := kmpsParams M eS dM pM w
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    let st4 : KMPSState :=
      { kmpsInitState with
        head := { kmpsInitState.head with mode := 4, inPos := 1, tgtIn := 1, tgtCat := 0 },
        params := { kmpsInitState.params with
          n := p.n, s := p.s, c := p.c, pow3 := p.pow3, wCard := p.wCard, b := p.b,
          kThr := p.kThr, mSteps := p.mSteps, extraBase := p.extraBase, dPow := 0, lPow := 1,
          initCode := p.initCode },
        tour := { kmpsInitState.tour with steps := 2 * p.s + 1 } }
    let st40 : KMPSState :=
      { kmpsInitState with
        head := { kmpsInitState.head with mode := 40, inPos := 1, tgtIn := 1, tgtCat := 0 },
        params := p,
        comp := { kmpsInitState.comp with compT := 0, actOff := 0, inBrute := false },
        tour := { kmpsInitState.tour with steps := 2 * p.s + 1 } }
    KMPSReaches M eS dM pM w B cTot (kmpsCfg w st4 (by dsimp only [st4]; omega) cat)
      (kmpsCfg w st40 (by dsimp only [st40]; omega) cat) := by
  intro p B st4 st40
  obtain ⟨hnB, h2sB, hcB, hp3B, hWB, hbB, _, hkB, hmB, hdB, hlB, _, hexB, hinitB, h64⟩ :=
    kmpsParams_le_regBound M eS dM pM w
  let f : ℕ → KMPSState := fun r =>
    { st4 with params := { st4.params with dPow := r, lPow := 2 ^ r } }
  have hbd : ∀ r ≤ p.dPow, (f r).Bounded B := fun r hr => by
    have h2r : 2 ^ r ≤ p.lPow := Nat.pow_le_pow_right (by decide) hr
    simp only [KMPSState.Bounded, f, st4, kmpsInitState]; dsimp only [p, B] at *; omega
  exact reaches_init_loop M eS dM pM p.dPow f st40 (fun _ _ => ⟨rfl, rfl⟩) ⟨rfl, rfl⟩
    (fun r hr => by
      have hlt : 2 ^ r < p.kThr + 1 := by
        have hd : p.dPow = Nat.clog 2 (p.kThr + 1) := rfl
        exact by_contra fun hge =>
          absurd ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
            (show p.kThr + 1 ≤ 2 ^ r by omega)) (by omega)
      exact ⟨by simp [kmpsStep, kmpsStepInit, kmpsInitState, f, st4, hlt, pow_succ, mul_comm],
        hbd r (by omega)⟩)
    ⟨by
      have hge4 : ¬ 2 ^ p.dPow < p.kThr + 1 := not_lt.mpr (Nat.le_pow_clog (by decide) _)
      simp only [kmpsStep, kmpsStepInit, kmpsInitState, f, st4, st40, hge4, ↓reduceIte]
      simp [p, kmpsParams, ptmBitWidth],
      hbd p.dPow le_rfl⟩

/-- Complete Phase 0 startup (`modes 0..4`): from `initCfg w cat`, computes `kmpsParams` and
reaches `mode = 40` with `compT = 0, actOff = 0, inBrute = false`, leaving `cat` untouched. -/
theorem reaches_init {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w cat : List Bool} {cTot : ℕ} :
    let p := kmpsParams M eS dM pM w
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    let st40 : KMPSState :=
      { kmpsInitState with
        head := { kmpsInitState.head with mode := 40, inPos := 1, tgtIn := 1, tgtCat := 0 },
        params := p,
        comp := { kmpsInitState.comp with compT := 0, actOff := 0, inBrute := false },
        tour := { kmpsInitState.tour with steps := 2 * p.s + 1 } }
    KMPSReaches M eS dM pM w B cTot
      ((kmpsStepMachine M eS dM pM).initCfg w cat)
      (kmpsCfg w st40 (by dsimp only [st40]; omega) cat) ∧ st40.Bounded B := by
  intro p B st40
  obtain ⟨hnB, h2sB, hcB, hp3B, hWB, hbB, _, hkB, hmB, hdB, hlB, hbwB, hexB, hinitB, h64⟩ :=
    kmpsParams_le_regBound M eS dM pM w
  have hn1B : w.length + 1 ≤ B := by
    have : p.n = w.length := rfl
    dsimp only [p, B] at this hnB ⊢
    omega
  have h0 := reaches_init_mode0 M eS dM pM (w := w) (cat := cat) (B := B) (cTot := cTot) h64 hn1B
  let st1a : KMPSState :=
    { kmpsInitState with
      head := { kmpsInitState.head with
        mode := 1, inPos := w.length + 1, tgtIn := 1, tgtCat := 0 },
      params := { kmpsInitState.params with
        n := w.length, s := 0, c := pM.eval w.length, pow3 := 1 } }
  have hB1a : st1a.Bounded B := by
    have hn : p.n = w.length := rfl
    have hc : p.c = pM.eval w.length := rfl
    simp only [KMPSState.Bounded, st1a, kmpsInitState]
    dsimp only [p, B] at *
    omega
  have hal := reaches_align M eS dM pM (w := w) st1a cat (by dsimp only [st1a]; decide) hB1a
    (by dsimp only [st1a]; omega) (by dsimp only [st1a]; omega)
    (Nat.zero_le cTot) (Nat.zero_le cTot)
  refine ⟨((((h0.trans hal).trans (reaches_init_mode1 M eS dM pM)).trans
    (reaches_init_mode2 M eS dM pM)).trans (reaches_init_mode3 M eS dM pM)).trans
    (reaches_init_mode4 M eS dM pM), ?_⟩
  simp only [KMPSState.Bounded, st40, kmpsInitState]
  dsimp only [p, B] at *
  omega

/-! ### Phase 3: Catalytic bit-slice read/clear & XOR-write (`modes 14..17`) -/

/-- Read (and optionally clear) a `len`-bit slice `[off .. off + len)` into `bits.acc`. -/
theorem reaches_readBits {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {B cTot : ℕ}
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hmode : st.head.mode = 14) (hidx0 : st.bits.idx = 0) (hacc0 : st.bits.acc = 0)
    (hpow0 : st.bits.pow2 = 1) (hoff : st.bits.off + st.bits.len ≤ cTot)
    (hoffB : st.bits.off + st.bits.len ≤ B) (hpowB : 2 ^ st.bits.len ≤ B)
    (hB : st.Bounded B) (hB64 : 64 ≤ B)
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    ∃ (cat' : List Bool) (tgtCat' : ℕ),
      cat'.length = cTot ∧ tgtCat' ≤ cTot ∧ tgtCat' ≤ B ∧
      (∀ j < cTot, cat'.getD j false =
        if st.bits.clear ∧ st.bits.off ≤ j ∧ j < st.bits.off + st.bits.len then false
        else cat.getD j false) ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := st.bits.ret, inPos := st.head.tgtIn,
            catPos := tgtCat', tgtCat := tgtCat' },
          bits := { st.bits with
            idx := st.bits.len, acc := readBitsVal cat st.bits.off st.bits.len,
            pow2 := 2 ^ st.bits.len } }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' htgtIn cat') ∧
        st'.Bounded B := by
  obtain ⟨_, _, htiB, _, htcB⟩ := hB.head_le
  obtain ⟨hboB, hblB, _, _, _, hbrB⟩ := hB.bits_le
  have hloop : ∀ r ≤ st.bits.len,
      ∃ (catR : List Bool) (tcR : ℕ),
        catR.length = cTot ∧ tcR ≤ cTot ∧ tcR ≤ B ∧
        (∀ j < cTot, catR.getD j false =
          if st.bits.clear ∧ st.bits.off ≤ j ∧ j < st.bits.off + r then false
          else cat.getD j false) ∧
        let stR : KMPSState :=
          { st with
            head := { st.head with
              mode := 14, inPos := st.head.tgtIn, catPos := tcR, tgtCat := tcR },
            bits := { st.bits with
              idx := r, acc := readBitsVal cat st.bits.off r, pow2 := 2 ^ r } }
        KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w stR htgtIn catR) ∧
          stR.Bounded B := by
    intro r
    induction r with
    | zero =>
      intro _
      have hal := reaches_align M eS dM pM st cat (by omega) hB hin htgtIn hcat htgtCat
      have hst : { st with head := { st.head with
          inPos := st.head.tgtIn, catPos := st.head.tgtCat } } =
          { st with
            head := { st.head with
              mode := 14, inPos := st.head.tgtIn,
              catPos := st.head.tgtCat, tgtCat := st.head.tgtCat },
            bits := { st.bits with idx := 0, acc := 0, pow2 := 1 } } := by
        rcases st with ⟨⟨m, ip, ti, cp, tc⟩, p, co, tr, ⟨o, l, ix, ac, pw2, cl, rt⟩,
          q, sr, pw, rp⟩
        dsimp only at hmode hidx0 hacc0 hpow0
        subst hmode
        subst hidx0
        subst hacc0
        subst hpow0
        rfl
      refine ⟨cat, st.head.tgtCat, hlenCat, htgtCat, htcB,
        fun j _ => by
          have hno : ¬(st.bits.clear = true ∧ st.bits.off ≤ j ∧ j < st.bits.off + 0) := by omega
          simp only [hno, ↓reduceIte],
        by simpa only [readBitsVal, pow_zero, hst] using hal,
        (hB.with_head (by omega) htiB htiB htcB htcB).with_bits hboB hblB (Nat.zero_le _)
          (Nat.zero_le _) (by omega) hbrB⟩
    | succ r ih =>
      intro hr
      obtain ⟨catR, tcR, hlenR, htcR, htcRB, hgetR, hreachR, hBR⟩ := ih (by omega)
      let stR : KMPSState :=
        { st with
          head := { st.head with
            mode := 14, inPos := st.head.tgtIn, catPos := tcR, tgtCat := tcR },
          bits := { st.bits with idx := r, acc := readBitsVal cat st.bits.off r, pow2 := 2 ^ r } }
      let addr := st.bits.off + r
      have haddr_lt : addr < cTot := by
        dsimp only [addr]
        omega
      have haddrB : addr ≤ B := by
        dsimp only [addr]
        omega
      let st15a : KMPSState := { stR with head := { stR.head with mode := 15, tgtCat := addr } }
      have hB15a : st15a.Bounded B := hBR.with_head (by omega) htiB htiB htcRB haddrB
      have hbitEq : catR.getD addr false = cat.getD addr false := by
        rw [hgetR addr haddr_lt]
        simp [addr]
      let fl := st.bits.clear && cat.getD addr false
      let cat' := if fl then flipBitList catR addr else catR
      let stNext : KMPSState :=
        { st with
          head := { st.head with
            mode := 14, inPos := st.head.tgtIn, catPos := addr, tgtCat := addr },
          bits := { st.bits with
            idx := r + 1, acc := readBitsVal cat st.bits.off (r + 1), pow2 := 2 ^ (r + 1) } }
      have hr14 := kmpsSingle_aligned M eS dM pM (w := w) (st := stR) (st' := st15a)
        (hin := htgtIn) (cat := catR) (fl := false)
        (by simp [kmpsStep, kmpsStepBits, stR, st15a, addr, show r < st.bits.len by omega])
        hBR htcR rfl rfl
      have hr15 := reaches_align_step M eS dM pM (w := w) (st := st15a) (st' := stNext)
        (hin := htgtIn) (htgtIn := htgtIn) (cat := catR) (fl := fl)
        (by dsimp only [st15a]; decide) hB15a htcR haddr_lt.le
        (by
          simp only [kmpsStep, kmpsStepBits, st15a, stR, stNext,
            catalyticTape_at_nat (hlenR.symm ▸ haddr_lt), hbitEq, Option.getD_some]
          simp [readBitsVal, pow_succ, mul_comm, fl, addr]) rfl rfl
      have h2r1 : 2 ^ (r + 1) ≤ B := (Nat.pow_le_pow_right (by decide) hr).trans hpowB
      have hBNext : stNext.Bounded B :=
        (hB.with_head (by omega) htiB htiB haddrB haddrB).with_bits hboB hblB (by omega)
          ((readBitsVal_lt cat st.bits.off (r + 1)).le.trans h2r1) h2r1 hbrB
      refine ⟨cat', addr, by rw [length_ite_flipBitList, hlenR], haddr_lt.le, haddrB,
        fun j hj => ?_, (hreachR.trans hr14).trans hr15, hBNext⟩
      rw [getD_ite_flipBitList (hlenR.symm ▸ haddr_lt)]
      by_cases hja : j = addr
      · rw [ite_eq_left hja, hja, hbitEq]
        have hinR : st.bits.off ≤ addr ∧ addr < st.bits.off + (r + 1) := by
          dsimp only [addr]
          omega
        cases hcl : st.bits.clear <;> cases hcb : cat.getD addr false
        all_goals
          simp only [List.getD_eq_getElem?_getD] at hcb
          simp [fl, hcl, hcb, hinR]
      · rw [ite_eq_right hja, hgetR j hj]
        have hiff : (st.bits.off ≤ j ∧ j < st.bits.off + r) ↔
            (st.bits.off ≤ j ∧ j < st.bits.off + (r + 1)) := by
          dsimp only [addr] at hja
          omega
        simp [hiff]
  obtain ⟨cat', tc', hlen', htc', htcB', hget', hreach', hB'⟩ := hloop st.bits.len le_rfl
  let stEnd : KMPSState :=
    { st with
      head := { st.head with mode := 14, inPos := st.head.tgtIn, catPos := tc', tgtCat := tc' },
      bits := { st.bits with
        idx := st.bits.len, acc := readBitsVal cat st.bits.off st.bits.len,
        pow2 := 2 ^ st.bits.len } }
  let stOut : KMPSState := { stEnd with head := { stEnd.head with mode := st.bits.ret } }
  exact ⟨cat', tc', hlen', htc', htcB', hget',
    hreach'.trans (kmpsSingle_aligned M eS dM pM (st' := stOut) (fl := false)
      (by simp [kmpsStep, kmpsStepBits, stEnd, stOut]) hB' htc' rfl rfl),
    hB'.with_head_mode hbrB⟩

/-- XOR-write the lowest `len` bits of `bits.acc` onto slice `[off .. off + len)`. -/
theorem reaches_writeBits {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {B cTot : ℕ}
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hmode : st.head.mode = 16) (hidx0 : st.bits.idx = 0)
    (hoff : st.bits.off + st.bits.len ≤ cTot) (hoffB : st.bits.off + st.bits.len ≤ B)
    (hB : st.Bounded B) (hB64 : 64 ≤ B)
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    ∃ (cat' : List Bool) (tgtCat' : ℕ),
      cat'.length = cTot ∧ tgtCat' ≤ cTot ∧ tgtCat' ≤ B ∧
      (∀ j < cTot, cat'.getD j false =
        if st.bits.off ≤ j ∧ j < st.bits.off + st.bits.len then
          (cat.getD j false) ^^ st.bits.acc.testBit (j - st.bits.off)
        else cat.getD j false) ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := st.bits.ret, inPos := st.head.tgtIn,
            catPos := tgtCat', tgtCat := tgtCat' },
          bits := { st.bits with idx := st.bits.len } }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' htgtIn cat') ∧
        st'.Bounded B := by
  obtain ⟨_, _, htiB, _, htcB⟩ := hB.head_le
  obtain ⟨hboB, hblB, _, hbaB, hbpB, hbrB⟩ := hB.bits_le
  have hloop : ∀ r ≤ st.bits.len,
      ∃ (catR : List Bool) (tcR : ℕ),
        catR.length = cTot ∧ tcR ≤ cTot ∧ tcR ≤ B ∧
        (∀ j < cTot, catR.getD j false =
          if st.bits.off ≤ j ∧ j < st.bits.off + r then
            (cat.getD j false) ^^ st.bits.acc.testBit (j - st.bits.off)
          else cat.getD j false) ∧
        let stR : KMPSState :=
          { st with
            head := { st.head with
              mode := 16, inPos := st.head.tgtIn, catPos := tcR, tgtCat := tcR },
            bits := { st.bits with idx := r } }
        KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w stR htgtIn catR) ∧
          stR.Bounded B := by
    intro r
    induction r with
    | zero =>
      intro _
      have hal := reaches_align M eS dM pM st cat (by omega) hB hin htgtIn hcat htgtCat
      have hst : { st with head := { st.head with
          inPos := st.head.tgtIn, catPos := st.head.tgtCat } } =
          { st with
            head := { st.head with
              mode := 16, inPos := st.head.tgtIn,
              catPos := st.head.tgtCat, tgtCat := st.head.tgtCat },
            bits := { st.bits with idx := 0 } } := by
        rcases st with ⟨⟨m, ip, ti, cp, tc⟩, p, co, tr, ⟨o, l, ix, ac, pw2, cl, rt⟩,
          q, sr, pw, rp⟩
        dsimp only at hmode hidx0
        subst hmode
        subst hidx0
        rfl
      refine ⟨cat, st.head.tgtCat, hlenCat, htgtCat, htcB, fun j _ => by simp,
        by simpa only [hst] using hal,
        (hB.with_head (by omega) htiB htiB htcB htcB).with_bits hboB hblB (Nat.zero_le _)
          hbaB hbpB hbrB⟩
    | succ r ih =>
      intro hr
      obtain ⟨catR, tcR, hlenR, htcR, htcRB, hgetR, hreachR, hBR⟩ := ih (by omega)
      let stR : KMPSState :=
        { st with
          head := { st.head with
            mode := 16, inPos := st.head.tgtIn, catPos := tcR, tgtCat := tcR },
          bits := { st.bits with idx := r } }
      let addr := st.bits.off + r
      have haddr_lt : addr < cTot := by
        dsimp only [addr]
        omega
      have haddrB : addr ≤ B := by
        dsimp only [addr]
        omega
      let st17a : KMPSState := { stR with head := { stR.head with mode := 17, tgtCat := addr } }
      have hB17a : st17a.Bounded B := hBR.with_head (by omega) htiB htiB htcRB haddrB
      let fl := st.bits.acc.testBit r
      let cat' := if fl then flipBitList catR addr else catR
      let stNext : KMPSState :=
        { st with
          head := { st.head with
            mode := 16, inPos := st.head.tgtIn, catPos := addr, tgtCat := addr },
          bits := { st.bits with idx := r + 1 } }
      have hr16 := kmpsSingle_aligned M eS dM pM (w := w) (st := stR) (st' := st17a)
        (hin := htgtIn) (cat := catR) (fl := false)
        (by simp [kmpsStep, kmpsStepBits, stR, st17a, addr, show r < st.bits.len by omega])
        hBR htcR rfl rfl
      have hr17 := reaches_align_step M eS dM pM (w := w) (st := st17a) (st' := stNext)
        (hin := htgtIn) (htgtIn := htgtIn) (cat := catR) (fl := fl)
        (by dsimp only [st17a]; decide) hB17a htcR haddr_lt.le
        (by simp [kmpsStep, kmpsStepBits, st17a, stR, stNext, fl, addr]) rfl rfl
      have hBNext : stNext.Bounded B :=
        (hB.with_head (by omega) htiB htiB haddrB haddrB).with_bits hboB hblB (by omega)
          hbaB hbpB hbrB
      refine ⟨cat', addr, by rw [length_ite_flipBitList, hlenR], haddr_lt.le, haddrB,
        fun j hj => ?_, (hreachR.trans hr16).trans hr17, hBNext⟩
      rw [getD_ite_flipBitList (hlenR.symm ▸ haddr_lt)]
      by_cases hja : j = addr
      · subst hja
        have hinR : st.bits.off ≤ addr ∧ addr < st.bits.off + (r + 1) := by
          dsimp only [addr]
          omega
        have hsub : addr - st.bits.off = r := by
          dsimp only [addr]
          omega
        have hr0 : catR.getD addr false = cat.getD addr false := by
          rw [hgetR addr haddr_lt]
          simp [addr]
        simp only [hr0, fl, hinR, hsub, and_self, ↓reduceIte]
      · rw [ite_eq_right hja, hgetR j hj]
        have hiff : (st.bits.off ≤ j ∧ j < st.bits.off + r) ↔
            (st.bits.off ≤ j ∧ j < st.bits.off + (r + 1)) := by
          dsimp only [addr] at hja
          omega
        simp [hiff]
  obtain ⟨cat', tc', hlen', htc', htcB', hget', hreach', hB'⟩ := hloop st.bits.len le_rfl
  let stEnd : KMPSState :=
    { st with
      head := { st.head with mode := 16, inPos := st.head.tgtIn, catPos := tc', tgtCat := tc' },
      bits := { st.bits with idx := st.bits.len } }
  let stOut : KMPSState := { stEnd with head := { stEnd.head with mode := st.bits.ret } }
  exact ⟨cat', tc', hlen', htc', htcB', hget',
    hreach'.trans (kmpsSingle_aligned M eS dM pM (st' := stOut) (fl := false)
      (by simp [kmpsStep, kmpsStepBits, stEnd, stOut]) hB' htc' rfl rfl),
    hB'.with_head_mode hbrB⟩

end Cslib.Complexity.CatalyticStep
