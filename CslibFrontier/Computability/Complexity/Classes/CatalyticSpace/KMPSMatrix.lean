/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Catalytic.TransparentProgram
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.KMPSPhases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Macro-step reachability for KMPS `ZMod (2 ^ m)` matrix arithmetic and powering (`modes 25..32`)

Formalizes the region `C` matrix register file view and compositional `KMPSReaches` theorems for
`kmpsStepMat` (`modes 25..32`):

- Single-bit ripple-carry / ripple-borrow arithmetic (`reaches_ripple`, `reaches_ripple_matEntry`).
- Matrix entry addition via `reaches_queryEntry` (`reaches_matAdd_cell`, `reaches_matAdd_row`,
  `reaches_matAdd`).
- Schoolbook bitwise matrix multiply-accumulate (`reaches_matMul`).
- Iterative base-37 stack-machine simulation of `matPowIterStep` (`reaches_matPowPass`), updating
  matrix register `0` by `± A ^ (2 ^ d)` while restoring registers `1..2d` and preserving regions
  `A` and `B` bit-for-bit.

Consumed directly by `CompressOrCompute.lean` for the streaming threshold solver and catalytic
class collapses.
-/

public section

namespace Cslib.Complexity.CatalyticStep

open Cslib.Complexity Cslib.Catalytic
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeMachine

/-! ### Fast aligned-step dispatchers and region `C` matrix register file -/

/-- Fast macro-step reduction for aligned configurations in `kmpsStepMat` (`modes 25..32`). -/
theorem macroStep_aligned_mat {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {st : KMPSState}
    (hin : st.head.inPos < w.length + 2) {cat : List Bool}
    (h1 : 25 ≤ st.head.mode) (h2 : st.head.mode ≤ 32)
    (hi : st.head.inPos = st.head.tgtIn) (hc : st.head.catPos = st.head.tgtCat) :
    (kmpsStepMachine M eS dM pM).macroStep w (kmpsCfg w st hin cat) =
      match kmpsStepMat
          ⟨st, inputSymAt w ⟨st.head.inPos, hin⟩, catalyticTape cat (st.head.catPos : ℤ)⟩ with
      | .halt b =>
        { state := none, out := some b, inPos := ⟨st.head.inPos, hin⟩,
          catTape := catalyticTape cat, catPos := (st.head.catPos : ℤ) }
      | .cont st' inDir fl catDir =>
        { state := some st', out := none,
          inPos := moveInputPos ⟨st.head.inPos, hin⟩ inDir.toSign,
          catTape := if fl then flipCell (catalyticTape cat) (st.head.catPos : ℤ)
            else catalyticTape cat,
          catPos := (st.head.catPos : ℤ) + catDir.toInt } := by
  simp only [CatalyticStepMachine.macroStep, kmpsStepMachine, kmpsStep, kmpsCfg]
  have h0 : ¬ st.head.mode = 0 := by omega
  have h4 : ¬ st.head.mode ≤ 4 := by omega
  have h13 : ¬ st.head.mode ≤ 13 := by omega
  have h17 : ¬ st.head.mode ≤ 17 := by omega
  have h24 : ¬ st.head.mode ≤ 24 := by omega
  simp only [h0, hi, hc, lt_irrefl, h4, h13, h17, h24, h2, ↓reduceIte]
  generalize kmpsStepMat
    ⟨st, inputSymAt w ⟨st.head.tgtIn, hi ▸ hin⟩, catalyticTape cat (st.head.tgtCat : ℤ)⟩ = act
  cases act <;> rfl

private theorem kmpsStepMat_mode25 (x : StepInput KMPSState) (h : x.state.head.mode = 25) :
    kmpsStepMat x =
      if x.state.rip.pos < x.state.params.bitW then
        .cont { x.state with head := { x.state.head with
          mode := 26, tgtCat := x.state.rip.base + x.state.rip.pos } } .stay false .stay
      else .cont { x.state with head := { x.state.head with mode := x.state.rip.ret } }
        .stay false .stay := by
  unfold kmpsStepMat; simp only [h, ↓reduceIte]

private theorem kmpsStepMat_mode26 (x : StepInput KMPSState) (h : x.state.head.mode = 26) :
    kmpsStepMat x =
      let bit := x.catSym.getD false
      let contRip := if x.state.rip.sign then bit else !bit
      .cont { x.state with
        head := { x.state.head with mode := if contRip then 25 else x.state.rip.ret },
        rip := { x.state.rip with pos := x.state.rip.pos + 1 } } .stay true .stay := by
  unfold kmpsStepMat; simp only [h, show ¬(26 = 25) by decide, ↓reduceIte]

private theorem kmpsStepMat_mode27 (x : StepInput KMPSState) (h : x.state.head.mode = 27) :
    kmpsStepMat x =
      if 0 < x.state.query.val then
        let base := matBitAddr x.state.params.extraBase x.state.params.kThr x.state.params.bitW
          x.state.pow.dst x.state.pow.u x.state.pow.v 0
        .cont { x.state with
          head := { x.state.head with mode := 25 },
          query := { x.state.query with val := x.state.query.val - 1 },
          rip := KMPSRip.mk base 0 x.state.pow.sign 27 } .stay false .stay
      else .cont { x.state with
        head := { x.state.head with mode := 28 },
        pow := { x.state.pow with v := x.state.pow.v + 1 } } .stay false .stay := by
  unfold kmpsStepMat
  simp only [h, show ¬(27 = 25) by decide, show ¬(27 = 26) by decide, ↓reduceIte]

private theorem kmpsStepMat_mode28 (x : StepInput KMPSState) (h : x.state.head.mode = 28) :
    kmpsStepMat x =
      if x.state.pow.u < x.state.params.kThr + 1 then
        if x.state.pow.v < x.state.params.kThr + 1 then
          .cont { x.state with
            head := { x.state.head with mode := 18 },
            query := { x.state.query with u := x.state.pow.u, v := x.state.pow.v } }
            .stay false .stay
        else .cont { x.state with pow := { x.state.pow with u := x.state.pow.u + 1, v := 0 } }
          .stay false .stay
      else .cont { x.state with head := { x.state.head with mode := 32 } } .stay false .stay := by
  unfold kmpsStepMat
  simp only [h, show ¬(28 = 25) by decide, show ¬(28 = 26) by decide, show ¬(28 = 27) by decide,
    ↓reduceIte]

private theorem kmpsStepMat_mode29 (x : StepInput KMPSState) (h : x.state.head.mode = 29) :
    kmpsStepMat x =
      if x.state.pow.u = x.state.params.kThr + 1 then
        .cont { x.state with head := { x.state.head with mode := 32 } } .stay false .stay
      else if x.state.pow.v = x.state.params.kThr + 1 then
        .cont { x.state with pow := { x.state.pow with u := x.state.pow.u + 1, v := 0 } }
          .stay false .stay
      else if x.state.pow.w = x.state.params.kThr + 1 then
        .cont { x.state with pow := { x.state.pow with v := x.state.pow.v + 1, w := 0 } }
          .stay false .stay
      else if x.state.pow.bi = x.state.params.bitW then
        .cont { x.state with pow := { x.state.pow with w := x.state.pow.w + 1, bi := 0 } }
          .stay false .stay
      else if x.state.pow.bj = x.state.params.bitW then
        .cont { x.state with pow := { x.state.pow with bi := x.state.pow.bi + 1, bj := 0 } }
          .stay false .stay
      else
        let addrA := matBitAddr x.state.params.extraBase x.state.params.kThr x.state.params.bitW
          x.state.pow.regA x.state.pow.u x.state.pow.w x.state.pow.bi
        .cont { x.state with head := { x.state.head with mode := 30, tgtCat := addrA } }
          .stay false .stay := by
  unfold kmpsStepMat
  simp only [h, show ¬(29 = 25) by decide, show ¬(29 = 26) by decide, show ¬(29 = 27) by decide,
    show ¬(29 = 28) by decide, ↓reduceIte]

private theorem kmpsStepMat_mode30 (x : StepInput KMPSState) (h : x.state.head.mode = 30) :
    kmpsStepMat x =
      if x.catSym.getD false then
        let addrB := matBitAddr x.state.params.extraBase x.state.params.kThr x.state.params.bitW
          x.state.pow.regB x.state.pow.w x.state.pow.v x.state.pow.bj
        .cont { x.state with head := { x.state.head with mode := 31, tgtCat := addrB } }
          .stay false .stay
      else
        .cont { x.state with
          head := { x.state.head with mode := 29 },
          pow := { x.state.pow with bi := x.state.pow.bi + 1, bj := 0 } } .stay false .stay := by
  unfold kmpsStepMat
  simp only [h, show ¬(30 = 25) by decide, show ¬(30 = 26) by decide, show ¬(30 = 27) by decide,
    show ¬(30 = 28) by decide, show ¬(30 = 29) by decide, ↓reduceIte]

private theorem kmpsStepMat_mode31 (x : StepInput KMPSState) (h : x.state.head.mode = 31) :
    kmpsStepMat x =
      if x.catSym.getD false then
        let base := matBitAddr x.state.params.extraBase x.state.params.kThr x.state.params.bitW
          x.state.pow.dst x.state.pow.u x.state.pow.v 0
        .cont { x.state with
          head := { x.state.head with mode := 25 },
          pow := { x.state.pow with bj := x.state.pow.bj + 1 },
          rip := KMPSRip.mk base (x.state.pow.bi + x.state.pow.bj) x.state.pow.sign 29 }
          .stay false .stay
      else
        .cont { x.state with
          head := { x.state.head with mode := 29 },
          pow := { x.state.pow with bj := x.state.pow.bj + 1 } } .stay false .stay := by
  unfold kmpsStepMat
  simp only [h, show ¬(31 = 25) by decide, show ¬(31 = 26) by decide, show ¬(31 = 27) by decide,
    show ¬(31 = 28) by decide, show ¬(31 = 29) by decide, show ¬(31 = 30) by decide, ↓reduceIte]

private theorem kmpsStepMat_mode32 (x : StepInput KMPSState) (h : x.state.head.mode = 32) :
    kmpsStepMat x =
      let st := x.state; let p := st.params; let pw := st.pow
      if pw.stk = 0 then
        .cont { st with head := { st.head with mode := if st.stream.passSign then 37 else 39 } }
          .stay false .stay
      else
        let code := pw.stk % 37 - 1
        let rest := pw.stk / 37
        let restLen := pw.stkLen - 1
        let ph := code % 9
        let fSign := decide ((code / 9) % 2 = 1)
        let fWT := decide (code / 18 = 1)
        let dst := if restLen = 0 then 0
          else if restLen ≤ p.dPow then
            if fWT then 2 * (p.dPow - restLen) + 2 else 2 * (p.dPow - restLen) + 1
          else 0
        let kLvl := p.dPow - restLen
        if kLvl = 0 then
          .cont { st with
            head := { st.head with mode := 28 },
            pow := { pw with
              stk := rest, stkLen := restLen, dst := dst, sign := fSign, u := 0, v := 0 } }
            .stay false .stay
        else if ph = 8 then
          .cont { st with pow := { pw with stk := rest, stkLen := restLen } } .stay false .stay
        else if ph % 2 = 0 then
          let newCode := (if fWT then 18 else 0) + (if fSign then 9 else 0) + (ph + 1)
          let mulSign := if ph = 0 ∨ ph = 4 then fSign else !fSign
          let k' := kLvl - 1
          .cont { st with
            head := { st.head with mode := 29 },
            pow := { pw with
              stk := rest * 37 + newCode + 1, dst := dst,
              regA := 2 * k' + 1, regB := 2 * k' + 2, sign := mulSign,
              u := 0, v := 0, w := 0, bi := 0, bj := 0 } } .stay false .stay
        else
          let newCode := (if fWT then 18 else 0) + (if fSign then 9 else 0) + (ph + 1)
          let cWT := decide (ph = 3 ∨ ph = 7)
          let cSign := decide (ph = 1 ∨ ph = 3)
          let cCode := (if cWT then 18 else 0) + (if cSign then 9 else 0)
          .cont { st with
            pow := { pw with
              stk := (rest * 37 + newCode + 1) * 37 + cCode + 1,
              stkLen := pw.stkLen + 1 } } .stay false .stay := by
  unfold kmpsStepMat
  simp only [h, show ¬(32 = 25) by decide, show ¬(32 = 26) by decide, show ¬(32 = 27) by decide,
    show ¬(32 = 28) by decide, show ¬(32 = 29) by decide, show ¬(32 = 30) by decide,
    show ¬(32 = 31) by decide, ↓reduceIte]

theorem matBitAddr_add (extraBase kThr bitW reg u v j : ℕ) :
    matBitAddr extraBase kThr bitW reg u v 0 + j = matBitAddr extraBase kThr bitW reg u v j := by
  unfold matBitAddr; omega

theorem matBitAddr_ge (extraBase kThr bitW reg u v j : ℕ) :
    extraBase ≤ matBitAddr extraBase kThr bitW reg u v j := by
  unfold matBitAddr; omega

theorem matBitAddr_le_end {extraBase kThr dPow bitW reg u v : ℕ}
    (hr : reg < 2 * dPow + 1) (hu : u < kThr + 1) (hv : v < kThr + 1) :
    matBitAddr extraBase kThr bitW reg u v 0 + bitW ≤
      extraBase + (2 * dPow + 1) * (kThr + 1) ^ 2 * bitW := by
  unfold matBitAddr
  have h1 : reg * (kThr + 1) + u + 1 ≤ (2 * dPow + 1) * (kThr + 1) := by nlinarith
  have h2 : (reg * (kThr + 1) + u) * (kThr + 1) + v + 1 ≤ (2 * dPow + 1) * (kThr + 1) ^ 2 := by
    nlinarith [sq (kThr + 1)]
  nlinarith

theorem matBitAddr_lt {extraBase kThr dPow bitW reg u v j : ℕ}
    (hr : reg < 2 * dPow + 1) (hu : u < kThr + 1) (hv : v < kThr + 1) (hj : j < bitW) :
    matBitAddr extraBase kThr bitW reg u v j <
      extraBase + (2 * dPow + 1) * (kThr + 1) ^ 2 * bitW := by
  have hle := matBitAddr_le_end (extraBase := extraBase) (dPow := dPow) (bitW := bitW) hr hu hv
  rw [← matBitAddr_add]; omega

theorem matBitAddr_inj {extraBase kThr bitW r₁ u₁ v₁ j₁ r₂ u₂ v₂ j₂ : ℕ}
    (hu₁ : u₁ < kThr + 1) (hv₁ : v₁ < kThr + 1) (hj₁ : j₁ < bitW)
    (hu₂ : u₂ < kThr + 1) (hv₂ : v₂ < kThr + 1) (hj₂ : j₂ < bitW)
    (h : matBitAddr extraBase kThr bitW r₁ u₁ v₁ j₁ =
      matBitAddr extraBase kThr bitW r₂ u₂ v₂ j₂) :
    r₁ = r₂ ∧ u₁ = u₂ ∧ v₁ = v₂ ∧ j₁ = j₂ := by
  have split {a b c d m : ℕ} (hb : b < m) (hd : d < m) (heq : a * m + b = c * m + d) :
      a = c ∧ b = d :=
    have hq : a = c := by nlinarith
    ⟨hq, by rw [hq] at heq; omega⟩
  unfold matBitAddr at h
  have hsub : ((r₁ * (kThr + 1) + u₁) * (kThr + 1) + v₁) * bitW + j₁ =
      ((r₂ * (kThr + 1) + u₂) * (kThr + 1) + v₂) * bitW + j₂ := by omega
  obtain ⟨h1, hj⟩ := split hj₁ hj₂ hsub
  obtain ⟨h2, hv⟩ := split hv₁ hv₂ h1
  obtain ⟨hr, hu⟩ := split hu₁ hu₂ h2
  exact ⟨hr, hu, hv, hj⟩

/-- Bit vector of entry `(reg, u, v)` inside catalytic region `C`. -/
@[expose] def matEntryBits (extraBase kThr bitW : ℕ) (cat : List Bool) (reg u v : ℕ) :
    Fin bitW → Bool :=
  fun j => cat.getD (matBitAddr extraBase kThr bitW reg u v j.val) false

/-- Decoded `(2 * dPow + 1)`-register matrix file over `ZMod (2 ^ bitW)` stored in region `C`. -/
@[expose] def matRegFile (extraBase kThr dPow bitW : ℕ) (cat : List Bool) :
    Fin (2 * dPow + 1) → Matrix (Fin (kThr + 1)) (Fin (kThr + 1)) (ZMod (2 ^ bitW)) :=
  fun r => Matrix.of fun u v => ofBits (matEntryBits extraBase kThr bitW cat r.val u.val v.val)

/-- Agreement of two catalytic tapes everywhere outside region `C = [extraBase .. cNeed)`. -/
@[expose] def SameOutsideRegionC (extraBase cNeed cTot : ℕ) (cat₁ cat₂ : List Bool) : Prop :=
  ∀ j < cTot, (j < extraBase ∨ cNeed ≤ j) → cat₁.getD j false = cat₂.getD j false

theorem SameOutsideRegionC.refl {extraBase cNeed cTot : ℕ} (cat : List Bool) :
    SameOutsideRegionC extraBase cNeed cTot cat cat :=
  fun _ _ _ => rfl

theorem SameOutsideRegionC.trans {extraBase cNeed cTot : ℕ} {c₁ c₂ c₃ : List Bool}
    (h₁ : SameOutsideRegionC extraBase cNeed cTot c₁ c₂)
    (h₂ : SameOutsideRegionC extraBase cNeed cTot c₂ c₃) :
    SameOutsideRegionC extraBase cNeed cTot c₁ c₃ :=
  fun j hj hout => (h₁ j hj hout).trans (h₂ j hj hout)

theorem SameOutsideRegionC.catSlice_eq {extraBase cNeed cTot off c : ℕ}
    {cat₁ cat₂ : List Bool} (h : SameOutsideRegionC extraBase cNeed cTot cat₁ cat₂)
    (hoff : off + c ≤ extraBase) (hex : extraBase ≤ cTot) :
    catSlice cat₁ off c = catSlice cat₂ off c := by
  funext i
  exact h (off + i.val) (by omega) (Or.inl (by omega))

theorem cat_eq_of_matRegFile_eq {extraBase kThr dPow bitW cTot : ℕ} (hbw : 0 < bitW)
    {cat₁ cat₂ : List Bool} (hlen₁ : cat₁.length = cTot) (hlen₂ : cat₂.length = cTot)
    (hmat : matRegFile extraBase kThr dPow bitW cat₁ = matRegFile extraBase kThr dPow bitW cat₂)
    (hout : SameOutsideRegionC extraBase
      (extraBase + (2 * dPow + 1) * (kThr + 1) ^ 2 * bitW) cTot cat₁ cat₂) :
    cat₁ = cat₂ := by
  refine list_eq_of_length_and_getD (hlen₁.trans hlen₂.symm) fun idx hidx => ?_
  rw [hlen₁] at hidx
  by_cases hin : extraBase ≤ idx ∧ idx < extraBase + (2 * dPow + 1) * (kThr + 1) ^ 2 * bitW
  · let off := idx - extraBase
    let j := off % bitW
    let q1 := off / bitW
    let v := q1 % (kThr + 1)
    let q2 := q1 / (kThr + 1)
    let u := q2 % (kThr + 1)
    let r := q2 / (kThr + 1)
    have hoff_lt : off < (2 * dPow + 1) * (kThr + 1) ^ 2 * bitW := by omega
    have hq1_lt : q1 < (2 * dPow + 1) * (kThr + 1) ^ 2 :=
      Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hoff_lt (Nat.mul_comm _ bitW))
    have hq2_lt : q2 < (2 * dPow + 1) * (kThr + 1) := by
      have hsq : (2 * dPow + 1) * (kThr + 1) ^ 2 =
          (kThr + 1) * ((2 * dPow + 1) * (kThr + 1)) := by ring
      exact Nat.div_lt_of_lt_mul (hsq ▸ hq1_lt)
    have hr : r < 2 * dPow + 1 :=
      Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hq2_lt (Nat.mul_comm _ (kThr + 1)))
    have hidx_eq : matBitAddr extraBase kThr bitW r u v j = idx := by
      unfold matBitAddr
      rw [Nat.mul_comm r (kThr + 1), Nat.div_add_mod q2 (kThr + 1),
        Nat.mul_comm q2 (kThr + 1), Nat.div_add_mod q1 (kThr + 1),
        Nat.mul_comm q1 bitW, Nat.add_assoc, Nat.div_add_mod off bitW]
      dsimp only [off]; omega
    have hme := congrFun (congrFun (congrFun hmat ⟨r, hr⟩) ⟨u, Nat.mod_lt _ (Nat.succ_pos _)⟩)
      ⟨v, Nat.mod_lt _ (Nat.succ_pos _)⟩
    have hbits := ofBits_injective (by simpa [matRegFile] using hme)
    simpa [matEntryBits, hidx_eq] using congrFun hbits ⟨j, Nat.mod_lt _ hbw⟩
  · exact hout idx hidx (by omega)

/-- Base-37 frame code matching `kmpsStepMat` (`mode 32`). -/
@[expose] def encFrame (f : MatPowFrame) : ℕ :=
  (if f.whichTarget then 18 else 0) + (if f.sign then 9 else 0) + f.phase.val

/-- Base-37 frame-stack encoding matching `kmpsStepMat` (`mode 32`). -/
@[expose] def encStack (stk : List MatPowFrame) : ℕ :=
  encodeStackBase 37 encFrame stk

private theorem encFrame_lt (f : MatPowFrame) : encFrame f + 1 < 37 := by
  have := f.phase.isLt; unfold encFrame; cases f.whichTarget <;> cases f.sign <;> simp <;> omega

private theorem encFrame_div_18 (f : MatPowFrame) :
    decide (encFrame f / 18 = 1) = f.whichTarget := by
  have := f.phase.isLt; unfold encFrame; cases f.whichTarget <;> cases f.sign <;> simp <;> omega

private theorem encFrame_div_9_mod_2 (f : MatPowFrame) :
    decide (encFrame f / 9 % 2 = 1) = f.sign := by
  have := f.phase.isLt; unfold encFrame; cases f.whichTarget <;> cases f.sign <;> simp <;> omega

private theorem encFrame_mod_9 (f : MatPowFrame) : encFrame f % 9 = f.phase.val := by
  have := f.phase.isLt; unfold encFrame; cases f.whichTarget <;> cases f.sign <;> simp <;> omega

/-- Derived parameter inequalities for matrix arithmetic and streaming phases. -/
theorem kmpsParams_mat_bounds {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) (w : List Bool) :
    0 < (kmpsParams M eS dM pM w).bitW ∧
    (kmpsParams M eS dM pM w).kThr + 1 ≤ kmpsRegBound k (Fintype.card State) dM pM w.length ∧
    (kmpsParams M eS dM pM w).bitW ≤ kmpsRegBound k (Fintype.card State) dM pM w.length ∧
    2 * (kmpsParams M eS dM pM w).bitW ≤ kmpsRegBound k (Fintype.card State) dM pM w.length ∧
    2 * (kmpsParams M eS dM pM w).dPow + 2 ≤ kmpsRegBound k (Fintype.card State) dM pM w.length ∧
    (kmpsParams M eS dM pM w).dPow + 1 ≤ kmpsRegBound k (Fintype.card State) dM pM w.length ∧
    (kmpsParams M eS dM pM w).mSteps ≤ kmpsRegBound k (Fintype.card State) dM pM w.length ∧
    (kmpsParams M eS dM pM w).c ≤ kmpsRegBound k (Fintype.card State) dM pM w.length ∧
    (kmpsParams M eS dM pM w).extraBase ≤ kmpsCNeed k (Fintype.card State) dM pM w.length ∧
    (kmpsParams M eS dM pM w).lPow - 2 < (kmpsParams M eS dM pM w).bitW := by
  obtain ⟨hb1, _, _, _, _, _, hcNeed_eq, hcNeed_B, _, h37, _, _, _, h2kC, h2bwC, _⟩ :=
    kmpsParams_props M eS dM pM w
  have hbw_def : (kmpsParams M eS dM pM w).bitW =
      (kmpsParams M eS dM pM w).lPow * ((kmpsParams M eS dM pM w).dPow + 1) +
        (kmpsParams M eS dM pM w).lPow + 2 := rfl
  have hd_lt : (kmpsParams M eS dM pM w).dPow < 37 ^ (kmpsParams M eS dM pM w).dPow :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by decide) _)
  have h37_pos : 1 ≤ 37 ^ (kmpsParams M eS dM pM w).dPow := Nat.one_le_pow _ _ (by decide)
  have h37_succ : 37 ^ ((kmpsParams M eS dM pM w).dPow + 1) =
      37 * 37 ^ (kmpsParams M eS dM pM w).dPow := by rw [pow_succ, mul_comm]
  have hm_le : (kmpsParams M eS dM pM w).mSteps ≤
      (kmpsParams M eS dM pM w).mSteps * (kmpsParams M eS dM pM w).b :=
    Nat.le_mul_of_pos_right _ hb1
  have hex_def : (kmpsParams M eS dM pM w).extraBase =
      (kmpsParams M eS dM pM w).c +
        (kmpsParams M eS dM pM w).mSteps * (kmpsParams M eS dM pM w).b := rfl
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega⟩

private theorem kmpsParams_lPow_eq {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) (w : List Bool) :
    (kmpsParams M eS dM pM w).lPow = 2 ^ (kmpsParams M eS dM pM w).dPow := rfl

attribute [local irreducible] kmpsParams

/-! ### Ripple-carry / ripple-borrow arithmetic (`modes 25..26`) -/

private theorem rippleAddBit_unfold (m p : ℕ) (bits : Fin m → Bool) :
    rippleAddBit m p bits =
      if hp : p < m then
        let b := bits ⟨p, hp⟩
        let bits' := Function.update bits ⟨p, hp⟩ (!b)
        if b then rippleAddBit m (p + 1) bits' else bits'
      else bits := by
  rw [rippleAddBit]

private theorem rippleSubBit_unfold (m p : ℕ) (bits : Fin m → Bool) :
    rippleSubBit m p bits =
      if hp : p < m then
        let b := bits ⟨p, hp⟩
        let bits' := Function.update bits ⟨p, hp⟩ (!b)
        if b then bits' else rippleSubBit m (p + 1) bits'
      else bits := by
  rw [rippleSubBit]

private theorem ripple_step_eq {m p : ℕ} (hp : p < m) (sign : Bool) (bits : Fin m → Bool) :
    let b := bits ⟨p, hp⟩
    let bits' := Function.update bits ⟨p, hp⟩ (!b)
    (if sign then rippleAddBit m p bits else rippleSubBit m p bits) =
      if (if sign then b else !b) then
        (if sign then rippleAddBit m (p + 1) bits' else rippleSubBit m (p + 1) bits')
      else bits' := by
  cases sign <;> cases hb : bits ⟨p, hp⟩
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
    rw [rippleSubBit_unfold, dite_eq_left hp]; simp [hb]
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true]
    rw [rippleSubBit_unfold, dite_eq_left hp]; simp [hb]
  · simp only [↓reduceIte, Bool.false_eq_true]
    rw [rippleAddBit_unfold, dite_eq_left hp]; simp [hb]
  · simp only [↓reduceIte]
    rw [rippleAddBit_unfold, dite_eq_left hp]; simp [hb]

private theorem reaches_ripple_step {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {B cTot bitW : ℕ}
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hmode : st.head.mode = 25) (hbw : st.params.bitW = bitW) (hlt : st.rip.pos < bitW)
    (hbase : st.rip.base + bitW ≤ cTot) (hbaseB : st.rip.base + bitW ≤ B)
    (hB : st.Bounded B) (h64 : 64 ≤ B)
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let addr := st.rip.base + st.rip.pos
    let bit := cat.getD addr false
    let contRip := if st.rip.sign then bit else !bit
    let cat1 := flipBitList cat addr
    let st1 : KMPSState :=
      { st with
        head := { st.head with
          mode := if contRip then 25 else st.rip.ret,
          inPos := st.head.tgtIn, catPos := addr, tgtCat := addr },
        rip := { st.rip with pos := st.rip.pos + 1 } }
    KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st1 htgtIn cat1) ∧
      st1.Bounded B := by
  intro addr bit contRip cat1 st1
  obtain ⟨_, _, htiB, _, htcB⟩ := hB.head_le
  obtain ⟨hrbB, _, hrrB⟩ := hB.rip_le
  have haddr_lt : addr < cTot := by dsimp only [addr]; omega
  have haddrB : addr ≤ B := by dsimp only [addr]; omega
  have hal25 := reaches_align M eS dM pM st cat (by omega) hB hin htgtIn hcat htgtCat
  let stA : KMPSState :=
    { st with head := { st.head with inPos := st.head.tgtIn, catPos := st.head.tgtCat } }
  let st26a : KMPSState := { stA with head := { stA.head with mode := 26, tgtCat := addr } }
  have hstep25 : (kmpsStepMachine M eS dM pM).macroStep w (kmpsCfg w stA htgtIn cat) =
      kmpsCfg w st26a htgtIn cat := by
    rw [macroStep_aligned_mat M eS dM pM htgtIn (by dsimp only [stA]; omega)
      (by dsimp only [stA]; omega) rfl rfl, kmpsStepMat_mode25 _ hmode]
    simp only [stA, st26a, hbw, hlt, ↓reduceIte, addr, kmpsCfg, moveInputPos_stay, StepDir.toInt,
      add_zero, Bool.false_eq_true]
  have hB26a : st26a.Bounded B :=
    hB.with_head_align.with_head ((by decide : 26 ≤ 64).trans h64) htiB htiB htcB haddrB
  have hal26 := reaches_align M eS dM pM st26a cat (by dsimp only [st26a]; decide) hB26a
    htgtIn htgtIn htgtCat haddr_lt.le
  let st26b : KMPSState := { st26a with head := { st26a.head with catPos := addr } }
  have hB26b : st26b.Bounded B := hB26a.with_head_align
  have hstep26 : (kmpsStepMachine M eS dM pM).macroStep w (kmpsCfg w st26b htgtIn cat) =
      kmpsCfg w st1 htgtIn cat1 := by
    rw [macroStep_aligned_mat M eS dM pM htgtIn (by dsimp only [st26b, st26a]; decide)
      (by dsimp only [st26b, st26a]; decide) rfl rfl, kmpsStepMat_mode26 _ rfl]
    dsimp only [st26b, st26a, stA]
    rw [show st26b.head.catPos = addr from rfl, catalyticTape_at_nat (hlenCat.symm ▸ haddr_lt)]
    simp only [Option.getD_some, ↓reduceIte, catalyticTape_flipBitList, StepDir.toInt, add_zero,
      kmpsCfg, moveInputPos_stay, st1, st26b, st26a, stA, bit, contRip, cat1]
  have hB1 : st1.Bounded B := by
    have hmB : (if contRip then 25 else st.rip.ret) ≤ B := by
      cases contRip
      · exact hrrB
      · exact (by decide : 25 ≤ 64).trans h64
    exact (hB26b.with_head_mode hmB).with_rip hrbB (by omega) hrrB
  refine ⟨((hal25.trans (KMPSReaches.kmpsSingle hstep25 hB.with_head_align htgtCat htgtCat)).trans
      (by simpa only [st26b] using hal26)).trans
      (KMPSReaches.kmpsSingle hstep26 hB26b haddr_lt.le haddr_lt.le), hB1⟩

private theorem reaches_ripple {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {B cTot bitW : ℕ}
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hmode : st.head.mode = 25) (hbw : st.params.bitW = bitW)
    (hbase : st.rip.base + bitW ≤ cTot) (hbaseB : st.rip.base + bitW ≤ B)
    (hB : st.Bounded B) (h64 : 64 ≤ B)
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let bits0 : Fin bitW → Bool := fun j => cat.getD (st.rip.base + j.val) false
    let bits1 : Fin bitW → Bool :=
      if st.rip.sign then rippleAddBit bitW st.rip.pos bits0
      else rippleSubBit bitW st.rip.pos bits0
    ∃ (cat' : List Bool) (pos' tc' : ℕ),
      cat'.length = cTot ∧ tc' ≤ cTot ∧
      (∀ j : Fin bitW, cat'.getD (st.rip.base + j.val) false = bits1 j) ∧
      (∀ j < cTot, (j < st.rip.base ∨ st.rip.base + bitW ≤ j) →
        cat'.getD j false = cat.getD j false) ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := st.rip.ret, inPos := st.head.tgtIn, catPos := tc', tgtCat := tc' },
          rip := { st.rip with pos := pos' } }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' htgtIn cat') ∧
        st'.Bounded B := by
  generalize hrem : bitW - st.rip.pos = rem
  induction rem generalizing st cat hin htgtIn hcat htgtCat with
  | zero =>
    have hge : ¬ st.rip.pos < bitW := by omega
    have hal := reaches_align M eS dM pM st cat (by omega) hB hin htgtIn hcat htgtCat
    let stA : KMPSState :=
      { st with head := { st.head with inPos := st.head.tgtIn, catPos := st.head.tgtCat } }
    let stOut : KMPSState := { stA with head := { stA.head with mode := st.rip.ret } }
    have hstep25 : (kmpsStepMachine M eS dM pM).macroStep w (kmpsCfg w stA htgtIn cat) =
        kmpsCfg w stOut htgtIn cat := by
      rw [macroStep_aligned_mat M eS dM pM htgtIn (by dsimp only [stA]; omega)
        (by dsimp only [stA]; omega) rfl rfl, kmpsStepMat_mode25 _ hmode]
      simp only [stA, stOut, hbw, hge, ↓reduceIte, Bool.false_eq_true, kmpsCfg, moveInputPos_stay,
        StepDir.toInt, add_zero]
    refine ⟨cat, st.rip.pos, st.head.tgtCat, hlenCat, htgtCat, fun j => ?_, fun _ _ _ => rfl,
      hal.trans (KMPSReaches.kmpsSingle hstep25 hB.with_head_align htgtCat htgtCat),
      hB.with_head_align.with_head_mode hB.rip_le.2.2⟩
    cases st.rip.sign
    · simp only [Bool.false_eq_true, ↓reduceIte]; rw [rippleSubBit_unfold, dite_eq_right hge]
    · simp only [↓reduceIte]; rw [rippleAddBit_unfold, dite_eq_right hge]
  | succ r ih =>
    have hlt : st.rip.pos < bitW := by omega
    obtain ⟨hreach1, hB1⟩ := reaches_ripple_step M eS dM pM st cat hlenCat hmode hbw hlt hbase
      hbaseB hB h64 hin htgtIn hcat htgtCat
    let addr := st.rip.base + st.rip.pos
    let bit := cat.getD addr false
    let contRip := if st.rip.sign then bit else !bit
    let cat1 := flipBitList cat addr
    have haddr_lt : addr < cTot := by dsimp only [addr]; omega
    have hcat1_in : (fun j : Fin bitW => cat1.getD (st.rip.base + j.val) false) =
        Function.update (fun i : Fin bitW => cat.getD (st.rip.base + i.val) false)
          ⟨st.rip.pos, hlt⟩ (!bit) := by
      funext j
      rw [getD_flipBitList (hlenCat.symm ▸ haddr_lt)]
      by_cases hj : j = ⟨st.rip.pos, hlt⟩
      · subst hj; simp [addr, bit]
      · have hjv : j.val ≠ st.rip.pos := fun h => hj (Fin.ext h)
        have hne : st.rip.base + j.val ≠ addr := by dsimp only [addr]; omega
        simp [hne, hj]
    have hcat1_out : ∀ j < cTot, (j < st.rip.base ∨ st.rip.base + bitW ≤ j) →
        cat1.getD j false = cat.getD j false := fun j _ hout => by
      rw [getD_flipBitList (hlenCat.symm ▸ haddr_lt)]
      simp [show j ≠ addr by dsimp only [addr]; omega]
    have hstep_rip := ripple_step_eq hlt st.rip.sign
      (fun i : Fin bitW => cat.getD (st.rip.base + i.val) false)
    dsimp only at hstep_rip
    rw [← hcat1_in] at hstep_rip
    cases hcr : contRip
    · dsimp only [contRip, bit, addr] at hcr
      refine ⟨cat1, st.rip.pos + 1, addr, by simp [cat1, hlenCat], haddr_lt.le, fun j => ?_,
        hcat1_out, by simpa only [hcr, Bool.false_eq_true, ↓reduceIte] using hreach1,
        by simpa only [hcr, Bool.false_eq_true, ↓reduceIte] using hB1⟩
      have hsr := congrFun hstep_rip j
      simpa only [hcr, Bool.false_eq_true, ↓reduceIte] using hsr.symm
    · dsimp only [contRip, bit, addr] at hcr
      let st1 : KMPSState :=
        { st with
          head := { st.head with
            mode := 25, inPos := st.head.tgtIn, catPos := addr, tgtCat := addr },
          rip := { st.rip with pos := st.rip.pos + 1 } }
      obtain ⟨cat', pos', tc', hlen', htc', hin', hout', hreach2, hB2⟩ :=
        ih st1 cat1 (by simp [cat1, hlenCat]) rfl hbw hbase hbaseB
          (by simpa only [st1, hcr, ↓reduceIte] using hB1) htgtIn htgtIn haddr_lt.le haddr_lt.le
          (by dsimp only [st1]; omega)
      have hreach1' : KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat)
          (kmpsCfg w st1 htgtIn cat1) := by
        simpa only [st1, hcr, ↓reduceIte] using hreach1
      refine ⟨cat', pos', tc', hlen', htc', fun j => ?_,
        fun j hj hout => (hout' j hj hout).trans (hcat1_out j hj hout),
        hreach1'.trans hreach2, hB2⟩
      have hsr := congrFun hstep_rip j
      simp only [hcr, ↓reduceIte] at hsr
      dsimp only [st1] at hin'
      exact (hin' j).trans hsr.symm

private theorem reaches_ripple_matEntry {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot dst u v : ℕ}
    (hcTot : kmpsCNeed k (Fintype.card State) dM pM w.length ≤ cTot)
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : st.params = kmpsParams M eS dM pM w) (hmode : st.head.mode = 25)
    (hdst : dst < 2 * (kmpsParams M eS dM pM w).dPow + 1)
    (hu : u < (kmpsParams M eS dM pM w).kThr + 1)
    (hv : v < (kmpsParams M eS dM pM w).kThr + 1)
    (hbase : st.rip.base = matBitAddr (kmpsParams M eS dM pM w).extraBase
      (kmpsParams M eS dM pM w).kThr (kmpsParams M eS dM pM w).bitW dst u v 0)
    (hB : st.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length))
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let p := kmpsParams M eS dM pM w
    let cNeed := kmpsCNeed k (Fintype.card State) dM pM w.length
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    ∃ (cat' : List Bool) (pos' tc' : ℕ),
      cat'.length = cTot ∧ tc' ≤ cTot ∧
      SameOutsideRegionC p.extraBase cNeed cTot cat' cat ∧
      (∀ (r : Fin (2 * p.dPow + 1)) (u' v' : Fin (p.kThr + 1)),
        matRegFile p.extraBase p.kThr p.dPow p.bitW cat' r u' v' =
          matRegFile p.extraBase p.kThr p.dPow p.bitW cat r u' v' +
            if r.val = dst ∧ u'.val = u ∧ v'.val = v then
              signedOne st.rip.sign * (2 ^ st.rip.pos : ZMod (2 ^ p.bitW))
            else 0) ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := st.rip.ret, inPos := st.head.tgtIn, catPos := tc', tgtCat := tc' },
          rip := { st.rip with pos := pos' } }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' htgtIn cat') ∧
        st'.Bounded B := by
  intro p cNeed B
  obtain ⟨_, _, _, _, _, _, hcNeed_eq, hcNeed_B, h64, _, _, _, _, _, _, _⟩ :=
    kmpsParams_props M eS dM pM w
  have hend : st.rip.base + p.bitW ≤ cNeed := by
    rw [hbase]; dsimp only [p, cNeed]; rw [← hcNeed_eq]; exact matBitAddr_le_end hdst hu hv
  obtain ⟨cat', pos', tc', hlen', htc', hin', hout', hreach', hB'⟩ :=
    reaches_ripple M eS dM pM st cat hlenCat hmode (by rw [hp]) (hend.trans hcTot)
      (hend.trans hcNeed_B) hB h64 hin htgtIn hcat htgtCat
  refine ⟨cat', pos', tc', hlen', htc', fun j hj hout => hout' j hj ?_, fun r u' v' => ?_,
    hreach', hB'⟩
  · have hge := matBitAddr_ge p.extraBase p.kThr p.bitW dst u v 0
    rcases hout with h1 | h2
    · left; dsimp only [p] at hge h1; rw [hbase]; omega
    · right; dsimp only [cNeed] at hend h2; omega
  · by_cases hEq : r.val = dst ∧ u'.val = u ∧ v'.val = v
    · rcases hEq with ⟨hr, hu', hv'⟩
      have h0 : (fun i : Fin p.bitW => cat.getD (st.rip.base + i.val) false) =
          matEntryBits p.extraBase p.kThr p.bitW cat dst u v := by
        funext i; rw [hbase, matBitAddr_add]; rfl
      have hbits : matEntryBits p.extraBase p.kThr p.bitW cat' r.val u'.val v'.val =
          if st.rip.sign then
            rippleAddBit p.bitW st.rip.pos (matEntryBits p.extraBase p.kThr p.bitW cat dst u v)
          else
            rippleSubBit p.bitW st.rip.pos
              (matEntryBits p.extraBase p.kThr p.bitW cat dst u v) := by
        funext j; have h1 := hin' j; rw [h0] at h1
        dsimp only [matEntryBits]; rw [hr, hu', hv', ← matBitAddr_add, ← hbase]; exact h1
      simp only [matRegFile, Matrix.of_apply]
      rw [hbits]
      simp only [hr, hu', hv', and_self, ↓reduceIte]
      cases st.rip.sign
      · simp only [Bool.false_eq_true, ↓reduceIte, ofBits_rippleSubBit, signedOne_false, neg_mul,
          one_mul, sub_eq_add_neg]
      · simp only [↓reduceIte, ofBits_rippleAddBit, signedOne_true, one_mul]
    · have hbits : matEntryBits p.extraBase p.kThr p.bitW cat' r.val u'.val v'.val =
          matEntryBits p.extraBase p.kThr p.bitW cat r.val u'.val v'.val := by
        funext j
        refine hout' _ (lt_of_lt_of_le
          (by dsimp only [p]; rw [← hcNeed_eq]; exact matBitAddr_lt r.isLt u'.isLt v'.isLt j.isLt)
          hcTot) ?_
        by_contra hmid
        push Not at hmid
        rw [hbase] at hmid
        dsimp only [p] at hmid
        have hlt_sub : matBitAddr p.extraBase p.kThr p.bitW r.val u'.val v'.val j.val -
            matBitAddr p.extraBase p.kThr p.bitW dst u v 0 < p.bitW := by
          dsimp only [p]; omega
        have haddr_eq : matBitAddr p.extraBase p.kThr p.bitW r.val u'.val v'.val j.val =
            matBitAddr p.extraBase p.kThr p.bitW dst u v
              (matBitAddr p.extraBase p.kThr p.bitW r.val u'.val v'.val j.val -
                matBitAddr p.extraBase p.kThr p.bitW dst u v 0) := by
          dsimp only [p]
          conv_rhs => rw [← matBitAddr_add]
          omega
        have heq := matBitAddr_inj u'.isLt v'.isLt j.isLt hu hv hlt_sub haddr_eq
        exact hEq ⟨heq.1, heq.2.1, heq.2.2.1⟩
      simp [matRegFile, hbits, hEq]

/-! ### On-the-fly matrix addition (`modes 27..28`) -/

private theorem reaches_matAdd_cell {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot : ℕ}
    (hcTot : kmpsCNeed k (Fintype.card State) dM pM w.length ≤ cTot)
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : st.params = kmpsParams M eS dM pM w) (hmode : st.head.mode = 27)
    (hdst : st.pow.dst < 2 * (kmpsParams M eS dM pM w).dPow + 1)
    (hu : st.pow.u < (kmpsParams M eS dM pM w).kThr + 1)
    (hv : st.pow.v < (kmpsParams M eS dM pM w).kThr + 1)
    (hB : st.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length))
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let p := kmpsParams M eS dM pM w
    let cNeed := kmpsCNeed k (Fintype.card State) dM pM w.length
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    ∃ (cat' : List Bool) (tc' : ℕ) (rp' : KMPSRip),
      cat'.length = cTot ∧ tc' ≤ cTot ∧
      SameOutsideRegionC p.extraBase cNeed cTot cat' cat ∧
      (∀ (r : Fin (2 * p.dPow + 1)) (u' v' : Fin (p.kThr + 1)),
        matRegFile p.extraBase p.kThr p.dPow p.bitW cat' r u' v' =
          matRegFile p.extraBase p.kThr p.dPow p.bitW cat r u' v' +
            if r.val = st.pow.dst ∧ u'.val = st.pow.u ∧ v'.val = st.pow.v then
              signedOne st.pow.sign * (st.query.val : ZMod (2 ^ p.bitW))
            else 0) ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := 28, inPos := st.head.tgtIn, catPos := tc', tgtCat := tc' },
          query := { st.query with val := 0 },
          pow := { st.pow with v := st.pow.v + 1 },
          rip := rp' }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' htgtIn cat') ∧
        st'.Bounded B := by
  intro p cNeed B
  obtain ⟨_, _, _, _, _, _, hcNeed_eq, hcNeed_B, h64, _, _, _, _, _, _, _⟩ :=
    kmpsParams_props M eS dM pM w
  obtain ⟨_, hk1B, _, _, _, _, _, _, _, _⟩ := kmpsParams_mat_bounds M eS dM pM w
  generalize hval : st.query.val = val
  induction val generalizing st cat hin htgtIn hcat htgtCat with
  | zero =>
    have hal := reaches_align M eS dM pM st cat (by omega) hB hin htgtIn hcat htgtCat
    let stA : KMPSState :=
      { st with head := { st.head with inPos := st.head.tgtIn, catPos := st.head.tgtCat } }
    let stOut : KMPSState :=
      { stA with head := { stA.head with mode := 28 }, pow := { st.pow with v := st.pow.v + 1 } }
    have hstep27 : (kmpsStepMachine M eS dM pM).macroStep w (kmpsCfg w stA htgtIn cat) =
        kmpsCfg w stOut htgtIn cat := by
      rw [macroStep_aligned_mat M eS dM pM htgtIn (by dsimp only [stA]; omega)
        (by dsimp only [stA]; omega) rfl rfl, kmpsStepMat_mode27 _ hmode]
      simp only [stA, stOut, hval, lt_irrefl, ↓reduceIte, Bool.false_eq_true, kmpsCfg,
        moveInputPos_stay, StepDir.toInt, add_zero]
    obtain ⟨h1, h2, h3, h4, h5, h6, _, h8, h9, h10⟩ := hB.pow_le
    have hBOut : stOut.Bounded B :=
      (hB.with_head_align.with_head_mode ((by decide : 28 ≤ 64).trans h64)).with_pow
        h1 h2 h3 h4 h5 h6 (by omega) h8 h9 h10
    have hstEq : stOut = { st with
        head := { st.head with
          mode := 28, inPos := st.head.tgtIn, catPos := st.head.tgtCat, tgtCat := st.head.tgtCat },
        query := { st.query with val := 0 }, pow := { st.pow with v := st.pow.v + 1 },
        rip := st.rip } := by
      rcases st with ⟨hd, pr, co, tr, bs, ⟨qu, qv, qva, cn, sn, ss, sf, sc⟩, sr, pw, rp⟩
      dsimp only at hval; subst hval; rfl
    refine ⟨cat, st.head.tgtCat, st.rip, hlenCat, htgtCat, SameOutsideRegionC.refl cat,
      fun r u' v' => by simp,
      by simpa only [← hstEq] using
        hal.trans (KMPSReaches.kmpsSingle hstep27 hB.with_head_align htgtCat htgtCat),
      hstEq ▸ hBOut⟩
  | succ m ih =>
    have hal := reaches_align M eS dM pM st cat (by omega) hB hin htgtIn hcat htgtCat
    let stA : KMPSState :=
      { st with head := { st.head with inPos := st.head.tgtIn, catPos := st.head.tgtCat } }
    let base := matBitAddr p.extraBase p.kThr p.bitW st.pow.dst st.pow.u st.pow.v 0
    let st25 : KMPSState :=
      { stA with
        head := { stA.head with mode := 25 }, query := { st.query with val := m },
        rip := { base := base, pos := 0, sign := st.pow.sign, ret := 27 } }
    have hstep27 : (kmpsStepMachine M eS dM pM).macroStep w (kmpsCfg w stA htgtIn cat) =
        kmpsCfg w st25 htgtIn cat := by
      rw [macroStep_aligned_mat M eS dM pM htgtIn (by dsimp only [stA]; omega)
        (by dsimp only [stA]; omega) rfl rfl, kmpsStepMat_mode27 _ hmode]
      simp only [stA, st25, hval, Nat.succ_pos, ↓reduceIte, add_tsub_cancel_right, hp, p, base,
        Bool.false_eq_true, kmpsCfg, moveInputPos_stay, StepDir.toInt, add_zero]
    have hbaseB : base ≤ B := by
      have h1 := matBitAddr_le_end (extraBase := p.extraBase) (dPow := p.dPow) (bitW := p.bitW)
        hdst hu hv
      dsimp only [base, p, B] at h1 ⊢; omega
    obtain ⟨hqu, hqv, hqva, hsn, hss, hsc⟩ := hB.query_le
    have hB25 : st25.Bounded B :=
      ((hB.with_head_align.with_head_mode ((by decide : 25 ≤ 64).trans h64)).with_query
        hqu hqv (by omega) hsn hss hsc).with_rip hbaseB (Nat.zero_le _)
        ((by decide : 27 ≤ 64).trans h64)
    obtain ⟨cat1, pos1, tc1, hlen1, htc1, hout1, hmat1, hreach25, hB1⟩ :=
      reaches_ripple_matEntry M eS dM pM hcTot st25 cat hlenCat hp rfl hdst hu hv rfl hB25
        htgtIn htgtIn htgtCat htgtCat
    let st27_next : KMPSState :=
      { st25 with
        head := { st25.head with mode := 27, inPos := st.head.tgtIn, catPos := tc1, tgtCat := tc1 },
        rip := { st25.rip with pos := pos1 } }
    obtain ⟨cat', tc', rp', hlen', htc', hout2, hmat2, hreach2, hB2⟩ :=
      ih st27_next cat1 hlen1 hp rfl hdst hu hv hB1 htgtIn htgtIn htc1 htc1 rfl
    refine ⟨cat', tc', rp', hlen', htc', hout2.trans hout1, fun r u' v' => ?_,
      ((hal.trans (KMPSReaches.kmpsSingle hstep27 hB.with_head_align htgtCat htgtCat)).trans
        hreach25).trans hreach2, hB2⟩
    rw [hmat2 r u' v', hmat1 r u' v']
    dsimp only [st27_next, st25, stA, p]
    by_cases hEq : r.val = st.pow.dst ∧ u'.val = st.pow.u ∧ v'.val = st.pow.v
    · simp only [hEq, and_self, ↓reduceIte, pow_zero, mul_one, Nat.cast_add, Nat.cast_one]
      ring
    · simp only [hEq, ↓reduceIte, add_zero]

private theorem reaches_matAdd_row {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot : ℕ}
    (hcTot : kmpsCNeed k (Fintype.card State) dM pM w.length ≤ cTot)
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : st.params = kmpsParams M eS dM pM w) (hmode : st.head.mode = 28)
    (hdst : st.pow.dst < 2 * (kmpsParams M eS dM pM w).dPow + 1)
    (hu : st.pow.u < (kmpsParams M eS dM pM w).kThr + 1)
    (hv : st.pow.v ≤ (kmpsParams M eS dM pM w).kThr + 1)
    (hoff : st.comp.actOff + (kmpsParams M eS dM pM w).c ≤ (kmpsParams M eS dM pM w).extraBase)
    (hsmall : ((ptmForest M eS w (kmpsParams M eS dM pM w).s (kmpsParams M eS dM pM w).c).treeFinset
      (catSlice cat st.comp.actOff (kmpsParams M eS dM pM w).c)).card <
      (kmpsParams M eS dM pM w).kThr)
    (hB : st.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length))
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let p := kmpsParams M eS dM pM w
    let cNeed := kmpsCNeed k (Fintype.card State) dM pM w.length
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    let σ := catSlice cat st.comp.actOff p.c
    let A : Matrix (Fin (p.kThr + 1)) (Fin (p.kThr + 1)) (ZMod (2 ^ p.bitW)) :=
      (ptmTreeMatrix M eS w p.s p.c σ p.kThr).map Nat.cast
    ∃ (cat' : List Bool) (inP' catP' : ℕ) (q' : KMPSQuery) (tr' : KMPSTour) (rp' : KMPSRip)
      (hin' : inP' < w.length + 2),
      cat'.length = cTot ∧ catP' ≤ cTot ∧
      SameOutsideRegionC p.extraBase cNeed cTot cat' cat ∧
      (∀ (r : Fin (2 * p.dPow + 1)) (u' v' : Fin (p.kThr + 1)),
        matRegFile p.extraBase p.kThr p.dPow p.bitW cat' r u' v' =
          matRegFile p.extraBase p.kThr p.dPow p.bitW cat r u' v' +
            if r.val = st.pow.dst ∧ u'.val = st.pow.u ∧ st.pow.v ≤ v'.val then
              signedOne st.pow.sign * A u' v'
            else 0) ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := 28, inPos := inP', tgtIn := inP', catPos := catP', tgtCat := catP' },
          tour := tr', query := q',
          pow := { st.pow with u := st.pow.u + 1, v := 0 }, rip := rp' }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' hin' cat') ∧
        st'.Bounded B := by
  intro p cNeed B σ A
  obtain ⟨_, _, _, _, _, _, _, _, h64, _, _, _, _, _, _, _⟩ := kmpsParams_props M eS dM pM w
  obtain ⟨_, hk1B, _, _, _, _, _, _, hex_le, _⟩ := kmpsParams_mat_bounds M eS dM pM w
  generalize hrem : (kmpsParams M eS dM pM w).kThr + 1 - st.pow.v = rem
  induction rem generalizing st cat hin htgtIn hcat htgtCat with
  | zero =>
    have hge : ¬ st.pow.v < p.kThr + 1 := by dsimp only [p]; omega
    have hal := reaches_align M eS dM pM st cat (by omega) hB hin htgtIn hcat htgtCat
    let stA : KMPSState :=
      { st with head := { st.head with inPos := st.head.tgtIn, catPos := st.head.tgtCat } }
    let stOut : KMPSState := { stA with pow := { st.pow with u := st.pow.u + 1, v := 0 } }
    have hstep28 : (kmpsStepMachine M eS dM pM).macroStep w (kmpsCfg w stA htgtIn cat) =
        kmpsCfg w stOut htgtIn cat := by
      rw [macroStep_aligned_mat M eS dM pM htgtIn (by dsimp only [stA]; omega)
        (by dsimp only [stA]; omega) rfl rfl, kmpsStepMat_mode28 _ hmode]
      simp only [stA, stOut, hp, p, hu, hge, ↓reduceIte, Bool.false_eq_true, kmpsCfg,
        moveInputPos_stay, StepDir.toInt, add_zero]
    obtain ⟨h1, h2, h3, h4, h5, _, _, h8, h9, h10⟩ := hB.pow_le
    have hBOut : stOut.Bounded B :=
      hB.with_head_align.with_pow h1 h2 h3 h4 h5 (by omega) (Nat.zero_le _) h8 h9 h10
    have hstEq : stOut = { st with
        head := { st.head with
          mode := 28, inPos := st.head.tgtIn, tgtIn := st.head.tgtIn,
          catPos := st.head.tgtCat, tgtCat := st.head.tgtCat },
        tour := st.tour, query := st.query,
        pow := { st.pow with u := st.pow.u + 1, v := 0 }, rip := st.rip } := by
      rcases st with ⟨⟨m, ip, ti, cp, tc⟩, pr, co, tr, bs, q, sr, pw, rp⟩
      dsimp only at hmode; subst hmode; rfl
    refine ⟨cat, st.head.tgtIn, st.head.tgtCat, st.query, st.tour, st.rip, htgtIn, hlenCat,
      htgtCat, SameOutsideRegionC.refl cat, fun r u' v' => ?_,
      by simpa only [← hstEq] using
        hal.trans (KMPSReaches.kmpsSingle hstep28 hB.with_head_align htgtCat htgtCat),
      hstEq ▸ hBOut⟩
    have hvnot : ¬ st.pow.v ≤ v'.val := by have := v'.isLt; omega
    simp [hvnot]
  | succ rem' ih =>
    have hvLt : st.pow.v < (kmpsParams M eS dM pM w).kThr + 1 := by omega
    have hal := reaches_align M eS dM pM st cat (by omega) hB hin htgtIn hcat htgtCat
    let stA : KMPSState :=
      { st with head := { st.head with inPos := st.head.tgtIn, catPos := st.head.tgtCat } }
    let st18 : KMPSState :=
      { stA with
        head := { stA.head with mode := 18 },
        query := { st.query with u := st.pow.u, v := st.pow.v } }
    have hstep28 : (kmpsStepMachine M eS dM pM).macroStep w (kmpsCfg w stA htgtIn cat) =
        kmpsCfg w st18 htgtIn cat := by
      rw [macroStep_aligned_mat M eS dM pM htgtIn (by dsimp only [stA]; omega)
        (by dsimp only [stA]; omega) rfl rfl, kmpsStepMat_mode28 _ hmode]
      simp only [stA, st18, hp, hu, hvLt, ↓reduceIte, Bool.false_eq_true, kmpsCfg,
        moveInputPos_stay, StepDir.toInt, add_zero]
    obtain ⟨_, _, hqva, hsn, hss, hsc⟩ := hB.query_le
    have hB18 : st18.Bounded B :=
      (hB.with_head_align.with_head_mode ((by decide : 18 ≤ 64).trans h64)).with_query
        (by omega) (by omega) hqva hsn hss hsc
    obtain ⟨in1, cat1Pos, q1, tr1, hin1, hcat1, hq1, hreach18, hB1⟩ :=
      reaches_queryEntry M eS dM pM hcTot st18 cat hlenCat hp rfl
        (by rw [hp]; exact Nat.lt_succ_iff.mp hu) (by rw [hp]; exact Nat.lt_succ_iff.mp hvLt)
        (by rw [hp]; exact hsmall) (by rw [hp]; exact hoff.trans hex_le)
        hB18 htgtIn htgtIn htgtCat htgtCat
    let st27 : KMPSState :=
      { st18 with
        head := { st18.head with
          mode := 27, inPos := in1, tgtIn := in1, catPos := cat1Pos, tgtCat := cat1Pos },
        query := q1, tour := tr1 }
    obtain ⟨cat1, tc1, rp1, hlen1, htc1, hout1, hmat1, hreach27, hB2⟩ :=
      reaches_matAdd_cell M eS dM pM hcTot st27 cat hlenCat hp rfl hdst hu hvLt hB1
        hin1 hin1 hcat1 hcat1
    let st28_next : KMPSState :=
      { st27 with
        head := { st27.head with mode := 28, inPos := in1, catPos := tc1, tgtCat := tc1 },
        query := { q1 with val := 0 }, pow := { st.pow with v := st.pow.v + 1 }, rip := rp1 }
    have hslice1 : catSlice cat1 st.comp.actOff p.c = σ :=
      hout1.catSlice_eq hoff (hex_le.trans hcTot)
    obtain ⟨cat', inP', catP', q', tr', rp', hin', hlen', hcatP', hout2, hmat2, hreach_rest, hB3⟩ :=
      ih st28_next cat1 hlen1 hp rfl hdst hu (by dsimp only [st28_next]; omega) hoff
        (by dsimp only [st28_next, st27, st18, stA]; rw [hslice1]; exact hsmall) hB2
        hin1 hin1 htc1 htc1 (by dsimp only [st28_next]; omega)
    refine ⟨cat', inP', catP', q', tr', rp', hin', hlen', hcatP', hout2.trans hout1,
      fun r u' v' => ?_,
      (((hal.trans (KMPSReaches.kmpsSingle hstep28 hB.with_head_align htgtCat htgtCat)).trans
        hreach18).trans hreach27).trans hreach_rest, hB3⟩
    rw [hmat2 r u' v', hmat1 r u' v']
    dsimp only [st28_next, st27, st18, stA, p, σ, A] at hq1 hslice1 ⊢
    rw [hslice1, hq1]
    by_cases hEq : r.val = st.pow.dst ∧ u'.val = st.pow.u
    · rcases hEq with ⟨hr, hu'⟩
      by_cases hv_eq : v'.val = st.pow.v
      · have huFin : (⟨st.pow.u, hu⟩ : Fin (p.kThr + 1)) = u' := Fin.ext hu'.symm
        have hvFin : (⟨st.pow.v, hvLt⟩ : Fin (p.kThr + 1)) = v' := Fin.ext hv_eq.symm
        simp only [hr, hu', hv_eq, Nat.not_succ_le_self, le_rfl, and_self, and_false,
          ↓reduceIte, add_zero, Matrix.map_apply, huFin, hvFin]
      · by_cases hle : st.pow.v ≤ v'.val
        · simp only [hr, hu', hv_eq, hle, show st.pow.v + 1 ≤ v'.val by omega, and_self,
            and_false, ↓reduceIte, add_zero]
        · simp only [hr, hu', hv_eq, hle, show ¬ st.pow.v + 1 ≤ v'.val by omega, and_false,
            ↓reduceIte, add_zero]
    · have h1 : ¬ (r.val = st.pow.dst ∧ u'.val = st.pow.u ∧ st.pow.v + 1 ≤ v'.val) :=
        fun h => hEq ⟨h.1, h.2.1⟩
      have h2 : ¬ (r.val = st.pow.dst ∧ u'.val = st.pow.u ∧ v'.val = st.pow.v) :=
        fun h => hEq ⟨h.1, h.2.1⟩
      have h3 : ¬ (r.val = st.pow.dst ∧ u'.val = st.pow.u ∧ st.pow.v ≤ v'.val) :=
        fun h => hEq ⟨h.1, h.2.1⟩
      simp only [h1, h2, h3, ↓reduceIte, add_zero]

private theorem reaches_matAdd_rows {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot : ℕ}
    (hcTot : kmpsCNeed k (Fintype.card State) dM pM w.length ≤ cTot)
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : st.params = kmpsParams M eS dM pM w) (hmode : st.head.mode = 28)
    (hdst : st.pow.dst < 2 * (kmpsParams M eS dM pM w).dPow + 1)
    (hu : st.pow.u ≤ (kmpsParams M eS dM pM w).kThr + 1) (hv0 : st.pow.v = 0)
    (hoff : st.comp.actOff + (kmpsParams M eS dM pM w).c ≤ (kmpsParams M eS dM pM w).extraBase)
    (hsmall : ((ptmForest M eS w (kmpsParams M eS dM pM w).s (kmpsParams M eS dM pM w).c).treeFinset
      (catSlice cat st.comp.actOff (kmpsParams M eS dM pM w).c)).card <
      (kmpsParams M eS dM pM w).kThr)
    (hB : st.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length))
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let p := kmpsParams M eS dM pM w
    let cNeed := kmpsCNeed k (Fintype.card State) dM pM w.length
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    let σ := catSlice cat st.comp.actOff p.c
    let A : Matrix (Fin (p.kThr + 1)) (Fin (p.kThr + 1)) (ZMod (2 ^ p.bitW)) :=
      (ptmTreeMatrix M eS w p.s p.c σ p.kThr).map Nat.cast
    ∃ (cat' : List Bool) (inP' catP' : ℕ) (q' : KMPSQuery) (tr' : KMPSTour) (rp' : KMPSRip)
      (hin' : inP' < w.length + 2),
      cat'.length = cTot ∧ catP' ≤ cTot ∧
      SameOutsideRegionC p.extraBase cNeed cTot cat' cat ∧
      (∀ (r : Fin (2 * p.dPow + 1)) (u' v' : Fin (p.kThr + 1)),
        matRegFile p.extraBase p.kThr p.dPow p.bitW cat' r u' v' =
          matRegFile p.extraBase p.kThr p.dPow p.bitW cat r u' v' +
            if r.val = st.pow.dst ∧ st.pow.u ≤ u'.val then
              signedOne st.pow.sign * A u' v'
            else 0) ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := 32, inPos := inP', tgtIn := inP', catPos := catP', tgtCat := catP' },
          tour := tr', query := q',
          pow := { st.pow with u := p.kThr + 1, v := 0 }, rip := rp' }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' hin' cat') ∧
        st'.Bounded B := by
  intro p cNeed B σ A
  obtain ⟨_, _, _, _, _, _, _, _, h64, _, _, _, _, _, _, _⟩ := kmpsParams_props M eS dM pM w
  obtain ⟨_, _, _, _, _, _, _, _, hex_le, _⟩ := kmpsParams_mat_bounds M eS dM pM w
  generalize hrem : (kmpsParams M eS dM pM w).kThr + 1 - st.pow.u = rem
  induction rem generalizing st cat hin htgtIn hcat htgtCat with
  | zero =>
    have huEq : st.pow.u = p.kThr + 1 := by dsimp only [p]; omega
    have hal := reaches_align M eS dM pM st cat (by omega) hB hin htgtIn hcat htgtCat
    let stA : KMPSState :=
      { st with head := { st.head with inPos := st.head.tgtIn, catPos := st.head.tgtCat } }
    let stOut : KMPSState := { stA with head := { stA.head with mode := 32 } }
    have hstep28 : (kmpsStepMachine M eS dM pM).macroStep w (kmpsCfg w stA htgtIn cat) =
        kmpsCfg w stOut htgtIn cat := by
      rw [macroStep_aligned_mat M eS dM pM htgtIn (by dsimp only [stA]; omega)
        (by dsimp only [stA]; omega) rfl rfl, kmpsStepMat_mode28 _ hmode]
      simp only [stA, stOut, hp, p, huEq, lt_irrefl, ↓reduceIte, Bool.false_eq_true, kmpsCfg,
        moveInputPos_stay, StepDir.toInt, add_zero]
    have hstEq : stOut = { st with
        head := { st.head with
          mode := 32, inPos := st.head.tgtIn, tgtIn := st.head.tgtIn,
          catPos := st.head.tgtCat, tgtCat := st.head.tgtCat },
        tour := st.tour, query := st.query,
        pow := { st.pow with u := p.kThr + 1, v := 0 }, rip := st.rip } := by
      rcases st with ⟨hd, pr, co, tr, bs, q, sr, ⟨sk, sl, ds, rA, rB, sg, pu, pv, pw, bi, bj⟩, rp⟩
      dsimp only at huEq hv0; subst huEq; subst hv0; rfl
    refine ⟨cat, st.head.tgtIn, st.head.tgtCat, st.query, st.tour, st.rip, htgtIn, hlenCat,
      htgtCat, SameOutsideRegionC.refl cat, fun r u' v' => by
        have := u'.isLt; simp [show ¬ st.pow.u ≤ u'.val by omega],
      by simpa only [← hstEq] using
        hal.trans (KMPSReaches.kmpsSingle hstep28 hB.with_head_align htgtCat htgtCat),
      hstEq ▸ hB.with_head_align.with_head_mode ((by decide : 32 ≤ 64).trans h64)⟩
  | succ rem' ih =>
    have huLt : st.pow.u < (kmpsParams M eS dM pM w).kThr + 1 := by omega
    obtain ⟨cat1, in1, cat1Pos, q1, tr1, rp1, hin1, hlen1, hcat1, hout1, hmat1, hreach1, hB1⟩ :=
      reaches_matAdd_row M eS dM pM hcTot st cat hlenCat hp hmode hdst huLt (by omega) hoff hsmall
        hB hin htgtIn hcat htgtCat
    let stNext : KMPSState :=
      { st with
        head := { st.head with
          mode := 28, inPos := in1, tgtIn := in1, catPos := cat1Pos, tgtCat := cat1Pos },
        tour := tr1, query := q1, pow := { st.pow with u := st.pow.u + 1, v := 0 }, rip := rp1 }
    have hslice1 : catSlice cat1 st.comp.actOff p.c = σ :=
      hout1.catSlice_eq hoff (hex_le.trans hcTot)
    obtain ⟨cat', inP', catP', q', tr', rp', hin', hlen', hcatP', hout2, hmat2, hreach2, hB2⟩ :=
      ih stNext cat1 hlen1 hp rfl hdst (by dsimp only [stNext]; omega) rfl hoff
        (by dsimp only [stNext]; rw [hslice1]; exact hsmall) hB1 hin1 hin1 hcat1 hcat1
        (by dsimp only [stNext]; omega)
    refine ⟨cat', inP', catP', q', tr', rp', hin', hlen', hcatP', hout2.trans hout1,
      fun r u' v' => ?_, hreach1.trans hreach2, hB2⟩
    rw [hmat2 r u' v', hmat1 r u' v']
    dsimp only [stNext, p, σ, A] at hslice1 ⊢
    rw [hslice1, hv0]
    by_cases hr : r.val = st.pow.dst
    · by_cases hueq : u'.val = st.pow.u
      · simp only [hr, hueq, Nat.zero_le, Nat.not_succ_le_self, le_rfl, and_self, and_false,
          ↓reduceIte, add_zero]
      · by_cases hle : st.pow.u ≤ u'.val
        · simp only [hr, hueq, hle, show st.pow.u + 1 ≤ u'.val by omega, and_self, and_false,
            false_and, ↓reduceIte, add_zero]
        · simp only [hr, hueq, hle, show ¬ st.pow.u + 1 ≤ u'.val by omega, and_false, false_and,
            ↓reduceIte, add_zero]
    · simp only [hr, false_and, ↓reduceIte, add_zero]

private theorem signedOne_matrix_mul_apply {n : ℕ} {R : Type*} [Ring R] (sign : Bool)
    (A : Matrix (Fin n) (Fin n) R) (u v : Fin n) :
    ((signedOne sign : Matrix (Fin n) (Fin n) R) * A) u v = signedOne sign * A u v := by
  cases sign <;> simp [signedOne]

private theorem fin_sum_ge_succ {n : ℕ} {α : Type*} [AddCommMonoid α]
    (k : ℕ) (hk : k < n) (f : Fin n → α) :
    f ⟨k, hk⟩ + (∑ j : Fin n, if k + 1 ≤ j.val then f j else 0) =
      ∑ j : Fin n, if k ≤ j.val then f j else 0 := by
  rw [← Finset.add_sum_erase _ (fun j : Fin n => if k ≤ j.val then f j else 0)
      (Finset.mem_univ (⟨k, hk⟩ : Fin n)),
    ← Finset.add_sum_erase _ (fun j : Fin n => if k + 1 ≤ j.val then f j else 0)
      (Finset.mem_univ (⟨k, hk⟩ : Fin n))]
  simp only [Nat.not_succ_le_self, le_rfl, ↓reduceIte, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hne : j.val ≠ k := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
  by_cases hle : k ≤ j.val
  · simp [hle, show k + 1 ≤ j.val by omega]
  · simp [hle, show ¬ k + 1 ≤ j.val by omega]

private theorem reaches_matAdd {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot : ℕ}
    (hcTot : kmpsCNeed k (Fintype.card State) dM pM w.length ≤ cTot)
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : st.params = kmpsParams M eS dM pM w) (hmode : st.head.mode = 28)
    (hdst : st.pow.dst < 2 * (kmpsParams M eS dM pM w).dPow + 1)
    (hu0 : st.pow.u = 0) (hv0 : st.pow.v = 0)
    (hoff : st.comp.actOff + (kmpsParams M eS dM pM w).c ≤ (kmpsParams M eS dM pM w).extraBase)
    (hsmall : ((ptmForest M eS w (kmpsParams M eS dM pM w).s (kmpsParams M eS dM pM w).c).treeFinset
      (catSlice cat st.comp.actOff (kmpsParams M eS dM pM w).c)).card <
      (kmpsParams M eS dM pM w).kThr)
    (hB : st.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length))
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let p := kmpsParams M eS dM pM w
    let cNeed := kmpsCNeed k (Fintype.card State) dM pM w.length
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    let σ := catSlice cat st.comp.actOff p.c
    let A : Matrix (Fin (p.kThr + 1)) (Fin (p.kThr + 1)) (ZMod (2 ^ p.bitW)) :=
      (ptmTreeMatrix M eS w p.s p.c σ p.kThr).map Nat.cast
    let S := matRegFile p.extraBase p.kThr p.dPow p.bitW cat
    ∃ (cat' : List Bool) (inP' catP' : ℕ) (q' : KMPSQuery) (tr' : KMPSTour) (rp' : KMPSRip)
      (hin' : inP' < w.length + 2),
      cat'.length = cTot ∧ catP' ≤ cTot ∧
      SameOutsideRegionC p.extraBase cNeed cTot cat' cat ∧
      matRegFile p.extraBase p.kThr p.dPow p.bitW cat' =
        Function.update S ⟨st.pow.dst, hdst⟩
          (S ⟨st.pow.dst, hdst⟩ + signedOne st.pow.sign * A) ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := 32, inPos := inP', tgtIn := inP', catPos := catP', tgtCat := catP' },
          tour := tr', query := q',
          pow := { st.pow with u := p.kThr + 1, v := 0 }, rip := rp' }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' hin' cat') ∧
        st'.Bounded B := by
  intro p cNeed B σ A S
  obtain ⟨cat', inP', catP', q', tr', rp', hin', hlen', hcatP', hout', hmat', hreach', hB'⟩ :=
    reaches_matAdd_rows M eS dM pM hcTot st cat hlenCat hp hmode hdst (by omega) hv0 hoff hsmall
      hB hin htgtIn hcat htgtCat
  refine ⟨cat', inP', catP', q', tr', rp', hin', hlen', hcatP', hout', ?_, hreach', hB'⟩
  funext r
  by_cases hr : r = ⟨st.pow.dst, hdst⟩
  · subst hr; ext u' v'
    have h := hmat' ⟨st.pow.dst, hdst⟩ u' v'
    simp only [hu0, Nat.zero_le, and_self, ↓reduceIte, Function.update_self, Matrix.add_apply,
      signedOne_matrix_mul_apply] at h ⊢
    exact h
  · have hr' : r.val ≠ st.pow.dst := fun h => hr (Fin.ext h)
    ext u' v'; have h := hmat' r u' v'
    simp only [hr', false_and, ↓reduceIte, add_zero, Function.update_of_ne hr] at h ⊢
    exact h

/-! ### Schoolbook matrix multiply-accumulate (`modes 29..31`) -/

private theorem ofBits_mul_sum {m : ℕ} (a b : Fin m → Bool) :
    Catalytic.ofBits a * Catalytic.ofBits b =
      ∑ i : Fin m, if a i then ∑ j : Fin m, if b j then (2 ^ (i.val + j.val) : ZMod (2 ^ m))
        else 0 else 0 := by
  rw [Catalytic.ofBits, Catalytic.ofBits, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases a i
  · simp
  · simp only [↓reduceIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    cases b j <;> simp [pow_add]

private theorem reaches_matMul_bj_step {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot : ℕ}
    (hcTot : kmpsCNeed k (Fintype.card State) dM pM w.length ≤ cTot)
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : st.params = kmpsParams M eS dM pM w) (hmode : st.head.mode = 29)
    (hdst : st.pow.dst < 2 * (kmpsParams M eS dM pM w).dPow + 1)
    (hrA : st.pow.regA < 2 * (kmpsParams M eS dM pM w).dPow + 1)
    (hrB : st.pow.regB < 2 * (kmpsParams M eS dM pM w).dPow + 1)
    (hu : st.pow.u < (kmpsParams M eS dM pM w).kThr + 1)
    (hv : st.pow.v < (kmpsParams M eS dM pM w).kThr + 1)
    (hw : st.pow.w < (kmpsParams M eS dM pM w).kThr + 1)
    (hbi : st.pow.bi < (kmpsParams M eS dM pM w).bitW)
    (hbj : st.pow.bj < (kmpsParams M eS dM pM w).bitW)
    (haBit : matEntryBits (kmpsParams M eS dM pM w).extraBase (kmpsParams M eS dM pM w).kThr
      (kmpsParams M eS dM pM w).bitW cat st.pow.regA st.pow.u st.pow.w ⟨st.pow.bi, hbi⟩ = true)
    (hB : st.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length))
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let p := kmpsParams M eS dM pM w
    let cNeed := kmpsCNeed k (Fintype.card State) dM pM w.length
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    let bBit := matEntryBits p.extraBase p.kThr p.bitW cat st.pow.regB st.pow.w st.pow.v
      ⟨st.pow.bj, hbj⟩
    ∃ (cat1 : List Bool) (tc1 : ℕ) (rp1 : KMPSRip),
      cat1.length = cTot ∧ tc1 ≤ cTot ∧
      SameOutsideRegionC p.extraBase cNeed cTot cat1 cat ∧
      (∀ (r : Fin (2 * p.dPow + 1)) (u' v' : Fin (p.kThr + 1)),
        matRegFile p.extraBase p.kThr p.dPow p.bitW cat1 r u' v' =
          matRegFile p.extraBase p.kThr p.dPow p.bitW cat r u' v' +
            if r.val = st.pow.dst ∧ u'.val = st.pow.u ∧ v'.val = st.pow.v then
              if bBit then signedOne st.pow.sign * (2 ^ (st.pow.bi + st.pow.bj) : ZMod (2 ^ p.bitW))
              else 0
            else 0) ∧
      let st1 : KMPSState :=
        { st with
          head := { st.head with
            mode := 29, inPos := st.head.tgtIn, catPos := tc1, tgtCat := tc1 },
          pow := { st.pow with bj := st.pow.bj + 1 }, rip := rp1 }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st1 htgtIn cat1) ∧
        st1.Bounded B := by
  intro p cNeed B bBit
  obtain ⟨_, _, _, _, _, _, hcNeed_eq, hcNeed_B, h64, _, _, _, _, _, _, _⟩ :=
    kmpsParams_props M eS dM pM w
  obtain ⟨_, _, hbwB, h2bwB, _, _, _, _, _, _⟩ := kmpsParams_mat_bounds M eS dM pM w
  obtain ⟨_, _, htiB, _, htcB⟩ := hB.head_le
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, _⟩ := hB.pow_le
  let addrA := matBitAddr p.extraBase p.kThr p.bitW st.pow.regA st.pow.u st.pow.w st.pow.bi
  let addrB := matBitAddr p.extraBase p.kThr p.bitW st.pow.regB st.pow.w st.pow.v st.pow.bj
  have haddrA_lt : addrA < cNeed := by
    dsimp only [addrA, p, cNeed]; rw [← hcNeed_eq]; exact matBitAddr_lt hrA hu hw hbi
  have haddrB_lt : addrB < cNeed := by
    dsimp only [addrB, p, cNeed]; rw [← hcNeed_eq]; exact matBitAddr_lt hrB hw hv hbj
  have hal29 := reaches_align M eS dM pM st cat (by omega) hB hin htgtIn hcat htgtCat
  let stA : KMPSState :=
    { st with head := { st.head with inPos := st.head.tgtIn, catPos := st.head.tgtCat } }
  let st30a : KMPSState := { stA with head := { stA.head with mode := 30, tgtCat := addrA } }
  have hstep29 : (kmpsStepMachine M eS dM pM).macroStep w (kmpsCfg w stA htgtIn cat) =
      kmpsCfg w st30a htgtIn cat := by
    rw [macroStep_aligned_mat M eS dM pM htgtIn (by dsimp only [stA]; omega)
      (by dsimp only [stA]; omega) rfl rfl, kmpsStepMat_mode29 _ hmode]
    simp only [stA, st30a, hp, p, Nat.ne_of_lt hu, Nat.ne_of_lt hv, Nat.ne_of_lt hw,
      Nat.ne_of_lt hbi, Nat.ne_of_lt hbj, ↓reduceIte, Bool.false_eq_true, addrA, kmpsCfg,
      moveInputPos_stay, StepDir.toInt, add_zero]
  have hB30a : st30a.Bounded B :=
    hB.with_head_align.with_head ((by decide : 30 ≤ 64).trans h64) htiB htiB htcB
      (haddrA_lt.le.trans hcNeed_B)
  have hal30 := reaches_align M eS dM pM st30a cat (by dsimp only [st30a]; decide) hB30a
    htgtIn htgtIn htgtCat (haddrA_lt.le.trans hcTot)
  let st30b : KMPSState := { st30a with head := { st30a.head with catPos := addrA } }
  have hB30b : st30b.Bounded B := hB30a.with_head_align
  let st31a : KMPSState := { st30b with head := { st30b.head with mode := 31, tgtCat := addrB } }
  have hstep30 : (kmpsStepMachine M eS dM pM).macroStep w (kmpsCfg w st30b htgtIn cat) =
      kmpsCfg w st31a htgtIn cat := by
    rw [macroStep_aligned_mat M eS dM pM htgtIn (by dsimp only [st30b, st30a]; decide)
      (by dsimp only [st30b, st30a]; decide) rfl rfl, kmpsStepMat_mode30 _ rfl]
    have ha' : cat.getD addrA false = true := haBit
    simp only [st30b, st30a, stA, st31a,
      catalyticTape_at_nat (hlenCat.symm ▸ (haddrA_lt.trans_le hcTot)),
      Option.getD_some, ha', ↓reduceIte, Bool.false_eq_true, hp, p, addrB, kmpsCfg,
      moveInputPos_stay, StepDir.toInt, add_zero]
  have hB31a : st31a.Bounded B :=
    hB30b.with_head ((by decide : 31 ≤ 64).trans h64) htiB htiB
      (haddrA_lt.le.trans hcNeed_B) (haddrB_lt.le.trans hcNeed_B)
  have hal31 := reaches_align M eS dM pM st31a cat (by dsimp only [st31a]; decide) hB31a
    htgtIn htgtIn (haddrA_lt.le.trans hcTot) (haddrB_lt.le.trans hcTot)
  let st31b : KMPSState := { st31a with head := { st31a.head with catPos := addrB } }
  have hB31b : st31b.Bounded B := hB31a.with_head_align
  have hr_to_31b :=
    (((hal29.trans (KMPSReaches.kmpsSingle hstep29 hB.with_head_align htgtCat htgtCat)).trans
      (by simpa only [st30b] using hal30)).trans
      (KMPSReaches.kmpsSingle hstep30 hB30b (haddrA_lt.le.trans hcTot)
        (haddrA_lt.le.trans hcTot))).trans (by simpa only [st31b] using hal31)
  cases hb : bBit
  · let st1 : KMPSState :=
      { st31b with
        head := { st31b.head with mode := 29 },
        pow := { st.pow with bj := st.pow.bj + 1 } }
    have hstep31 : (kmpsStepMachine M eS dM pM).macroStep w (kmpsCfg w st31b htgtIn cat) =
        kmpsCfg w st1 htgtIn cat := by
      rw [macroStep_aligned_mat M eS dM pM htgtIn (by dsimp only [st31b, st31a]; decide)
        (by dsimp only [st31b, st31a]; decide) rfl rfl, kmpsStepMat_mode31 _ rfl]
      have hb' : cat.getD addrB false = false := hb
      simp only [st31b, st31a, st30b, st30a, stA, st1,
        catalyticTape_at_nat (hlenCat.symm ▸ (haddrB_lt.trans_le hcTot)),
        Option.getD_some, hb', Bool.false_eq_true, ↓reduceIte, kmpsCfg,
        moveInputPos_stay, StepDir.toInt, add_zero]
    refine ⟨cat, addrB, st.rip, hlenCat, haddrB_lt.le.trans hcTot, SameOutsideRegionC.refl cat,
      fun r u' v' => by simp,
      hr_to_31b.trans (KMPSReaches.kmpsSingle hstep31 hB31b (haddrB_lt.le.trans hcTot)
        (haddrB_lt.le.trans hcTot)),
      (hB31b.with_head_mode ((by decide : 29 ≤ 64).trans h64)).with_pow h1 h2 h3 h4 h5
        h6 h7 h8 h9 (by omega)⟩
  · let base := matBitAddr p.extraBase p.kThr p.bitW st.pow.dst st.pow.u st.pow.v 0
    let st25 : KMPSState :=
      { st31b with
        head := { st31b.head with mode := 25 }, pow := { st.pow with bj := st.pow.bj + 1 },
        rip := { base := base, pos := st.pow.bi + st.pow.bj, sign := st.pow.sign, ret := 29 } }
    have hstep31 : (kmpsStepMachine M eS dM pM).macroStep w (kmpsCfg w st31b htgtIn cat) =
        kmpsCfg w st25 htgtIn cat := by
      rw [macroStep_aligned_mat M eS dM pM htgtIn (by dsimp only [st31b, st31a]; decide)
        (by dsimp only [st31b, st31a]; decide) rfl rfl, kmpsStepMat_mode31 _ rfl]
      have hb' : cat.getD addrB false = true := hb
      simp only [st31b, st31a, st30b, st30a, stA, st25,
        catalyticTape_at_nat (hlenCat.symm ▸ (haddrB_lt.trans_le hcTot)),
        Option.getD_some, hb', ↓reduceIte, Bool.false_eq_true, hp, p, base, kmpsCfg,
        moveInputPos_stay, StepDir.toInt, add_zero]
    have hbaseB : base ≤ B := by
      have hle := matBitAddr_le_end (extraBase := p.extraBase) (dPow := p.dPow) (bitW := p.bitW)
        hdst hu hv
      dsimp only [base, p, B] at hle ⊢; omega
    have hB25 : st25.Bounded B :=
      ((hB31b.with_head_mode ((by decide : 25 ≤ 64).trans h64)).with_pow h1 h2 h3 h4 h5
        h6 h7 h8 h9 (by omega)).with_rip hbaseB (by omega) ((by decide : 29 ≤ 64).trans h64)
    obtain ⟨cat1, pos1, tc1, hlen1, htc1, hout1, hmat1, hreach25, hB1⟩ :=
      reaches_ripple_matEntry M eS dM pM hcTot st25 cat hlenCat hp rfl hdst hu hv rfl hB25
        htgtIn htgtIn (haddrB_lt.le.trans hcTot) (haddrB_lt.le.trans hcTot)
    exact ⟨cat1, tc1, { st25.rip with pos := pos1 }, hlen1, htc1, hout1,
      fun r u' v' => by
        dsimp only [p]
        have hm := hmat1 r u' v'
        dsimp only [st25] at hm
        simpa only [↓reduceIte] using hm,
      (hr_to_31b.trans (KMPSReaches.kmpsSingle hstep31 hB31b (haddrB_lt.le.trans hcTot)
        (haddrB_lt.le.trans hcTot))).trans hreach25, hB1⟩

private theorem reaches_matMul_bj {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot : ℕ}
    (hcTot : kmpsCNeed k (Fintype.card State) dM pM w.length ≤ cTot)
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : st.params = kmpsParams M eS dM pM w) (hmode : st.head.mode = 29)
    (hdst : st.pow.dst < 2 * (kmpsParams M eS dM pM w).dPow + 1)
    (hrA : st.pow.regA < 2 * (kmpsParams M eS dM pM w).dPow + 1)
    (hrB : st.pow.regB < 2 * (kmpsParams M eS dM pM w).dPow + 1)
    (hneA : st.pow.dst ≠ st.pow.regA) (hneB : st.pow.dst ≠ st.pow.regB)
    (hu : st.pow.u < (kmpsParams M eS dM pM w).kThr + 1)
    (hv : st.pow.v < (kmpsParams M eS dM pM w).kThr + 1)
    (hw : st.pow.w < (kmpsParams M eS dM pM w).kThr + 1)
    (hbi : st.pow.bi < (kmpsParams M eS dM pM w).bitW)
    (hbj : st.pow.bj ≤ (kmpsParams M eS dM pM w).bitW)
    (haBit : matEntryBits (kmpsParams M eS dM pM w).extraBase (kmpsParams M eS dM pM w).kThr
      (kmpsParams M eS dM pM w).bitW cat st.pow.regA st.pow.u st.pow.w ⟨st.pow.bi, hbi⟩ = true)
    (hB : st.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length))
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let p := kmpsParams M eS dM pM w
    let cNeed := kmpsCNeed k (Fintype.card State) dM pM w.length
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    let bBits := matEntryBits p.extraBase p.kThr p.bitW cat st.pow.regB st.pow.w st.pow.v
    ∃ (cat' : List Bool) (tc' : ℕ) (rp' : KMPSRip),
      cat'.length = cTot ∧ tc' ≤ cTot ∧
      SameOutsideRegionC p.extraBase cNeed cTot cat' cat ∧
      (∀ (r : Fin (2 * p.dPow + 1)) (u' v' : Fin (p.kThr + 1)),
        matRegFile p.extraBase p.kThr p.dPow p.bitW cat' r u' v' =
          matRegFile p.extraBase p.kThr p.dPow p.bitW cat r u' v' +
            if r.val = st.pow.dst ∧ u'.val = st.pow.u ∧ v'.val = st.pow.v then
              ∑ j : Fin p.bitW, if st.pow.bj ≤ j.val ∧ bBits j then
                signedOne st.pow.sign * (2 ^ (st.pow.bi + j.val) : ZMod (2 ^ p.bitW))
              else 0
            else 0) ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := 29, inPos := st.head.tgtIn, catPos := tc', tgtCat := tc' },
          pow := { st.pow with bi := st.pow.bi + 1, bj := 0 }, rip := rp' }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' htgtIn cat') ∧
        st'.Bounded B := by
  intro p cNeed B bBits
  obtain ⟨_, _, hbwB, _, _, _, _, _, _, _⟩ := kmpsParams_mat_bounds M eS dM pM w
  generalize hrem : (kmpsParams M eS dM pM w).bitW - st.pow.bj = rem
  induction rem generalizing st cat hin htgtIn hcat htgtCat with
  | zero =>
    have hbjEq : st.pow.bj = p.bitW := by dsimp only [p]; omega
    have hal := reaches_align M eS dM pM st cat (by omega) hB hin htgtIn hcat htgtCat
    let stA : KMPSState :=
      { st with head := { st.head with inPos := st.head.tgtIn, catPos := st.head.tgtCat } }
    let stOut : KMPSState := { stA with pow := { st.pow with bi := st.pow.bi + 1, bj := 0 } }
    have hstep29 : (kmpsStepMachine M eS dM pM).macroStep w (kmpsCfg w stA htgtIn cat) =
        kmpsCfg w stOut htgtIn cat := by
      rw [macroStep_aligned_mat M eS dM pM htgtIn (by dsimp only [stA]; omega)
        (by dsimp only [stA]; omega) rfl rfl, kmpsStepMat_mode29 _ hmode]
      simp only [stA, stOut, hp, p, Nat.ne_of_lt hu, Nat.ne_of_lt hv, Nat.ne_of_lt hw,
        Nat.ne_of_lt hbi, hbjEq, ↓reduceIte, Bool.false_eq_true, kmpsCfg, moveInputPos_stay,
        StepDir.toInt, add_zero]
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, _, _⟩ := hB.pow_le
    have hBOut : stOut.Bounded B :=
      hB.with_head_align.with_pow h1 h2 h3 h4 h5 h6 h7 h8 (by omega) (Nat.zero_le _)
    have hstEq : stOut = { st with
        head := { st.head with
          mode := 29, inPos := st.head.tgtIn, catPos := st.head.tgtCat, tgtCat := st.head.tgtCat },
        pow := { st.pow with bi := st.pow.bi + 1, bj := 0 }, rip := st.rip } := by
      rcases st with ⟨⟨m, ip, ti, cp, tc⟩, pr, co, tr, bs, q, sr, pw, rp⟩
      dsimp only at hmode; subst hmode; rfl
    refine ⟨cat, st.head.tgtCat, st.rip, hlenCat, htgtCat, SameOutsideRegionC.refl cat,
      fun r u' v' => ?_,
      by simpa only [← hstEq] using
        hal.trans (KMPSReaches.kmpsSingle hstep29 hB.with_head_align htgtCat htgtCat),
      hstEq ▸ hBOut⟩
    have hsum0 : (∑ j : Fin p.bitW, if st.pow.bj ≤ j.val ∧ bBits j then
        signedOne st.pow.sign * (2 ^ (st.pow.bi + j.val) : ZMod (2 ^ p.bitW)) else 0) = 0 :=
      Finset.sum_eq_zero fun j _ => by have := j.isLt; simp [show ¬ st.pow.bj ≤ j.val by omega]
    simp [hsum0]
  | succ rem' ih =>
    have hbjLt : st.pow.bj < (kmpsParams M eS dM pM w).bitW := by omega
    obtain ⟨cat1, tc1, rp1, hlen1, htc1, hout1, hmat1, hreach1, hB1⟩ :=
      reaches_matMul_bj_step M eS dM pM hcTot st cat hlenCat hp hmode hdst hrA hrB hu hv hw
        hbi hbjLt haBit hB hin htgtIn hcat htgtCat
    let stNext : KMPSState :=
      { st with
        head := { st.head with mode := 29, inPos := st.head.tgtIn, catPos := tc1, tgtCat := tc1 },
        pow := { st.pow with bj := st.pow.bj + 1 }, rip := rp1 }
    have hregA_eq : matEntryBits p.extraBase p.kThr p.bitW cat1 st.pow.regA st.pow.u st.pow.w =
        matEntryBits p.extraBase p.kThr p.bitW cat st.pow.regA st.pow.u st.pow.w := by
      have h := hmat1 ⟨st.pow.regA, hrA⟩ ⟨st.pow.u, hu⟩ ⟨st.pow.w, hw⟩
      simp only [hneA.symm, false_and, ↓reduceIte, add_zero, matRegFile, Matrix.of_apply] at h
      exact ofBits_injective h
    have hregB_eq : matEntryBits p.extraBase p.kThr p.bitW cat1 st.pow.regB st.pow.w st.pow.v =
        bBits := by
      have h := hmat1 ⟨st.pow.regB, hrB⟩ ⟨st.pow.w, hw⟩ ⟨st.pow.v, hv⟩
      simp only [hneB.symm, false_and, ↓reduceIte, add_zero, matRegFile, Matrix.of_apply] at h
      exact ofBits_injective h
    obtain ⟨cat', tc', rp', hlen', htc', hout2, hmat2, hreach2, hB2⟩ :=
      ih stNext cat1 hlen1 hp rfl hdst hrA hrB hneA hneB hu hv hw hbi
        (by dsimp only [stNext]; omega) (by dsimp only [stNext]; rw [hregA_eq]; exact haBit)
        hB1 htgtIn htgtIn htc1 htc1 (by dsimp only [stNext]; omega)
    refine ⟨cat', tc', rp', hlen', htc', hout2.trans hout1, fun r u' v' => ?_,
      hreach1.trans hreach2, hB2⟩
    rw [hmat2 r u' v', hmat1 r u' v']
    dsimp only [stNext, p, bBits] at hregB_eq ⊢
    rw [hregB_eq]
    by_cases hEq : r.val = st.pow.dst ∧ u'.val = st.pow.u ∧ v'.val = st.pow.v
    · simp only [hEq, and_self, ↓reduceIte, add_assoc]
      congr 1
      have hs := fin_sum_ge_succ st.pow.bj hbjLt
        (fun j : Fin (kmpsParams M eS dM pM w).bitW =>
          if matEntryBits (kmpsParams M eS dM pM w).extraBase (kmpsParams M eS dM pM w).kThr
            (kmpsParams M eS dM pM w).bitW cat st.pow.regB st.pow.w st.pow.v j then
            signedOne st.pow.sign *
              (2 ^ (st.pow.bi + j.val) : ZMod (2 ^ (kmpsParams M eS dM pM w).bitW))
          else 0)
      simpa only [ite_and] using hs
    · simp only [hEq, ↓reduceIte, add_zero]

private theorem reaches_matMul_bi {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot : ℕ}
    (hcTot : kmpsCNeed k (Fintype.card State) dM pM w.length ≤ cTot)
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : st.params = kmpsParams M eS dM pM w) (hmode : st.head.mode = 29)
    (hdst : st.pow.dst < 2 * (kmpsParams M eS dM pM w).dPow + 1)
    (hrA : st.pow.regA < 2 * (kmpsParams M eS dM pM w).dPow + 1)
    (hrB : st.pow.regB < 2 * (kmpsParams M eS dM pM w).dPow + 1)
    (hneA : st.pow.dst ≠ st.pow.regA) (hneB : st.pow.dst ≠ st.pow.regB)
    (hu : st.pow.u < (kmpsParams M eS dM pM w).kThr + 1)
    (hv : st.pow.v < (kmpsParams M eS dM pM w).kThr + 1)
    (hw : st.pow.w < (kmpsParams M eS dM pM w).kThr + 1)
    (hbi : st.pow.bi ≤ (kmpsParams M eS dM pM w).bitW) (hbj0 : st.pow.bj = 0)
    (hB : st.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length))
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let p := kmpsParams M eS dM pM w
    let cNeed := kmpsCNeed k (Fintype.card State) dM pM w.length
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    let aBits := matEntryBits p.extraBase p.kThr p.bitW cat st.pow.regA st.pow.u st.pow.w
    let bBits := matEntryBits p.extraBase p.kThr p.bitW cat st.pow.regB st.pow.w st.pow.v
    ∃ (cat' : List Bool) (tc' : ℕ) (rp' : KMPSRip),
      cat'.length = cTot ∧ tc' ≤ cTot ∧
      SameOutsideRegionC p.extraBase cNeed cTot cat' cat ∧
      (∀ (r : Fin (2 * p.dPow + 1)) (u' v' : Fin (p.kThr + 1)),
        matRegFile p.extraBase p.kThr p.dPow p.bitW cat' r u' v' =
          matRegFile p.extraBase p.kThr p.dPow p.bitW cat r u' v' +
            if r.val = st.pow.dst ∧ u'.val = st.pow.u ∧ v'.val = st.pow.v then
              ∑ i : Fin p.bitW, if st.pow.bi ≤ i.val ∧ aBits i then
                ∑ j : Fin p.bitW, if bBits j then
                  signedOne st.pow.sign * (2 ^ (i.val + j.val) : ZMod (2 ^ p.bitW))
                else 0
              else 0
            else 0) ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := 29, inPos := st.head.tgtIn, catPos := tc', tgtCat := tc' },
          pow := { st.pow with w := st.pow.w + 1, bi := 0, bj := 0 }, rip := rp' }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' htgtIn cat') ∧
        st'.Bounded B := by
  intro p cNeed B aBits bBits
  obtain ⟨_, _, _, _, _, _, hcNeed_eq, hcNeed_B, h64, _, _, _, _, _, _, _⟩ :=
    kmpsParams_props M eS dM pM w
  obtain ⟨hbwPos, hk1B, hbwB, _, _, _, _, _, _, _⟩ := kmpsParams_mat_bounds M eS dM pM w
  generalize hrem : (kmpsParams M eS dM pM w).bitW - st.pow.bi = rem
  induction rem generalizing st cat hin htgtIn hcat htgtCat with
  | zero =>
    have hbiEq : st.pow.bi = p.bitW := by dsimp only [p]; omega
    have hal := reaches_align M eS dM pM st cat (by omega) hB hin htgtIn hcat htgtCat
    let stA : KMPSState :=
      { st with head := { st.head with inPos := st.head.tgtIn, catPos := st.head.tgtCat } }
    let stOut : KMPSState := { stA with pow := { st.pow with w := st.pow.w + 1, bi := 0 } }
    have hstep29 : (kmpsStepMachine M eS dM pM).macroStep w (kmpsCfg w stA htgtIn cat) =
        kmpsCfg w stOut htgtIn cat := by
      rw [macroStep_aligned_mat M eS dM pM htgtIn (by dsimp only [stA]; omega)
        (by dsimp only [stA]; omega) rfl rfl, kmpsStepMat_mode29 _ hmode]
      simp only [stA, stOut, hp, p, Nat.ne_of_lt hu, Nat.ne_of_lt hv, Nat.ne_of_lt hw, hbiEq,
        ↓reduceIte, Bool.false_eq_true, kmpsCfg, moveInputPos_stay, StepDir.toInt, add_zero]
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, _, _, h10⟩ := hB.pow_le
    have hBOut : stOut.Bounded B :=
      hB.with_head_align.with_pow h1 h2 h3 h4 h5 h6 h7 (by omega) (Nat.zero_le _) h10
    have hstEq : stOut = { st with
        head := { st.head with
          mode := 29, inPos := st.head.tgtIn, catPos := st.head.tgtCat, tgtCat := st.head.tgtCat },
        pow := { st.pow with w := st.pow.w + 1, bi := 0, bj := 0 }, rip := st.rip } := by
      rcases st with ⟨⟨m, ip, ti, cp, tc⟩, pr, co, tr, bs, q, sr,
        ⟨sk, sl, ds, rA, rB, sg, pu, pv, pw, bi, bj⟩, rp⟩
      dsimp only at hmode hbj0; subst hmode; subst hbj0; rfl
    refine ⟨cat, st.head.tgtCat, st.rip, hlenCat, htgtCat, SameOutsideRegionC.refl cat,
      fun r u' v' => ?_,
      by simpa only [← hstEq] using
        hal.trans (KMPSReaches.kmpsSingle hstep29 hB.with_head_align htgtCat htgtCat),
      hstEq ▸ hBOut⟩
    have hsum0 : (∑ i : Fin p.bitW, if st.pow.bi ≤ i.val ∧ aBits i then
        ∑ j : Fin p.bitW, if bBits j then
          signedOne st.pow.sign * (2 ^ (i.val + j.val) : ZMod (2 ^ p.bitW)) else 0 else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => by have := i.isLt; simp [show ¬ st.pow.bi ≤ i.val by omega]
    simp [hsum0]
  | succ rem' ih =>
    have hbiLt : st.pow.bi < (kmpsParams M eS dM pM w).bitW := by omega
    have hstep_bi :
        ∃ (cat1 : List Bool) (tc1 : ℕ) (rp1 : KMPSRip),
          cat1.length = cTot ∧ tc1 ≤ cTot ∧
          SameOutsideRegionC p.extraBase cNeed cTot cat1 cat ∧
          (∀ (r : Fin (2 * p.dPow + 1)) (u' v' : Fin (p.kThr + 1)),
            matRegFile p.extraBase p.kThr p.dPow p.bitW cat1 r u' v' =
              matRegFile p.extraBase p.kThr p.dPow p.bitW cat r u' v' +
                if r.val = st.pow.dst ∧ u'.val = st.pow.u ∧ v'.val = st.pow.v then
                  if aBits ⟨st.pow.bi, hbiLt⟩ then
                    ∑ j : Fin p.bitW, if bBits j then
                      signedOne st.pow.sign * (2 ^ (st.pow.bi + j.val) : ZMod (2 ^ p.bitW))
                    else 0
                  else 0
                else 0) ∧
          let st1 : KMPSState :=
            { st with
              head := { st.head with
                mode := 29, inPos := st.head.tgtIn, catPos := tc1, tgtCat := tc1 },
              pow := { st.pow with bi := st.pow.bi + 1, bj := 0 }, rip := rp1 }
          KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st1 htgtIn cat1) ∧
            st1.Bounded B := by
      cases ha : aBits ⟨st.pow.bi, hbiLt⟩
      · obtain ⟨_, _, htiB, _, htcB⟩ := hB.head_le
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, _, _⟩ := hB.pow_le
        let addrA := matBitAddr p.extraBase p.kThr p.bitW st.pow.regA st.pow.u st.pow.w st.pow.bi
        have haddrA_lt : addrA < cNeed := by
          dsimp only [addrA, p, cNeed]; rw [← hcNeed_eq]; exact matBitAddr_lt hrA hu hw hbiLt
        have hal29 := reaches_align M eS dM pM st cat (by omega) hB hin htgtIn hcat htgtCat
        let stA : KMPSState :=
          { st with head := { st.head with inPos := st.head.tgtIn, catPos := st.head.tgtCat } }
        let st30a : KMPSState := { stA with head := { stA.head with mode := 30, tgtCat := addrA } }
        have hstep29 : (kmpsStepMachine M eS dM pM).macroStep w (kmpsCfg w stA htgtIn cat) =
            kmpsCfg w st30a htgtIn cat := by
          rw [macroStep_aligned_mat M eS dM pM htgtIn (by dsimp only [stA]; omega)
            (by dsimp only [stA]; omega) rfl rfl, kmpsStepMat_mode29 _ hmode]
          simp only [stA, st30a, hp, p, Nat.ne_of_lt hu, Nat.ne_of_lt hv, Nat.ne_of_lt hw,
            Nat.ne_of_lt hbiLt, hbj0, Nat.ne_of_lt hbwPos, ↓reduceIte, Bool.false_eq_true, addrA,
            kmpsCfg, moveInputPos_stay, StepDir.toInt, add_zero]
        have hB30a : st30a.Bounded B :=
          hB.with_head_align.with_head ((by decide : 30 ≤ 64).trans h64) htiB htiB htcB
            (haddrA_lt.le.trans hcNeed_B)
        have hal30 := reaches_align M eS dM pM st30a cat (by dsimp only [st30a]; decide) hB30a
          htgtIn htgtIn htgtCat (haddrA_lt.le.trans hcTot)
        let st30b : KMPSState := { st30a with head := { st30a.head with catPos := addrA } }
        have hB30b : st30b.Bounded B := hB30a.with_head_align
        let st1 : KMPSState :=
          { st30b with
            head := { st30b.head with mode := 29 },
            pow := { st.pow with bi := st.pow.bi + 1, bj := 0 } }
        have hstep30 : (kmpsStepMachine M eS dM pM).macroStep w (kmpsCfg w st30b htgtIn cat) =
            kmpsCfg w st1 htgtIn cat := by
          rw [macroStep_aligned_mat M eS dM pM htgtIn (by dsimp only [st30b, st30a]; decide)
            (by dsimp only [st30b, st30a]; decide) rfl rfl, kmpsStepMat_mode30 _ rfl]
          have ha' : cat.getD addrA false = false := ha
          simp only [st30b, st30a, stA, st1,
            catalyticTape_at_nat (hlenCat.symm ▸ (haddrA_lt.trans_le hcTot)),
            Option.getD_some, ha', Bool.false_eq_true, ↓reduceIte, kmpsCfg,
            moveInputPos_stay, StepDir.toInt, add_zero]
        refine ⟨cat, addrA, st.rip, hlenCat, haddrA_lt.le.trans hcTot, SameOutsideRegionC.refl cat,
          fun r u' v' => by simp,
          ((hal29.trans (KMPSReaches.kmpsSingle hstep29 hB.with_head_align htgtCat htgtCat)).trans
            (by simpa only [st30b] using hal30)).trans
            (KMPSReaches.kmpsSingle hstep30 hB30b (haddrA_lt.le.trans hcTot)
              (haddrA_lt.le.trans hcTot)),
          (hB30b.with_head_mode ((by decide : 29 ≤ 64).trans h64)).with_pow h1 h2 h3 h4 h5
            h6 h7 h8 (by omega) (Nat.zero_le _)⟩
      · obtain ⟨cat1, tc1, rp1, hlen1, htc1, hout1, hmat1, hreach1, hB1⟩ :=
          reaches_matMul_bj M eS dM pM hcTot st cat hlenCat hp hmode hdst hrA hrB hneA hneB
            hu hv hw hbiLt (by omega) ha hB hin htgtIn hcat htgtCat
        exact ⟨cat1, tc1, rp1, hlen1, htc1, hout1,
          fun r u' v' => by
            simpa only [hbj0, Nat.zero_le, true_and, ↓reduceIte] using hmat1 r u' v',
          hreach1, hB1⟩
    obtain ⟨cat1, tc1, rp1, hlen1, htc1, hout1, hmat1, hreach1, hB1⟩ := hstep_bi
    let stNext : KMPSState :=
      { st with
        head := { st.head with mode := 29, inPos := st.head.tgtIn, catPos := tc1, tgtCat := tc1 },
        pow := { st.pow with bi := st.pow.bi + 1, bj := 0 }, rip := rp1 }
    have hregA_eq : matEntryBits p.extraBase p.kThr p.bitW cat1 st.pow.regA st.pow.u st.pow.w =
        aBits := by
      have h := hmat1 ⟨st.pow.regA, hrA⟩ ⟨st.pow.u, hu⟩ ⟨st.pow.w, hw⟩
      simp only [hneA.symm, false_and, ↓reduceIte, add_zero, matRegFile, Matrix.of_apply] at h
      exact ofBits_injective h
    have hregB_eq : matEntryBits p.extraBase p.kThr p.bitW cat1 st.pow.regB st.pow.w st.pow.v =
        bBits := by
      have h := hmat1 ⟨st.pow.regB, hrB⟩ ⟨st.pow.w, hw⟩ ⟨st.pow.v, hv⟩
      simp only [hneB.symm, false_and, ↓reduceIte, add_zero, matRegFile, Matrix.of_apply] at h
      exact ofBits_injective h
    obtain ⟨cat', tc', rp', hlen', htc', hout2, hmat2, hreach2, hB2⟩ :=
      ih stNext cat1 hlen1 hp rfl hdst hrA hrB hneA hneB hu hv hw
        (by dsimp only [stNext]; omega) rfl hB1 htgtIn htgtIn htc1 htc1
        (by dsimp only [stNext]; omega)
    refine ⟨cat', tc', rp', hlen', htc', hout2.trans hout1, fun r u' v' => ?_,
      hreach1.trans hreach2, hB2⟩
    rw [hmat2 r u' v', hmat1 r u' v']
    dsimp only [stNext, p, aBits, bBits] at hregA_eq hregB_eq ⊢
    rw [hregA_eq, hregB_eq]
    by_cases hEq : r.val = st.pow.dst ∧ u'.val = st.pow.u ∧ v'.val = st.pow.v
    · simp only [hEq, and_self, ↓reduceIte, add_assoc]
      congr 1
      have hs := fin_sum_ge_succ st.pow.bi hbiLt
        (fun i : Fin (kmpsParams M eS dM pM w).bitW =>
          if matEntryBits (kmpsParams M eS dM pM w).extraBase (kmpsParams M eS dM pM w).kThr
            (kmpsParams M eS dM pM w).bitW cat st.pow.regA st.pow.u st.pow.w i then
            ∑ j : Fin (kmpsParams M eS dM pM w).bitW,
              if matEntryBits (kmpsParams M eS dM pM w).extraBase (kmpsParams M eS dM pM w).kThr
                (kmpsParams M eS dM pM w).bitW cat st.pow.regB st.pow.w st.pow.v j then
                signedOne st.pow.sign *
                  (2 ^ (i.val + j.val) : ZMod (2 ^ (kmpsParams M eS dM pM w).bitW))
              else 0
          else 0)
      simpa only [ite_and] using hs
    · simp only [hEq, ↓reduceIte, add_zero]

private theorem reaches_matMul_w {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot : ℕ}
    (hcTot : kmpsCNeed k (Fintype.card State) dM pM w.length ≤ cTot)
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : st.params = kmpsParams M eS dM pM w) (hmode : st.head.mode = 29)
    (hdst : st.pow.dst < 2 * (kmpsParams M eS dM pM w).dPow + 1)
    (hrA : st.pow.regA < 2 * (kmpsParams M eS dM pM w).dPow + 1)
    (hrB : st.pow.regB < 2 * (kmpsParams M eS dM pM w).dPow + 1)
    (hneA : st.pow.dst ≠ st.pow.regA) (hneB : st.pow.dst ≠ st.pow.regB)
    (hu : st.pow.u < (kmpsParams M eS dM pM w).kThr + 1)
    (hv : st.pow.v < (kmpsParams M eS dM pM w).kThr + 1)
    (hw : st.pow.w ≤ (kmpsParams M eS dM pM w).kThr + 1)
    (hbi0 : st.pow.bi = 0) (hbj0 : st.pow.bj = 0)
    (hB : st.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length))
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let p := kmpsParams M eS dM pM w
    let cNeed := kmpsCNeed k (Fintype.card State) dM pM w.length
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    let S := matRegFile p.extraBase p.kThr p.dPow p.bitW cat
    ∃ (cat' : List Bool) (tc' : ℕ) (rp' : KMPSRip),
      cat'.length = cTot ∧ tc' ≤ cTot ∧
      SameOutsideRegionC p.extraBase cNeed cTot cat' cat ∧
      (∀ (r : Fin (2 * p.dPow + 1)) (u' v' : Fin (p.kThr + 1)),
        matRegFile p.extraBase p.kThr p.dPow p.bitW cat' r u' v' =
          S r u' v' +
            if r.val = st.pow.dst ∧ u'.val = st.pow.u ∧ v'.val = st.pow.v then
              ∑ wk : Fin (p.kThr + 1), if st.pow.w ≤ wk.val then
                signedOne st.pow.sign * (S ⟨st.pow.regA, hrA⟩ u' wk * S ⟨st.pow.regB, hrB⟩ wk v')
              else 0
            else 0) ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := 29, inPos := st.head.tgtIn, catPos := tc', tgtCat := tc' },
          pow := { st.pow with v := st.pow.v + 1, w := 0, bi := 0, bj := 0 }, rip := rp' }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' htgtIn cat') ∧
        st'.Bounded B := by
  intro p cNeed B S
  obtain ⟨_, hk1B, _, _, _, _, _, _, _, _⟩ := kmpsParams_mat_bounds M eS dM pM w
  generalize hrem : (kmpsParams M eS dM pM w).kThr + 1 - st.pow.w = rem
  induction rem generalizing st cat hin htgtIn hcat htgtCat with
  | zero =>
    have hwEq : st.pow.w = p.kThr + 1 := by dsimp only [p]; omega
    have hal := reaches_align M eS dM pM st cat (by omega) hB hin htgtIn hcat htgtCat
    let stA : KMPSState :=
      { st with head := { st.head with inPos := st.head.tgtIn, catPos := st.head.tgtCat } }
    let stOut : KMPSState := { stA with pow := { st.pow with v := st.pow.v + 1, w := 0 } }
    have hstep29 : (kmpsStepMachine M eS dM pM).macroStep w (kmpsCfg w stA htgtIn cat) =
        kmpsCfg w stOut htgtIn cat := by
      rw [macroStep_aligned_mat M eS dM pM htgtIn (by dsimp only [stA]; omega)
        (by dsimp only [stA]; omega) rfl rfl, kmpsStepMat_mode29 _ hmode]
      simp only [stA, stOut, hp, p, Nat.ne_of_lt hu, Nat.ne_of_lt hv, hwEq, ↓reduceIte,
        Bool.false_eq_true, kmpsCfg, moveInputPos_stay, StepDir.toInt, add_zero]
    obtain ⟨h1, h2, h3, h4, h5, h6, _, _, h9, h10⟩ := hB.pow_le
    have hBOut : stOut.Bounded B :=
      hB.with_head_align.with_pow h1 h2 h3 h4 h5 h6 (by omega) (Nat.zero_le _) h9 h10
    have hstEq : stOut = { st with
        head := { st.head with
          mode := 29, inPos := st.head.tgtIn, catPos := st.head.tgtCat, tgtCat := st.head.tgtCat },
        pow := { st.pow with v := st.pow.v + 1, w := 0, bi := 0, bj := 0 }, rip := st.rip } := by
      rcases st with ⟨⟨m, ip, ti, cp, tc⟩, pr, co, tr, bs, q, sr,
        ⟨sk, sl, ds, rA, rB, sg, pu, pv, pw, bi, bj⟩, rp⟩
      dsimp only at hmode hbi0 hbj0; subst hmode; subst hbi0; subst hbj0; rfl
    refine ⟨cat, st.head.tgtCat, st.rip, hlenCat, htgtCat, SameOutsideRegionC.refl cat,
      fun r u' v' => ?_,
      by simpa only [← hstEq] using
        hal.trans (KMPSReaches.kmpsSingle hstep29 hB.with_head_align htgtCat htgtCat),
      hstEq ▸ hBOut⟩
    have hsum0 : (∑ wk : Fin (p.kThr + 1), if st.pow.w ≤ wk.val then
        signedOne st.pow.sign * (S ⟨st.pow.regA, hrA⟩ u' wk * S ⟨st.pow.regB, hrB⟩ wk v')
        else 0) = 0 :=
      Finset.sum_eq_zero fun wk _ => by have := wk.isLt; simp [show ¬ st.pow.w ≤ wk.val by omega]
    simp [hsum0, S]
  | succ rem' ih =>
    have hwLt : st.pow.w < (kmpsParams M eS dM pM w).kThr + 1 := by omega
    obtain ⟨cat1, tc1, rp1, hlen1, htc1, hout1, hmat1, hreach1, hB1⟩ :=
      reaches_matMul_bi M eS dM pM hcTot st cat hlenCat hp hmode hdst hrA hrB hneA hneB
        hu hv hwLt (by omega) hbj0 hB hin htgtIn hcat htgtCat
    let stNext : KMPSState :=
      { st with
        head := { st.head with mode := 29, inPos := st.head.tgtIn, catPos := tc1, tgtCat := tc1 },
        pow := { st.pow with w := st.pow.w + 1, bi := 0, bj := 0 }, rip := rp1 }
    have hSA : matRegFile p.extraBase p.kThr p.dPow p.bitW cat1 ⟨st.pow.regA, hrA⟩ =
        S ⟨st.pow.regA, hrA⟩ := by
      ext u' v'; simpa [hneA.symm] using hmat1 ⟨st.pow.regA, hrA⟩ u' v'
    have hSB : matRegFile p.extraBase p.kThr p.dPow p.bitW cat1 ⟨st.pow.regB, hrB⟩ =
        S ⟨st.pow.regB, hrB⟩ := by
      ext u' v'; simpa [hneB.symm] using hmat1 ⟨st.pow.regB, hrB⟩ u' v'
    obtain ⟨cat', tc', rp', hlen', htc', hout2, hmat2, hreach2, hB2⟩ :=
      ih stNext cat1 hlen1 hp rfl hdst hrA hrB hneA hneB hu hv (by dsimp only [stNext]; omega)
        rfl rfl hB1 htgtIn htgtIn htc1 htc1 (by dsimp only [stNext]; omega)
    refine ⟨cat', tc', rp', hlen', htc', hout2.trans hout1, fun r u' v' => ?_,
      hreach1.trans hreach2, hB2⟩
    rw [hmat2 r u' v', hmat1 r u' v']
    dsimp only [stNext, p, S] at hSA hSB ⊢
    rw [hSA, hSB]
    by_cases hEq : r.val = st.pow.dst ∧ u'.val = st.pow.u ∧ v'.val = st.pow.v
    · rcases hEq with ⟨hr, hu', hv'⟩
      simp only [hr, hu', hv', and_self, ↓reduceIte, hbi0, Nat.zero_le, true_and, add_assoc]
      congr 1
      have hterm : (∑ i : Fin (kmpsParams M eS dM pM w).bitW,
            if matEntryBits (kmpsParams M eS dM pM w).extraBase (kmpsParams M eS dM pM w).kThr
              (kmpsParams M eS dM pM w).bitW cat st.pow.regA st.pow.u st.pow.w i then
            ∑ j : Fin (kmpsParams M eS dM pM w).bitW,
              if matEntryBits (kmpsParams M eS dM pM w).extraBase (kmpsParams M eS dM pM w).kThr
                (kmpsParams M eS dM pM w).bitW cat st.pow.regB st.pow.w st.pow.v j then
              signedOne st.pow.sign *
                (2 ^ (i.val + j.val) : ZMod (2 ^ (kmpsParams M eS dM pM w).bitW)) else 0 else 0) =
          signedOne st.pow.sign *
            (matRegFile (kmpsParams M eS dM pM w).extraBase (kmpsParams M eS dM pM w).kThr
                (kmpsParams M eS dM pM w).dPow (kmpsParams M eS dM pM w).bitW cat
                ⟨st.pow.regA, hrA⟩ u' ⟨st.pow.w, hwLt⟩ *
              matRegFile (kmpsParams M eS dM pM w).extraBase (kmpsParams M eS dM pM w).kThr
                (kmpsParams M eS dM pM w).dPow (kmpsParams M eS dM pM w).bitW cat
                ⟨st.pow.regB, hrB⟩ ⟨st.pow.w, hwLt⟩ v') := by
        simp only [matRegFile, Matrix.of_apply, hu', hv', ofBits_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        cases matEntryBits (kmpsParams M eS dM pM w).extraBase (kmpsParams M eS dM pM w).kThr
          (kmpsParams M eS dM pM w).bitW cat st.pow.regA st.pow.u st.pow.w i
        · simp
        · simp only [↓reduceIte, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          cases matEntryBits (kmpsParams M eS dM pM w).extraBase (kmpsParams M eS dM pM w).kThr
            (kmpsParams M eS dM pM w).bitW cat st.pow.regB st.pow.w st.pow.v j <;> simp
      rw [hterm]
      exact fin_sum_ge_succ st.pow.w hwLt
        (fun wk : Fin ((kmpsParams M eS dM pM w).kThr + 1) =>
          signedOne st.pow.sign *
            (matRegFile (kmpsParams M eS dM pM w).extraBase (kmpsParams M eS dM pM w).kThr
                (kmpsParams M eS dM pM w).dPow (kmpsParams M eS dM pM w).bitW cat
                ⟨st.pow.regA, hrA⟩ u' wk *
              matRegFile (kmpsParams M eS dM pM w).extraBase (kmpsParams M eS dM pM w).kThr
                (kmpsParams M eS dM pM w).dPow (kmpsParams M eS dM pM w).bitW cat
                ⟨st.pow.regB, hrB⟩ wk v'))
    · simp only [hEq, ↓reduceIte, add_zero]

private theorem reaches_matMul_v {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot : ℕ}
    (hcTot : kmpsCNeed k (Fintype.card State) dM pM w.length ≤ cTot)
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : st.params = kmpsParams M eS dM pM w) (hmode : st.head.mode = 29)
    (hdst : st.pow.dst < 2 * (kmpsParams M eS dM pM w).dPow + 1)
    (hrA : st.pow.regA < 2 * (kmpsParams M eS dM pM w).dPow + 1)
    (hrB : st.pow.regB < 2 * (kmpsParams M eS dM pM w).dPow + 1)
    (hneA : st.pow.dst ≠ st.pow.regA) (hneB : st.pow.dst ≠ st.pow.regB)
    (hu : st.pow.u < (kmpsParams M eS dM pM w).kThr + 1)
    (hv : st.pow.v ≤ (kmpsParams M eS dM pM w).kThr + 1)
    (hw0 : st.pow.w = 0) (hbi0 : st.pow.bi = 0) (hbj0 : st.pow.bj = 0)
    (hB : st.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length))
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let p := kmpsParams M eS dM pM w
    let cNeed := kmpsCNeed k (Fintype.card State) dM pM w.length
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    let S := matRegFile p.extraBase p.kThr p.dPow p.bitW cat
    ∃ (cat' : List Bool) (tc' : ℕ) (rp' : KMPSRip),
      cat'.length = cTot ∧ tc' ≤ cTot ∧
      SameOutsideRegionC p.extraBase cNeed cTot cat' cat ∧
      (∀ (r : Fin (2 * p.dPow + 1)) (u' v' : Fin (p.kThr + 1)),
        matRegFile p.extraBase p.kThr p.dPow p.bitW cat' r u' v' =
          S r u' v' +
            if r.val = st.pow.dst ∧ u'.val = st.pow.u ∧ st.pow.v ≤ v'.val then
              signedOne st.pow.sign * (S ⟨st.pow.regA, hrA⟩ * S ⟨st.pow.regB, hrB⟩) u' v'
            else 0) ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := 29, inPos := st.head.tgtIn, catPos := tc', tgtCat := tc' },
          pow := { st.pow with u := st.pow.u + 1, v := 0, w := 0, bi := 0, bj := 0 }, rip := rp' }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' htgtIn cat') ∧
        st'.Bounded B := by
  intro p cNeed B S
  obtain ⟨_, hk1B, _, _, _, _, _, _, _, _⟩ := kmpsParams_mat_bounds M eS dM pM w
  generalize hrem : (kmpsParams M eS dM pM w).kThr + 1 - st.pow.v = rem
  induction rem generalizing st cat hin htgtIn hcat htgtCat with
  | zero =>
    have hvEq : st.pow.v = p.kThr + 1 := by dsimp only [p]; omega
    have hal := reaches_align M eS dM pM st cat (by omega) hB hin htgtIn hcat htgtCat
    let stA : KMPSState :=
      { st with head := { st.head with inPos := st.head.tgtIn, catPos := st.head.tgtCat } }
    let stOut : KMPSState := { stA with pow := { st.pow with u := st.pow.u + 1, v := 0 } }
    have hstep29 : (kmpsStepMachine M eS dM pM).macroStep w (kmpsCfg w stA htgtIn cat) =
        kmpsCfg w stOut htgtIn cat := by
      rw [macroStep_aligned_mat M eS dM pM htgtIn (by dsimp only [stA]; omega)
        (by dsimp only [stA]; omega) rfl rfl, kmpsStepMat_mode29 _ hmode]
      simp only [stA, stOut, hp, p, Nat.ne_of_lt hu, hvEq, ↓reduceIte, Bool.false_eq_true,
        kmpsCfg, moveInputPos_stay, StepDir.toInt, add_zero]
    obtain ⟨h1, h2, h3, h4, h5, _, _, h8, h9, h10⟩ := hB.pow_le
    have hBOut : stOut.Bounded B :=
      hB.with_head_align.with_pow h1 h2 h3 h4 h5 (by omega) (Nat.zero_le _) h8 h9 h10
    have hstEq : stOut = { st with
        head := { st.head with
          mode := 29, inPos := st.head.tgtIn, catPos := st.head.tgtCat, tgtCat := st.head.tgtCat },
        pow := { st.pow with u := st.pow.u + 1, v := 0, w := 0, bi := 0, bj := 0 },
        rip := st.rip } := by
      rcases st with ⟨⟨m, ip, ti, cp, tc⟩, pr, co, tr, bs, q, sr,
        ⟨sk, sl, ds, rA, rB, sg, pu, pv, pw, bi, bj⟩, rp⟩
      dsimp only at hmode hw0 hbi0 hbj0; subst hmode; subst hw0; subst hbi0; subst hbj0; rfl
    refine ⟨cat, st.head.tgtCat, st.rip, hlenCat, htgtCat, SameOutsideRegionC.refl cat,
      fun r u' v' => by have := v'.isLt; simp [S, show ¬ st.pow.v ≤ v'.val by omega],
      by simpa only [← hstEq] using
        hal.trans (KMPSReaches.kmpsSingle hstep29 hB.with_head_align htgtCat htgtCat),
      hstEq ▸ hBOut⟩
  | succ rem' ih =>
    have hvLt : st.pow.v < (kmpsParams M eS dM pM w).kThr + 1 := by omega
    obtain ⟨cat1, tc1, rp1, hlen1, htc1, hout1, hmat1, hreach1, hB1⟩ :=
      reaches_matMul_w M eS dM pM hcTot st cat hlenCat hp hmode hdst hrA hrB hneA hneB
        hu hvLt (by omega) hbi0 hbj0 hB hin htgtIn hcat htgtCat
    let stNext : KMPSState :=
      { st with
        head := { st.head with mode := 29, inPos := st.head.tgtIn, catPos := tc1, tgtCat := tc1 },
        pow := { st.pow with v := st.pow.v + 1, w := 0, bi := 0, bj := 0 }, rip := rp1 }
    have hSA : matRegFile p.extraBase p.kThr p.dPow p.bitW cat1 ⟨st.pow.regA, hrA⟩ =
        S ⟨st.pow.regA, hrA⟩ := by
      ext u' v'; simpa [hneA.symm] using hmat1 ⟨st.pow.regA, hrA⟩ u' v'
    have hSB : matRegFile p.extraBase p.kThr p.dPow p.bitW cat1 ⟨st.pow.regB, hrB⟩ =
        S ⟨st.pow.regB, hrB⟩ := by
      ext u' v'; simpa [hneB.symm] using hmat1 ⟨st.pow.regB, hrB⟩ u' v'
    obtain ⟨cat', tc', rp', hlen', htc', hout2, hmat2, hreach2, hB2⟩ :=
      ih stNext cat1 hlen1 hp rfl hdst hrA hrB hneA hneB hu (by dsimp only [stNext]; omega)
        rfl rfl rfl hB1 htgtIn htgtIn htc1 htc1 (by dsimp only [stNext]; omega)
    refine ⟨cat', tc', rp', hlen', htc', hout2.trans hout1, fun r u' v' => ?_,
      hreach1.trans hreach2, hB2⟩
    rw [hmat2 r u' v', hmat1 r u' v']
    dsimp only [stNext, p, S] at hSA hSB ⊢
    rw [hSA, hSB, hw0]
    by_cases hEq : r.val = st.pow.dst ∧ u'.val = st.pow.u
    · rcases hEq with ⟨hr, hu'⟩
      by_cases hv_eq : v'.val = st.pow.v
      · simp only [hr, hu', hv_eq, Nat.not_succ_le_self, le_rfl, Nat.zero_le, and_self, and_false,
          ↓reduceIte, add_zero, Matrix.mul_apply, Finset.mul_sum]
      · by_cases hle : st.pow.v ≤ v'.val
        · simp only [hr, hu', hv_eq, hle, show st.pow.v + 1 ≤ v'.val by omega, and_self, and_false,
            ↓reduceIte, add_zero]
        · simp only [hr, hu', hv_eq, hle, show ¬ st.pow.v + 1 ≤ v'.val by omega, and_false,
            ↓reduceIte, add_zero]
    · have h1 : ¬ (r.val = st.pow.dst ∧ u'.val = st.pow.u ∧ st.pow.v + 1 ≤ v'.val) :=
        fun h => hEq ⟨h.1, h.2.1⟩
      have h2 : ¬ (r.val = st.pow.dst ∧ u'.val = st.pow.u ∧ v'.val = st.pow.v) :=
        fun h => hEq ⟨h.1, h.2.1⟩
      have h3 : ¬ (r.val = st.pow.dst ∧ u'.val = st.pow.u ∧ st.pow.v ≤ v'.val) :=
        fun h => hEq ⟨h.1, h.2.1⟩
      simp only [h1, h2, h3, ↓reduceIte, add_zero]

private theorem reaches_matMul_u {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot : ℕ}
    (hcTot : kmpsCNeed k (Fintype.card State) dM pM w.length ≤ cTot)
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : st.params = kmpsParams M eS dM pM w) (hmode : st.head.mode = 29)
    (hdst : st.pow.dst < 2 * (kmpsParams M eS dM pM w).dPow + 1)
    (hrA : st.pow.regA < 2 * (kmpsParams M eS dM pM w).dPow + 1)
    (hrB : st.pow.regB < 2 * (kmpsParams M eS dM pM w).dPow + 1)
    (hneA : st.pow.dst ≠ st.pow.regA) (hneB : st.pow.dst ≠ st.pow.regB)
    (hu : st.pow.u ≤ (kmpsParams M eS dM pM w).kThr + 1)
    (hv0 : st.pow.v = 0) (hw0 : st.pow.w = 0) (hbi0 : st.pow.bi = 0) (hbj0 : st.pow.bj = 0)
    (hB : st.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length))
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let p := kmpsParams M eS dM pM w
    let cNeed := kmpsCNeed k (Fintype.card State) dM pM w.length
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    let S := matRegFile p.extraBase p.kThr p.dPow p.bitW cat
    ∃ (cat' : List Bool) (tc' : ℕ) (rp' : KMPSRip),
      cat'.length = cTot ∧ tc' ≤ cTot ∧
      SameOutsideRegionC p.extraBase cNeed cTot cat' cat ∧
      (∀ (r : Fin (2 * p.dPow + 1)) (u' v' : Fin (p.kThr + 1)),
        matRegFile p.extraBase p.kThr p.dPow p.bitW cat' r u' v' =
          S r u' v' +
            if r.val = st.pow.dst ∧ st.pow.u ≤ u'.val then
              signedOne st.pow.sign * (S ⟨st.pow.regA, hrA⟩ * S ⟨st.pow.regB, hrB⟩) u' v'
            else 0) ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := 32, inPos := st.head.tgtIn, catPos := tc', tgtCat := tc' },
          pow := { st.pow with u := p.kThr + 1, v := 0, w := 0, bi := 0, bj := 0 }, rip := rp' }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' htgtIn cat') ∧
        st'.Bounded B := by
  intro p cNeed B S
  obtain ⟨_, _, _, _, _, _, _, _, h64, _, _, _, _, _, _, _⟩ := kmpsParams_props M eS dM pM w
  generalize hrem : (kmpsParams M eS dM pM w).kThr + 1 - st.pow.u = rem
  induction rem generalizing st cat hin htgtIn hcat htgtCat with
  | zero =>
    have huEq : st.pow.u = p.kThr + 1 := by dsimp only [p]; omega
    have hal := reaches_align M eS dM pM st cat (by omega) hB hin htgtIn hcat htgtCat
    let stA : KMPSState :=
      { st with head := { st.head with inPos := st.head.tgtIn, catPos := st.head.tgtCat } }
    let stOut : KMPSState := { stA with head := { stA.head with mode := 32 } }
    have hstep29 : (kmpsStepMachine M eS dM pM).macroStep w (kmpsCfg w stA htgtIn cat) =
        kmpsCfg w stOut htgtIn cat := by
      rw [macroStep_aligned_mat M eS dM pM htgtIn (by dsimp only [stA]; omega)
        (by dsimp only [stA]; omega) rfl rfl, kmpsStepMat_mode29 _ hmode]
      simp only [stA, stOut, hp, p, huEq, ↓reduceIte, Bool.false_eq_true, kmpsCfg,
        moveInputPos_stay, StepDir.toInt, add_zero]
    have hstEq : stOut = { st with
        head := { st.head with
          mode := 32, inPos := st.head.tgtIn, catPos := st.head.tgtCat, tgtCat := st.head.tgtCat },
        pow := { st.pow with u := p.kThr + 1, v := 0, w := 0, bi := 0, bj := 0 },
        rip := st.rip } := by
      rcases st with ⟨hd, pr, co, tr, bs, q, sr,
        ⟨sk, sl, ds, rA, rB, sg, pu, pv, pw, bi, bj⟩, rp⟩
      dsimp only at huEq hv0 hw0 hbi0 hbj0; subst huEq; subst hv0; subst hw0; subst hbi0; subst hbj0
      rfl
    refine ⟨cat, st.head.tgtCat, st.rip, hlenCat, htgtCat, SameOutsideRegionC.refl cat,
      fun r u' v' => by have := u'.isLt; simp [S, show ¬ st.pow.u ≤ u'.val by omega],
      by simpa only [← hstEq] using
        hal.trans (KMPSReaches.kmpsSingle hstep29 hB.with_head_align htgtCat htgtCat),
      hstEq ▸ hB.with_head_align.with_head_mode ((by decide : 32 ≤ 64).trans h64)⟩
  | succ rem' ih =>
    have huLt : st.pow.u < (kmpsParams M eS dM pM w).kThr + 1 := by omega
    obtain ⟨cat1, tc1, rp1, hlen1, htc1, hout1, hmat1, hreach1, hB1⟩ :=
      reaches_matMul_v M eS dM pM hcTot st cat hlenCat hp hmode hdst hrA hrB hneA hneB
        huLt (by omega) hw0 hbi0 hbj0 hB hin htgtIn hcat htgtCat
    let stNext : KMPSState :=
      { st with
        head := { st.head with mode := 29, inPos := st.head.tgtIn, catPos := tc1, tgtCat := tc1 },
        pow := { st.pow with u := st.pow.u + 1, v := 0, w := 0, bi := 0, bj := 0 }, rip := rp1 }
    have hSA : matRegFile p.extraBase p.kThr p.dPow p.bitW cat1 ⟨st.pow.regA, hrA⟩ =
        S ⟨st.pow.regA, hrA⟩ := by
      ext u' v'; simpa [hneA.symm] using hmat1 ⟨st.pow.regA, hrA⟩ u' v'
    have hSB : matRegFile p.extraBase p.kThr p.dPow p.bitW cat1 ⟨st.pow.regB, hrB⟩ =
        S ⟨st.pow.regB, hrB⟩ := by
      ext u' v'; simpa [hneB.symm] using hmat1 ⟨st.pow.regB, hrB⟩ u' v'
    obtain ⟨cat', tc', rp', hlen', htc', hout2, hmat2, hreach2, hB2⟩ :=
      ih stNext cat1 hlen1 hp rfl hdst hrA hrB hneA hneB (by dsimp only [stNext]; omega)
        rfl rfl rfl rfl hB1 htgtIn htgtIn htc1 htc1 (by dsimp only [stNext]; omega)
    refine ⟨cat', tc', rp', hlen', htc', hout2.trans hout1, fun r u' v' => ?_,
      hreach1.trans hreach2, hB2⟩
    rw [hmat2 r u' v', hmat1 r u' v']
    dsimp only [stNext, p, S] at hSA hSB ⊢
    rw [hSA, hSB, hv0]
    by_cases hr : r.val = st.pow.dst
    · by_cases hueq : u'.val = st.pow.u
      · simp only [hr, hueq, Nat.zero_le, Nat.not_succ_le_self, le_rfl, and_self, and_false,
          ↓reduceIte, add_zero]
      · by_cases hle : st.pow.u ≤ u'.val
        · simp only [hr, hueq, hle, show st.pow.u + 1 ≤ u'.val by omega, and_self, and_false,
            false_and, ↓reduceIte, add_zero]
        · simp only [hr, hueq, hle, show ¬ st.pow.u + 1 ≤ u'.val by omega, and_false, false_and,
            ↓reduceIte, add_zero]
    · simp only [hr, false_and, ↓reduceIte, add_zero]

private theorem reaches_matMul {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot : ℕ}
    (hcTot : kmpsCNeed k (Fintype.card State) dM pM w.length ≤ cTot)
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : st.params = kmpsParams M eS dM pM w) (hmode : st.head.mode = 29)
    (hdst : st.pow.dst < 2 * (kmpsParams M eS dM pM w).dPow + 1)
    (hrA : st.pow.regA < 2 * (kmpsParams M eS dM pM w).dPow + 1)
    (hrB : st.pow.regB < 2 * (kmpsParams M eS dM pM w).dPow + 1)
    (hneA : st.pow.dst ≠ st.pow.regA) (hneB : st.pow.dst ≠ st.pow.regB)
    (hu0 : st.pow.u = 0) (hv0 : st.pow.v = 0) (hw0 : st.pow.w = 0)
    (hbi0 : st.pow.bi = 0) (hbj0 : st.pow.bj = 0)
    (hB : st.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length))
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let p := kmpsParams M eS dM pM w
    let cNeed := kmpsCNeed k (Fintype.card State) dM pM w.length
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    let S := matRegFile p.extraBase p.kThr p.dPow p.bitW cat
    ∃ (cat' : List Bool) (tc' : ℕ) (rp' : KMPSRip),
      cat'.length = cTot ∧ tc' ≤ cTot ∧
      SameOutsideRegionC p.extraBase cNeed cTot cat' cat ∧
      matRegFile p.extraBase p.kThr p.dPow p.bitW cat' =
        Function.update S ⟨st.pow.dst, hdst⟩
          (S ⟨st.pow.dst, hdst⟩ +
            signedOne st.pow.sign * (S ⟨st.pow.regA, hrA⟩ * S ⟨st.pow.regB, hrB⟩)) ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := 32, inPos := st.head.tgtIn, catPos := tc', tgtCat := tc' },
          pow := { st.pow with u := p.kThr + 1, v := 0, w := 0, bi := 0, bj := 0 }, rip := rp' }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' htgtIn cat') ∧
        st'.Bounded B := by
  intro p cNeed B S
  obtain ⟨cat', tc', rp', hlen', htc', hout', hmat', hreach', hB'⟩ :=
    reaches_matMul_u M eS dM pM hcTot st cat hlenCat hp hmode hdst hrA hrB hneA hneB
      (by omega) hv0 hw0 hbi0 hbj0 hB hin htgtIn hcat htgtCat
  refine ⟨cat', tc', rp', hlen', htc', hout', ?_, hreach', hB'⟩
  funext r
  by_cases hr : r = ⟨st.pow.dst, hdst⟩
  · subst hr; ext u' v'
    have h := hmat' ⟨st.pow.dst, hdst⟩ u' v'
    simp only [hu0, Nat.zero_le, and_self, ↓reduceIte, Function.update_self, Matrix.add_apply,
      signedOne_matrix_mul_apply] at h ⊢
    exact h
  · have hr' : r.val ≠ st.pow.dst := fun h => hr (Fin.ext h)
    ext u' v'; have h := hmat' r u' v'
    simp only [hr', false_and, ↓reduceIte, add_zero, Function.update_of_ne hr] at h ⊢
    exact h

/-! ### Iterative `matPowIterStep` dispatcher (`mode 32`) -/

private theorem matPowTarget_val_eq (d restLen : ℕ) (fWT : Bool) :
    (matPowTarget d restLen fWT).val =
      if restLen = 0 then 0
      else if restLen ≤ d then
        if fWT then 2 * (d - restLen) + 2 else 2 * (d - restLen) + 1
      else 0 := by
  unfold matPowTarget; split_ifs <;> rfl

private theorem matPowTarget_disjoint_nat {d restLen k' : ℕ} (wT : Bool)
    (hle : restLen ≤ d) (hk : d - restLen = k' + 1) :
    (matPowTarget d restLen wT).val ≠ 2 * k' + 1 ∧
    (matPowTarget d restLen wT).val ≠ 2 * k' + 2 := by
  rw [matPowTarget_val_eq]; split_ifs <;> omega

private theorem reaches_matPowStep_mul {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot k' : ℕ}
    (hcTot : kmpsCNeed k (Fintype.card State) dM pM w.length ≤ cTot)
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : st.params = kmpsParams M eS dM pM w) (hmode : st.head.mode = 32)
    (f : MatPowFrame) (rest : List MatPowFrame)
    (hlenStk : (f :: rest).length ≤ (kmpsParams M eS dM pM w).dPow + 1)
    (hk : (kmpsParams M eS dM pM w).dPow - rest.length = k' + 1)
    (hph8 : f.phase.val < 8) (heven : f.phase.val % 2 = 0)
    (hstk : st.pow.stk = encStack (f :: rest)) (hstkLen : st.pow.stkLen = (f :: rest).length)
    (hB : st.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length))
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let p := kmpsParams M eS dM pM w
    let cNeed := kmpsCNeed k (Fintype.card State) dM pM w.length
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    let S := matRegFile p.extraBase p.kThr p.dPow p.bitW cat
    let f' : MatPowFrame := { f with phase := ⟨f.phase.val + 1, by omega⟩ }
    let mulSign := if f.phase.val = 0 ∨ f.phase.val = 4 then f.sign else !f.sign
    let dst := matPowTarget p.dPow rest.length f.whichTarget
    ∃ (cat' : List Bool) (tc' : ℕ) (pw' : KMPSPow) (rp' : KMPSRip),
      cat'.length = cTot ∧ tc' ≤ cTot ∧
      SameOutsideRegionC p.extraBase cNeed cTot cat' cat ∧
      matRegFile p.extraBase p.kThr p.dPow p.bitW cat' =
        Function.update S dst
          (S dst + signedOne mulSign *
            (S ⟨2 * k' + 1, by dsimp only [p]; omega⟩ *
              S ⟨2 * k' + 2, by dsimp only [p]; omega⟩)) ∧
      pw'.stk = encStack (f' :: rest) ∧ pw'.stkLen = (f' :: rest).length ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := 32, inPos := st.head.tgtIn, catPos := tc', tgtCat := tc' },
          pow := pw', rip := rp' }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' htgtIn cat') ∧
        st'.Bounded B := by
  intro p cNeed B S f' mulSign dst
  obtain ⟨_, _, _, _, _, _, _, _, h64, h37, _, _, _, _, _, _⟩ := kmpsParams_props M eS dM pM w
  obtain ⟨_, _, _, _, h2d2B, hd1B, _, _, _, _⟩ := kmpsParams_mat_bounds M eS dM pM w
  have hstkPos : st.pow.stk ≠ 0 := by
    rw [hstk]; exact Nat.ne_of_gt (encodeStackBase_cons_pos 37 encFrame f rest)
  have hmod : st.pow.stk % 37 - 1 = encFrame f := by
    rw [hstk]; exact encodeStackBase_cons_mod (encFrame_lt f) rest
  have hdiv : st.pow.stk / 37 = encStack rest := by
    rw [hstk]; exact encodeStackBase_cons_div (encFrame_lt f) rest
  have hrestLen : st.pow.stkLen - 1 = rest.length := by rw [hstkLen]; simp
  have hrest_le : rest.length ≤ p.dPow := by
    simp only [List.length_cons] at hlenStk; dsimp only [p]; omega
  have hdst_val : (if rest.length = 0 then 0 else if rest.length ≤ p.dPow then
        if f.whichTarget then 2 * (k' + 1) + 2 else 2 * (k' + 1) + 1
        else 0) = dst.val := by
    have h := (matPowTarget_val_eq p.dPow rest.length f.whichTarget).symm
    dsimp only [p] at h ⊢; rw [hk] at h; exact h
  have hdisj := matPowTarget_disjoint_nat f.whichTarget hrest_le hk
  have hal := reaches_align M eS dM pM st cat (by omega) hB hin htgtIn hcat htgtCat
  let stA : KMPSState :=
    { st with head := { st.head with inPos := st.head.tgtIn, catPos := st.head.tgtCat } }
  let st29 : KMPSState :=
    { stA with
      head := { stA.head with mode := 29 },
      pow := { st.pow with
        stk := encStack (f' :: rest), dst := dst.val,
        regA := 2 * k' + 1, regB := 2 * k' + 2, sign := mulSign,
        u := 0, v := 0, w := 0, bi := 0, bj := 0 } }
  have hstep32 : (kmpsStepMachine M eS dM pM).macroStep w (kmpsCfg w stA htgtIn cat) =
      kmpsCfg w st29 htgtIn cat := by
    rw [macroStep_aligned_mat M eS dM pM htgtIn (by dsimp only [stA]; omega)
      (by dsimp only [stA]; omega) rfl rfl, kmpsStepMat_mode32 _ hmode]
    have hcode : (if f.whichTarget then 18 else 0) + (if f.sign then 9 else 0) + (f.phase.val + 1) =
        encFrame f' := rfl
    dsimp only [p] at hdst_val
    simp only [stA, st29, hp, p, hstkPos, hmod, hdiv, hrestLen, encFrame_div_18,
      encFrame_div_9_mod_2, encFrame_mod_9, hk, hdst_val, Nat.succ_ne_zero, Nat.ne_of_lt hph8,
      heven, hcode, add_tsub_cancel_right, encStack, encodeStackBase, mulSign, ↓reduceIte,
      Bool.false_eq_true, kmpsCfg, moveInputPos_stay, StepDir.toInt, add_zero, add_assoc]
  have hstk'B : encStack (f' :: rest) ≤ B :=
    ((encodeStackBase_lt_pow encFrame_lt (f' :: rest)).le.trans
      (Nat.pow_le_pow_right (by decide) hlenStk)).trans h37
  have hB29 : st29.Bounded B :=
    (hB.with_head_align.with_head_mode ((by decide : 29 ≤ 64).trans h64)).with_pow
      hstk'B (by rw [hstkLen]; simp only [List.length_cons] at hlenStk ⊢; omega)
      (by have := dst.isLt; dsimp only [p] at *; omega)
      (by dsimp only [p] at *; omega) (by dsimp only [p] at *; omega)
      (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
  obtain ⟨cat', tc', rp', hlen', htc', hout', hmat', hreach29, hB'⟩ :=
    reaches_matMul M eS dM pM hcTot st29 cat hlenCat hp rfl dst.isLt
      (by dsimp only [st29]; omega) (by dsimp only [st29]; omega) hdisj.1 hdisj.2
      rfl rfl rfl rfl rfl hB29 htgtIn htgtIn htgtCat htgtCat
  exact ⟨cat', tc', { st29.pow with u := p.kThr + 1, v := 0, w := 0, bi := 0, bj := 0 }, rp',
    hlen', htc', hout', by simpa only [st29] using hmat', rfl, hstkLen,
    (hal.trans (KMPSReaches.kmpsSingle hstep32 hB.with_head_align htgtCat htgtCat)).trans hreach29,
    hB'⟩

private theorem reaches_matPowStep_push {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot k' : ℕ}
    (st : KMPSState) (cat : List Bool)
    (hp : st.params = kmpsParams M eS dM pM w) (hmode : st.head.mode = 32)
    (f : MatPowFrame) (rest : List MatPowFrame)
    (hk : (kmpsParams M eS dM pM w).dPow - rest.length = k' + 1)
    (hph8 : f.phase.val < 8) (hodd : f.phase.val % 2 ≠ 0)
    (hstk : st.pow.stk = encStack (f :: rest)) (hstkLen : st.pow.stkLen = (f :: rest).length)
    (hB : st.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length))
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    let f' : MatPowFrame := { f with phase := ⟨f.phase.val + 1, by omega⟩ }
    let ch : MatPowFrame :=
      ⟨decide (f.phase.val = 3 ∨ f.phase.val = 7), decide (f.phase.val = 1 ∨ f.phase.val = 3),
        ⟨0, by decide⟩⟩
    ∃ (pw' : KMPSPow),
      pw'.stk = encStack (ch :: f' :: rest) ∧ pw'.stkLen = (ch :: f' :: rest).length ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := 32, inPos := st.head.tgtIn, catPos := st.head.tgtCat,
            tgtCat := st.head.tgtCat },
          pow := pw' }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' htgtIn cat) ∧
        st'.Bounded B := by
  intro B f' ch
  obtain ⟨_, _, _, _, _, _, _, _, _, h37, _, _, _, _, _, _⟩ := kmpsParams_props M eS dM pM w
  obtain ⟨_, _, _, _, _, hd1B, _, _, _, _⟩ := kmpsParams_mat_bounds M eS dM pM w
  have hstkPos : st.pow.stk ≠ 0 := by
    rw [hstk]; exact Nat.ne_of_gt (encodeStackBase_cons_pos 37 encFrame f rest)
  have hmod : st.pow.stk % 37 - 1 = encFrame f := by
    rw [hstk]; exact encodeStackBase_cons_mod (encFrame_lt f) rest
  have hdiv : st.pow.stk / 37 = encStack rest := by
    rw [hstk]; exact encodeStackBase_cons_div (encFrame_lt f) rest
  have hrestLen : st.pow.stkLen - 1 = rest.length := by rw [hstkLen]; simp
  have hal := reaches_align M eS dM pM st cat (by omega) hB hin htgtIn hcat htgtCat
  let stA : KMPSState :=
    { st with head := { st.head with inPos := st.head.tgtIn, catPos := st.head.tgtCat } }
  let stOut : KMPSState :=
    { stA with pow := { st.pow with
      stk := encStack (ch :: f' :: rest), stkLen := st.pow.stkLen + 1 } }
  have hstep32 : (kmpsStepMachine M eS dM pM).macroStep w (kmpsCfg w stA htgtIn cat) =
      kmpsCfg w stOut htgtIn cat := by
    rw [macroStep_aligned_mat M eS dM pM htgtIn (by dsimp only [stA]; omega)
      (by dsimp only [stA]; omega) rfl rfl, kmpsStepMat_mode32 _ hmode]
    have hc1 : (if f.whichTarget then 18 else 0) + (if f.sign then 9 else 0) + (f.phase.val + 1) =
        encFrame f' := rfl
    have hc2 : (if decide (f.phase.val = 3 ∨ f.phase.val = 7) = true then 18 else 0) +
        (if decide (f.phase.val = 1 ∨ f.phase.val = 3) = true then 9 else 0) = encFrame ch := by
      simp [encFrame, ch]
    simp only [stA, stOut, hp, hstkPos, hmod, hdiv, hrestLen, encFrame_div_18,
      encFrame_div_9_mod_2, encFrame_mod_9, hk, Nat.succ_ne_zero, Nat.ne_of_lt hph8, hodd, hc1,
      hc2, encStack, encodeStackBase, ↓reduceIte, Bool.false_eq_true, kmpsCfg, moveInputPos_stay,
      StepDir.toInt, add_zero, add_assoc]
  have hlen2 : (ch :: f' :: rest).length ≤ (kmpsParams M eS dM pM w).dPow + 1 := by simp; omega
  have hstk'B : encStack (ch :: f' :: rest) ≤ B :=
    ((encodeStackBase_lt_pow encFrame_lt (ch :: f' :: rest)).le.trans
      (Nat.pow_le_pow_right (by decide) hlen2)).trans h37
  obtain ⟨_, _, hpw3, hpw4, hpw5, hpw6, hpw7, hpw8, hpw9, hpw10⟩ := hB.pow_le
  have hBOut : stOut.Bounded B :=
    hB.with_head_align.with_pow hstk'B (by rw [hstkLen]; simp; omega)
      hpw3 hpw4 hpw5 hpw6 hpw7 hpw8 hpw9 hpw10
  have hstEq : stOut = { st with
      head := { st.head with
        mode := 32, inPos := st.head.tgtIn, catPos := st.head.tgtCat, tgtCat := st.head.tgtCat },
      pow := stOut.pow } := by
    rcases st with ⟨⟨m, ip, ti, cp, tc⟩, pr, co, tr, bs, q, sr, pw, rp⟩
    dsimp only at hmode; subst hmode; rfl
  exact ⟨stOut.pow, rfl, by dsimp only [stOut]; rw [hstkLen]; simp,
    by simpa only [← hstEq] using
      hal.trans (KMPSReaches.kmpsSingle hstep32 hB.with_head_align htgtCat htgtCat),
    hstEq ▸ hBOut⟩

private theorem matPowIterStep_eq_mul {R : Type*} [Ring R] (A : R) (d k' : ℕ)
    (wT sgn : Bool) (ph : ℕ) (hph : ph < 9) (h8 : ph ≠ 8) (heven : ph % 2 = 0)
    (rest : List MatPowFrame) (hk : d - rest.length = k' + 1) (S : Fin (2 * d + 1) → R) :
    matPowIterStep A d (⟨wT, sgn, ⟨ph, hph⟩⟩ :: rest, S) =
      ({ whichTarget := wT, sign := sgn, phase := ⟨ph + 1, by omega⟩ } :: rest,
        Function.update S (matPowTarget d rest.length wT)
          (S (matPowTarget d rest.length wT) +
            signedOne (if ph = 0 ∨ ph = 4 then sgn else !sgn) *
              (S ⟨2 * k' + 1, by omega⟩ * S ⟨2 * k' + 2, by omega⟩))) := by
  dsimp only [matPowIterStep]
  split
  · rename_i hk0; omega
  · rename_i k'' hk''; have : k'' = k' := by omega
    subst this; interval_cases ph <;> first | contradiction | rfl

private theorem matPowIterStep_eq_push {R : Type*} [Ring R] (A : R) (d k' : ℕ)
    (wT sgn : Bool) (ph : ℕ) (hph : ph < 9) (h8 : ph ≠ 8) (hodd : ph % 2 ≠ 0)
    (rest : List MatPowFrame) (hk : d - rest.length = k' + 1) (S : Fin (2 * d + 1) → R) :
    matPowIterStep A d (⟨wT, sgn, ⟨ph, hph⟩⟩ :: rest, S) =
      (⟨decide (ph = 3 ∨ ph = 7), decide (ph = 1 ∨ ph = 3), ⟨0, by decide⟩⟩ ::
        { whichTarget := wT, sign := sgn, phase := ⟨ph + 1, by omega⟩ } :: rest, S) := by
  dsimp only [matPowIterStep]
  split
  · rename_i hk0; omega
  · interval_cases ph <;> first | contradiction | rfl

private theorem reaches_matPowStep {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot : ℕ}
    (hcTot : kmpsCNeed k (Fintype.card State) dM pM w.length ≤ cTot)
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : st.params = kmpsParams M eS dM pM w) (hmode : st.head.mode = 32)
    (f : MatPowFrame) (rest : List MatPowFrame)
    (hlenStk : (f :: rest).length ≤ (kmpsParams M eS dM pM w).dPow + 1)
    (hstk : st.pow.stk = encStack (f :: rest)) (hstkLen : st.pow.stkLen = (f :: rest).length)
    (hoff : st.comp.actOff + (kmpsParams M eS dM pM w).c ≤ (kmpsParams M eS dM pM w).extraBase)
    (hsmall : ((ptmForest M eS w (kmpsParams M eS dM pM w).s (kmpsParams M eS dM pM w).c).treeFinset
      (catSlice cat st.comp.actOff (kmpsParams M eS dM pM w).c)).card <
      (kmpsParams M eS dM pM w).kThr)
    (hB : st.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length))
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let p := kmpsParams M eS dM pM w
    let cNeed := kmpsCNeed k (Fintype.card State) dM pM w.length
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    let σ := catSlice cat st.comp.actOff p.c
    let A : Matrix (Fin (p.kThr + 1)) (Fin (p.kThr + 1)) (ZMod (2 ^ p.bitW)) :=
      (ptmTreeMatrix M eS w p.s p.c σ p.kThr).map Nat.cast
    let S := matRegFile p.extraBase p.kThr p.dPow p.bitW cat
    let stepRes := matPowIterStep A p.dPow (f :: rest, S)
    ∃ (cat' : List Bool) (inP' catP' : ℕ) (q' : KMPSQuery) (tr' : KMPSTour) (pw' : KMPSPow)
      (rp' : KMPSRip) (hin' : inP' < w.length + 2),
      cat'.length = cTot ∧ catP' ≤ cTot ∧
      SameOutsideRegionC p.extraBase cNeed cTot cat' cat ∧
      matRegFile p.extraBase p.kThr p.dPow p.bitW cat' = stepRes.2 ∧
      pw'.stk = encStack stepRes.1 ∧ pw'.stkLen = stepRes.1.length ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := 32, inPos := inP', tgtIn := inP', catPos := catP', tgtCat := catP' },
          tour := tr', query := q', pow := pw', rip := rp' }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' hin' cat') ∧
        st'.Bounded B := by
  intro p cNeed B σ A S stepRes
  obtain ⟨_, _, _, _, _, _, _, _, h64, h37, _, _, _, _, _, _⟩ := kmpsParams_props M eS dM pM w
  obtain ⟨_, _, _, _, h2d2B, hd1B, _, _, _, _⟩ := kmpsParams_mat_bounds M eS dM pM w
  have hstkPos : st.pow.stk ≠ 0 := by
    rw [hstk]; exact Nat.ne_of_gt (encodeStackBase_cons_pos 37 encFrame f rest)
  have hmod : st.pow.stk % 37 - 1 = encFrame f := by
    rw [hstk]; exact encodeStackBase_cons_mod (encFrame_lt f) rest
  have hdiv : st.pow.stk / 37 = encStack rest := by
    rw [hstk]; exact encodeStackBase_cons_div (encFrame_lt f) rest
  have hrestLen : st.pow.stkLen - 1 = rest.length := by rw [hstkLen]; simp
  have hrest_le : rest.length ≤ p.dPow := by
    simp only [List.length_cons] at hlenStk; dsimp only [p]; omega
  have hrestStkB : encStack rest ≤ B :=
    ((encodeStackBase_lt_pow encFrame_lt rest).le.trans
      (Nat.pow_le_pow_right (by decide) (by dsimp only [p] at hrest_le; omega))).trans h37
  obtain ⟨_, _, hpw3, hpw4, hpw5, hpw6, hpw7, hpw8, hpw9, hpw10⟩ := hB.pow_le
  cases hk : (kmpsParams M eS dM pM w).dPow - rest.length with
  | zero =>
    have hal := reaches_align M eS dM pM st cat (by omega) hB hin htgtIn hcat htgtCat
    let stA : KMPSState :=
      { st with head := { st.head with inPos := st.head.tgtIn, catPos := st.head.tgtCat } }
    let dst := matPowTarget p.dPow rest.length f.whichTarget
    let st28 : KMPSState :=
      { stA with
        head := { stA.head with mode := 28 },
        pow := { st.pow with
          stk := encStack rest, stkLen := rest.length, dst := dst.val, sign := f.sign,
          u := 0, v := 0 } }
    have hstep32 : (kmpsStepMachine M eS dM pM).macroStep w (kmpsCfg w stA htgtIn cat) =
        kmpsCfg w st28 htgtIn cat := by
      rw [macroStep_aligned_mat M eS dM pM htgtIn (by dsimp only [stA]; omega)
        (by dsimp only [stA]; omega) rfl rfl, kmpsStepMat_mode32 _ hmode]
      have hdst_val : (if rest.length = 0 then 0
          else if rest.length ≤ (kmpsParams M eS dM pM w).dPow then
            if f.whichTarget = true then 2 * 0 + 2 else 2 * 0 + 1
          else 0) = dst.val := by
        have h := (matPowTarget_val_eq p.dPow rest.length f.whichTarget).symm
        dsimp only [p] at h; rw [hk] at h; exact h
      simp only [stA, st28, hp, hstkPos, hmod, hdiv, hrestLen, encFrame_div_18,
        encFrame_div_9_mod_2, hk, hdst_val, ↓reduceIte, Bool.false_eq_true, kmpsCfg,
        moveInputPos_stay, StepDir.toInt, add_zero]
    have hB28 : st28.Bounded B :=
      (hB.with_head_align.with_head_mode ((by decide : 28 ≤ 64).trans h64)).with_pow
        hrestStkB (by dsimp only [p] at hrest_le; omega)
        (by have := dst.isLt; dsimp only [p] at *; omega) hpw4 hpw5
        (Nat.zero_le _) (Nat.zero_le _) hpw8 hpw9 hpw10
    obtain ⟨cat', inP', catP', q', tr', rp', hin', hlen', hcatP', hout', hmat', hreach28, hB'⟩ :=
      reaches_matAdd M eS dM pM hcTot st28 cat hlenCat hp rfl dst.isLt rfl rfl hoff hsmall hB28
        htgtIn htgtIn htgtCat htgtCat
    have hres_eq : stepRes = (rest, Function.update S dst (S dst + signedOne f.sign * A)) := by
      dsimp only [stepRes, matPowIterStep]
      split
      · rfl
      · rename_i k' hk'; dsimp only [p] at hk'; omega
    exact ⟨cat', inP', catP', q', tr', { st28.pow with u := p.kThr + 1, v := 0 }, rp', hin',
      hlen', hcatP', hout', by rw [hmat', hres_eq], by rw [hres_eq], by rw [hres_eq],
      (hal.trans (KMPSReaches.kmpsSingle hstep32 hB.with_head_align htgtCat htgtCat)).trans
        hreach28, hB'⟩
  | succ k' =>
    rcases f with ⟨wT, sgn, ⟨ph, hph⟩⟩
    by_cases h8 : ph = 8
    · subst h8
      have hal := reaches_align M eS dM pM st cat (by omega) hB hin htgtIn hcat htgtCat
      let stA : KMPSState :=
        { st with head := { st.head with inPos := st.head.tgtIn, catPos := st.head.tgtCat } }
      let stOut : KMPSState :=
        { stA with pow := { st.pow with stk := encStack rest, stkLen := rest.length } }
      have hstep32 : (kmpsStepMachine M eS dM pM).macroStep w (kmpsCfg w stA htgtIn cat) =
          kmpsCfg w stOut htgtIn cat := by
        rw [macroStep_aligned_mat M eS dM pM htgtIn (by dsimp only [stA]; omega)
          (by dsimp only [stA]; omega) rfl rfl, kmpsStepMat_mode32 _ hmode]
        simp only [stA, stOut, hp, hstkPos, hmod, hdiv, hrestLen, encFrame_mod_9, hk,
          Nat.succ_ne_zero, ↓reduceIte, Bool.false_eq_true, kmpsCfg, moveInputPos_stay,
          StepDir.toInt, add_zero]
      have hBOut : stOut.Bounded B :=
        hB.with_head_align.with_pow hrestStkB (by dsimp only [p] at hrest_le; omega) hpw3 hpw4 hpw5
          hpw6 hpw7 hpw8 hpw9 hpw10
      have hmstep : stepRes = (rest, S) := by
        dsimp only [stepRes, matPowIterStep]
        split
        · rename_i hk0; dsimp only [p] at hk0; omega
        · rfl
      have hstEq : stOut = { st with
          head := { st.head with
            mode := 32, inPos := st.head.tgtIn, tgtIn := st.head.tgtIn,
            catPos := st.head.tgtCat, tgtCat := st.head.tgtCat },
          tour := st.tour, query := st.query, pow := stOut.pow, rip := st.rip } := by
        rcases st with ⟨⟨m, ip, ti, cp, tc⟩, pr, co, tr, bs, q, sr, pw, rp⟩
        dsimp only at hmode; subst hmode; rfl
      exact ⟨cat, st.head.tgtIn, st.head.tgtCat, st.query, st.tour, stOut.pow, st.rip, htgtIn,
        hlenCat, htgtCat, SameOutsideRegionC.refl cat, by rw [hmstep], by rw [hmstep],
        by rw [hmstep],
        by simpa only [← hstEq] using
          hal.trans (KMPSReaches.kmpsSingle hstep32 hB.with_head_align htgtCat htgtCat),
        hstEq ▸ hBOut⟩
    · by_cases heven : ph % 2 = 0
      · obtain ⟨cat', tc', pw', rp', hlen', htc', hout', hmat', hstk', hlenStk', hreach', hB'⟩ :=
          reaches_matPowStep_mul M eS dM pM hcTot st cat hlenCat hp hmode ⟨wT, sgn, ⟨ph, hph⟩⟩ rest
            hlenStk hk (show ph < 8 by omega) heven hstk hstkLen hB hin htgtIn hcat htgtCat
        have hmstep := matPowIterStep_eq_mul A p.dPow k' wT sgn ph hph h8 heven rest hk S
        exact ⟨cat', st.head.tgtIn, tc', st.query, st.tour, pw', rp', htgtIn, hlen', htc', hout',
          by dsimp only [stepRes]; rw [hmstep]; exact hmat',
          by dsimp only [stepRes]; rw [hmstep]; exact hstk',
          by dsimp only [stepRes]; rw [hmstep]; exact hlenStk', hreach', hB'⟩
      · obtain ⟨pw', hstk', hlen', hreach', hB'⟩ :=
          reaches_matPowStep_push M eS dM pM st cat hp hmode ⟨wT, sgn, ⟨ph, hph⟩⟩ rest
            hk (show ph < 8 by omega) heven hstk hstkLen hB hin htgtIn hcat htgtCat
        have hmstep := matPowIterStep_eq_push A p.dPow k' wT sgn ph hph h8 heven rest hk S
        exact ⟨cat, st.head.tgtIn, st.head.tgtCat, st.query, st.tour, pw', st.rip, htgtIn,
          hlenCat, htgtCat, SameOutsideRegionC.refl cat,
          by dsimp only [stepRes]; rw [hmstep],
          by dsimp only [stepRes]; rw [hmstep]; exact hstk',
          by dsimp only [stepRes]; rw [hmstep]; exact hlen', hreach', hB'⟩

private theorem reaches_matPowIter {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot : ℕ}
    (hcTot : kmpsCNeed k (Fintype.card State) dM pM w.length ≤ cTot)
    (t : ℕ) (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : st.params = kmpsParams M eS dM pM w) (hmode : st.head.mode = 32)
    (stk0 : List MatPowFrame) (hlen0 : stk0.length ≤ (kmpsParams M eS dM pM w).dPow + 1)
    (hstk : st.pow.stk = encStack stk0) (hstkLen : st.pow.stkLen = stk0.length)
    (hoff : st.comp.actOff + (kmpsParams M eS dM pM w).c ≤ (kmpsParams M eS dM pM w).extraBase)
    (hsmall : ((ptmForest M eS w (kmpsParams M eS dM pM w).s (kmpsParams M eS dM pM w).c).treeFinset
      (catSlice cat st.comp.actOff (kmpsParams M eS dM pM w).c)).card <
      (kmpsParams M eS dM pM w).kThr)
    (hB : st.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length))
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let p := kmpsParams M eS dM pM w
    let cNeed := kmpsCNeed k (Fintype.card State) dM pM w.length
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    let σ := catSlice cat st.comp.actOff p.c
    let A : Matrix (Fin (p.kThr + 1)) (Fin (p.kThr + 1)) (ZMod (2 ^ p.bitW)) :=
      (ptmTreeMatrix M eS w p.s p.c σ p.kThr).map Nat.cast
    let S := matRegFile p.extraBase p.kThr p.dPow p.bitW cat
    let res := (matPowIterStep A p.dPow)^[t] (stk0, S)
    ∃ (cat' : List Bool) (inP' catP' : ℕ) (q' : KMPSQuery) (tr' : KMPSTour) (pw' : KMPSPow)
      (rp' : KMPSRip) (hin' : inP' < w.length + 2),
      cat'.length = cTot ∧ catP' ≤ cTot ∧
      SameOutsideRegionC p.extraBase cNeed cTot cat' cat ∧
      matRegFile p.extraBase p.kThr p.dPow p.bitW cat' = res.2 ∧
      pw'.stk = encStack res.1 ∧ pw'.stkLen = res.1.length ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := 32, inPos := inP', tgtIn := inP', catPos := catP', tgtCat := catP' },
          tour := tr', query := q', pow := pw', rip := rp' }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' hin' cat') ∧
        st'.Bounded B := by
  intro p cNeed B σ A S
  obtain ⟨_, _, _, _, _, _, _, _, hex_le, _⟩ := kmpsParams_mat_bounds M eS dM pM w
  induction t generalizing st cat stk0 hin htgtIn hcat htgtCat with
  | zero =>
    have hal := reaches_align M eS dM pM st cat (by omega) hB hin htgtIn hcat htgtCat
    have hstEq :
        { st with head := { st.head with inPos := st.head.tgtIn, catPos := st.head.tgtCat } } =
        { st with
          head := { st.head with
            mode := 32, inPos := st.head.tgtIn, tgtIn := st.head.tgtIn,
            catPos := st.head.tgtCat, tgtCat := st.head.tgtCat },
          tour := st.tour, query := st.query, pow := st.pow, rip := st.rip } := by
      rcases st with ⟨⟨m, ip, ti, cp, tc⟩, pr, co, tr, bs, q, sr, pw, rp⟩
      dsimp only at hmode; subst hmode; rfl
    exact ⟨cat, st.head.tgtIn, st.head.tgtCat, st.query, st.tour, st.pow, st.rip, htgtIn,
      hlenCat, htgtCat, SameOutsideRegionC.refl cat, rfl, hstk, hstkLen,
      by simpa only [← hstEq] using hal, hstEq ▸ hB.with_head_align⟩
  | succ t ih =>
    cases stk0 with
    | nil =>
      have hfix : (matPowIterStep A p.dPow)^[t + 1] ([], S) = ([], S) := by
        clear ih; induction t with
        | zero => rfl
        | succ n ihn => rw [Function.iterate_succ_apply]; exact ihn
      have hal := reaches_align M eS dM pM st cat (by omega) hB hin htgtIn hcat htgtCat
      have hstEq :
          { st with head := { st.head with inPos := st.head.tgtIn, catPos := st.head.tgtCat } } =
          { st with
            head := { st.head with
              mode := 32, inPos := st.head.tgtIn, tgtIn := st.head.tgtIn,
              catPos := st.head.tgtCat, tgtCat := st.head.tgtCat },
            tour := st.tour, query := st.query, pow := st.pow, rip := st.rip } := by
        rcases st with ⟨⟨m, ip, ti, cp, tc⟩, pr, co, tr, bs, q, sr, pw, rp⟩
        dsimp only at hmode; subst hmode; rfl
      refine ⟨cat, st.head.tgtIn, st.head.tgtCat, st.query, st.tour, st.pow, st.rip, htgtIn,
        hlenCat, htgtCat, SameOutsideRegionC.refl cat, by rw [hfix], by rw [hfix]; exact hstk,
        by rw [hfix]; exact hstkLen, by simpa only [← hstEq] using hal,
        hstEq ▸ hB.with_head_align⟩
    | cons f rest =>
      obtain ⟨cat1, in1, cat1Pos, q1, tr1, pw1, rp1, hin1, hlen1, hcat1, hout1, hmat1,
        hstk1, hlen1Stk, hreach1, hB1⟩ :=
        reaches_matPowStep M eS dM pM hcTot st cat hlenCat hp hmode f rest hlen0 hstk hstkLen
          hoff hsmall hB hin htgtIn hcat htgtCat
      let st1 : KMPSState :=
        { st with
          head := { st.head with
            mode := 32, inPos := in1, tgtIn := in1, catPos := cat1Pos, tgtCat := cat1Pos },
          tour := tr1, query := q1, pow := pw1, rip := rp1 }
      have hslice1 : catSlice cat1 st.comp.actOff p.c = σ :=
        hout1.catSlice_eq hoff (hex_le.trans hcTot)
      have hlen1_le : (matPowIterStep A p.dPow (f :: rest, S)).1.length ≤ p.dPow + 1 :=
        matPowIterStep_stack_le A p.dPow 1 (f :: rest) hlen0 S
      obtain ⟨cat', inP', catP', q', tr', pw', rp', hin', hlen', hcatP', hout2, hmat2,
        hstk2, hlen2Stk, hreach2, hB2⟩ :=
        ih st1 cat1 hlen1 hp rfl _ hlen1_le hstk1 hlen1Stk hoff
          (by dsimp only [st1]; rw [hslice1]; exact hsmall) hB1 hin1 hin1 hcat1 hcat1
      refine ⟨cat', inP', catP', q', tr', pw', rp', hin', hlen', hcatP', hout2.trans hout1,
        ?_, ?_, ?_, hreach1.trans hreach2, hB2⟩
      · rw [Function.iterate_succ_apply]; dsimp only [st1] at hmat2
        rw [hslice1, hmat1] at hmat2; exact hmat2
      · rw [Function.iterate_succ_apply]; dsimp only [st1] at hstk2
        rw [hslice1, hmat1] at hstk2; exact hstk2
      · rw [Function.iterate_succ_apply]; dsimp only [st1] at hlen2Stk
        rw [hslice1, hmat1] at hlen2Stk; exact hlen2Stk

/-- Complete iterative catalytic matrix-powering pass (`mode 32` to `mode 37`/`39`):
adds `signedOne passSign * A ^ (2 ^ dPow)` into matrix register `0`, restores registers `1..2d`,
and preserves all bits outside region `C`. -/
theorem reaches_matPowPass {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot : ℕ}
    (hcTot : kmpsCNeed k (Fintype.card State) dM pM w.length ≤ cTot)
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : st.params = kmpsParams M eS dM pM w) (hmode : st.head.mode = 32)
    (hstk : st.pow.stk = if st.stream.passSign then 10 else 1) (hstkLen : st.pow.stkLen = 1)
    (hoff : st.comp.actOff + (kmpsParams M eS dM pM w).c ≤ (kmpsParams M eS dM pM w).extraBase)
    (hsmall : ((ptmForest M eS w (kmpsParams M eS dM pM w).s (kmpsParams M eS dM pM w).c).treeFinset
      (catSlice cat st.comp.actOff (kmpsParams M eS dM pM w).c)).card <
      (kmpsParams M eS dM pM w).kThr)
    (hB : st.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length))
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let p := kmpsParams M eS dM pM w
    let cNeed := kmpsCNeed k (Fintype.card State) dM pM w.length
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    let σ := catSlice cat st.comp.actOff p.c
    let A : Matrix (Fin (p.kThr + 1)) (Fin (p.kThr + 1)) (ZMod (2 ^ p.bitW)) :=
      (ptmTreeMatrix M eS w p.s p.c σ p.kThr).map Nat.cast
    let S := matRegFile p.extraBase p.kThr p.dPow p.bitW cat
    ∃ (cat' : List Bool) (inP' catP' : ℕ) (q' : KMPSQuery) (tr' : KMPSTour) (pw' : KMPSPow)
      (rp' : KMPSRip) (hin' : inP' < w.length + 2),
      cat'.length = cTot ∧ catP' ≤ cTot ∧
      SameOutsideRegionC p.extraBase cNeed cTot cat' cat ∧
      matRegFile p.extraBase p.kThr p.dPow p.bitW cat' =
        Function.update S (0 : Fin (2 * p.dPow + 1))
          (S 0 + signedOne st.stream.passSign * A ^ p.lPow) ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := if st.stream.passSign then 37 else 39,
            inPos := inP', tgtIn := inP', catPos := catP', tgtCat := catP' },
          tour := tr', query := q', pow := pw', rip := rp' }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' hin' cat') ∧
        st'.Bounded B := by
  intro p cNeed B σ A S
  obtain ⟨_, _, _, _, _, _, _, _, h64, _, _, _, _, _, _, _⟩ := kmpsParams_props M eS dM pM w
  let stk0 : List MatPowFrame := [⟨false, st.stream.passSign, ⟨0, by decide⟩⟩]
  have hstk0 : st.pow.stk = encStack stk0 := by
    rw [hstk]
    cases hps : st.stream.passSign <;>
      simp [stk0, encStack, encodeStackBase, encFrame, hps]
  obtain ⟨cat', inP', catP', q', tr', pw', rp', hin', hlen', hcatP', hout', hmat',
    hstk', _, hreach1, hB1⟩ :=
    reaches_matPowIter M eS dM pM hcTot (matPowIterSteps p.dPow) st cat hlenCat hp hmode
      stk0 (by simp [stk0]) hstk0 hstkLen hoff hsmall hB hin htgtIn hcat htgtCat
  have hspec := matPowIterStep_spec A p.dPow st.stream.passSign S
  rw [hspec] at hmat' hstk'
  let stEnd : KMPSState :=
    { st with
      head := { st.head with
        mode := 32, inPos := inP', tgtIn := inP', catPos := catP', tgtCat := catP' },
      tour := tr', query := q', pow := pw', rip := rp' }
  let stOut : KMPSState :=
    { stEnd with head := { stEnd.head with mode := if st.stream.passSign then 37 else 39 } }
  have hstep32 : (kmpsStepMachine M eS dM pM).macroStep w (kmpsCfg w stEnd hin' cat') =
      kmpsCfg w stOut hin' cat' := by
    rw [macroStep_aligned_mat M eS dM pM hin' (by dsimp only [stEnd]; decide)
      (by dsimp only [stEnd]; decide) rfl rfl, kmpsStepMat_mode32 _ rfl]
    have hstk0' : pw'.stk = 0 := hstk'
    simp only [stEnd, stOut, hstk0', ↓reduceIte, Bool.false_eq_true, kmpsCfg, moveInputPos_stay,
      StepDir.toInt, add_zero]
  have hmodeB : (if st.stream.passSign then 37 else 39) ≤ B := by
    cases st.stream.passSign <;> (simp only [↓reduceIte, Bool.false_eq_true]; dsimp only [B]; omega)
  exact ⟨cat', inP', catP', q', tr', pw', rp', hin', hlen', hcatP', hout',
    by dsimp only [p] at hmat' ⊢; rw [kmpsParams_lPow_eq]; exact hmat',
    hreach1.trans (KMPSReaches.kmpsSingle hstep32 hB1 hcatP' hcatP'),
    hB1.with_head_mode hmodeB⟩

end Cslib.Complexity.CatalyticStep
