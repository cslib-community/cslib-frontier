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
# Macro-step reachability for the KMPS startup, bit-slice, Euler-tour, and oracle phases

Establishes compositional `CatalyticStepMachine.macroStep` reachability (`KMPSReaches`) for the
first four phases of `kmpsStepMachine` (modes `0..24`):

- **Global head alignment** (`reaches_align`) and **startup parameter computation**
  (`reaches_init`, modes `0..4`).
- **Bit-slice catalytic reads/writes** (`reaches_readBits`, `reaches_writeBits`, modes `14..17`).
- **Global reversible Euler-tour step and bounded loops** (`reaches_tourStep`, `reaches_tourWalkN`,
  `reaches_sizeTest`, `reaches_findRank`, `reaches_unwindBounded`, modes `5..13`).
- **On-the-fly bounded-unwind matrix entry oracle** (`reaches_queryEntry`, modes `18..24`),
  computing `ptmTreeMatrix M eS w s c σ K u v` while restoring the active catalytic slice
  bit-for-bit.

Consumed directly by `CompressOrCompute.lean` to assemble the `ZMod (2 ^ m)` transparent matrix
powering, streaming threshold evaluation, compress-or-compute loop, and catalytic class collapses.
-/

public section

namespace Cslib.Complexity.CatalyticStep

private theorem tourCode_eq_proj {W c : ℕ} (x : LocalCatForest.Vertex W c × Bool) :
    LocalCatForest.tourCode x = x.1.1 := rfl

private theorem tourTape_eq_proj {W c : ℕ} (x : LocalCatForest.Vertex W c × Bool) :
    LocalCatForest.tourTape x = x.1.2 := rfl

private theorem ptmFlatNext_eq_proj (r : Bool × ℕ × Bool) : ptmFlatNext r = r.2.1 := rfl

private theorem ptmFlatFlip_eq_proj (r : Bool × ℕ × Bool) : ptmFlatFlip r = r.2.2 := rfl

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
  · dsimp only [valOf]; omega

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

theorem KMPSReaches.kmpsSingle {st st' : KMPSState} {hin : st.head.inPos < w.length + 2}
    {hin' : st'.head.inPos < w.length + 2} {cat cat' : List Bool}
    (hstep : (kmpsStepMachine M eS dM pM).macroStep w (kmpsCfg w st hin cat) =
      kmpsCfg w st' hin' cat')
    (hB : st.Bounded B) (hc₁ : st.head.catPos ≤ cTot) (hc₂ : st'.head.catPos ≤ cTot) :
    KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' hin' cat') :=
  KMPSReaches.single hstep rfl rfl hB (Int.natCast_nonneg _) (Int.ofNat_le.mpr hc₁)
    (Int.natCast_nonneg _) (Int.ofNat_le.mpr hc₂)

theorem kmpsCfg_ext {st₁ st₂ : KMPSState} {hin₁ : st₁.head.inPos < w.length + 2}
    {hin₂ : st₂.head.inPos < w.length + 2} {cat₁ cat₂ : List Bool}
    (hs : st₁ = st₂) (hc : cat₁ = cat₂) :
    kmpsCfg w st₁ hin₁ cat₁ = kmpsCfg w st₂ hin₂ cat₂ := by
  subst hs
  subst hc
  rfl

theorem moveInputPos_stay {n : ℕ} (p : Fin (n + 2)) :
    moveInputPos p StepDir.stay.toSign = p := by
  apply Fin.ext
  simp [moveInputPos, StepDir.toSign, p.isLt]

theorem moveInputPos_right {n p : ℕ} (hp : p + 1 < n + 2) :
    moveInputPos ⟨p, by omega⟩ StepDir.right.toSign = ⟨p + 1, hp⟩ := by
  apply Fin.ext
  have hcast : ((p : ℤ) + 1).toNat = p + 1 := by omega
  simp [moveInputPos, StepDir.toSign, hcast, hp]

theorem moveInputPos_left {n p : ℕ} (hpos : 0 < p) (hp : p < n + 2) :
    moveInputPos ⟨p, hp⟩ StepDir.left.toSign = ⟨p - 1, by omega⟩ := by
  apply Fin.ext
  have hcast : ((p : ℤ) + (-1 : ℤ)).toNat = p - 1 := by omega
  simp [moveInputPos, StepDir.toSign, SignType.cast, hcast, show p - 1 < n + 2 by omega]

theorem inputSymAt_eq_nat (w : List Bool) (p : Fin (w.length + 2)) :
    inputSymAt w p = inputSymAtNat w p.val := by
  unfold inputSymAt inputSymAtNat
  by_cases h : 1 ≤ p.val ∧ p.val ≤ w.length
  · have h0 : p.val ≠ 0 := by omega
    have h1 : p.val ≠ w.length + 1 := by omega
    simp only [h, and_self, ↓reduceDIte, h0, h1, ↓reduceIte,
      List.getElem?_eq_getElem (show p.val - 1 < w.length by omega)]
  · rw [dite_eq_right h]
    by_cases h0 : p.val = 0
    · simp only [h0, ↓reduceIte]
    · have h1 : p.val = w.length + 1 := by have := p.isLt; omega
      rw [ite_eq_right h0, ite_eq_left h1]

theorem catalyticTape_at_nat {cat : List Bool} {j : ℕ} (hj : j < cat.length) :
    catalyticTape cat (j : ℤ) = some (cat.getD j false) := by
  simp [catalyticTape, List.getD_eq_getElem?_getD, hj]

theorem flipCell_catalyticTape_ite (cat : List Bool) (j : ℕ) (fl : Bool) :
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
    · subst h; simp
    · simp [h]

theorem catSlice_flipBitList_inside {cat : List Bool} {off c : ℕ} {j : Fin c}
    (hbound : off + c ≤ cat.length) :
    catSlice (flipBitList cat (off + j.val)) off c =
      flipBitAt (catSlice cat off c) (some j) := by
  funext i
  simp only [catSlice, getD_flipBitList (show off + j.val < cat.length by omega)]
  by_cases hi : i = j
  · subst hi; simp only [↓reduceIte, flipBitAt_apply_eq]; rfl
  · have hne : off + i.val ≠ off + j.val := fun h => hi (Fin.ext (by omega))
    simp only [hne, ↓reduceIte, flipBitAt_apply_ne _ hi]; rfl

theorem catSlice_flipBitList_outside {cat : List Bool} {off c idx : ℕ}
    (hidx : idx < cat.length) (hout : idx < off ∨ off + c ≤ idx) :
    catSlice (flipBitList cat idx) off c = catSlice cat off c := by
  funext i
  have hne : off + i.val ≠ idx := by omega
  simp only [catSlice, getD_flipBitList hidx, hne, ↓reduceIte]

theorem list_eq_of_length_and_getD {l₁ l₂ : List Bool} (hlen : l₁.length = l₂.length)
    (hget : ∀ j < l₁.length, l₁.getD j false = l₂.getD j false) : l₁ = l₂ := by
  refine List.ext_getElem hlen fun i hi₁ hi₂ => ?_
  have h := hget i hi₁
  simpa [List.getD_eq_getElem?_getD, hi₁, hi₂] using h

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
            rw [← pow_succ', ← pow_add]; congr 1; omega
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
          rw [hdiv]; rfl
      · have hgt : len + 1 ≤ i := by omega
        simp only [show ¬i < len + 1 by omega, ↓reduceIte]
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (readBitsVal_lt cat off (len + 1))
          (Nat.pow_le_pow_right (by decide) hgt))

end ReachHelpers

/-! ### Projection-free `KMPSState.Bounded` update helpers and `kmpsParams` inequalities -/

theorem KMPSState.Bounded.with_head {st : KMPSState} {B m ip ti cp tc : ℕ} (h : st.Bounded B)
    (h1 : m ≤ B) (h2 : ip ≤ B) (h3 : ti ≤ B) (h4 : cp ≤ B) (h5 : tc ≤ B) :
    ({ st with head := ⟨m, ip, ti, cp, tc⟩ } : KMPSState).Bounded B := by
  rcases h with ⟨_, _, _, _, _, rest⟩
  exact ⟨h1, h2, h3, h4, h5, rest⟩

theorem KMPSState.Bounded.with_head_at {st : KMPSState} {B : ℕ} (h : st.Bounded B)
    (m ip ti cp tc : ℕ) (h1 : m ≤ B) (h2 : ip ≤ B) (h3 : ti ≤ B) (h4 : cp ≤ B) (h5 : tc ≤ B) :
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
    1 ≤ p.b ∧ 4 ≤ p.kThr ∧ p.wCard + 1 ≤ 2 ^ p.b ∧ 2 * (p.wCard + 1) ≤ 2 ^ p.b ∧
    2 ^ p.b ≤ p.kThr ∧ p.c + p.b ≤ p.mSteps * p.b ∧
    p.extraBase + (2 * p.dPow + 1) * (p.kThr + 1) ^ 2 * p.bitW = cNeed ∧
    cNeed ≤ B ∧ 64 ≤ B ∧ 37 ^ (p.dPow + 1) ≤ B ∧ p.pow3 ≤ B ∧
    p.n + 2 ≤ p.wCard ∧ 2 * p.s + 1 ≤ p.pow3 ∧
    2 * p.kThr ≤ cNeed ∧ 2 * p.bitW ≤ cNeed ∧ p.initCode < p.wCard := by
  intro p cNeed B
  have hb1 : 1 ≤ p.b := by dsimp only [p, kmpsParams]; omega
  have hclog : p.wCard + 1 ≤ 2 ^ Nat.clog 2 (p.wCard + 1) := Nat.le_pow_clog (by decide) _
  have h2b : 2 * (p.wCard + 1) ≤ 2 ^ p.b := by
    have : 2 ^ p.b = 2 * 2 ^ Nat.clog 2 (p.wCard + 1) := by
      dsimp only [p, kmpsParams]; rw [pow_succ, mul_comm]
    omega
  have h2b_ge2 : 2 ≤ 2 ^ p.b := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) hb1
  have hkThr_eq : p.kThr = (2 ^ p.b) ^ 2 := by
    dsimp only [p, kmpsParams]; rw [← pow_mul, mul_comm _ 2]
  have hkThr4 : 4 ≤ p.kThr := by nlinarith
  have h2b_le_k : 2 ^ p.b ≤ p.kThr := by nlinarith
  have hmb : p.c + p.b ≤ p.mSteps * p.b := by
    have hdm := Nat.div_add_mod p.c p.b
    have hlt := Nat.mod_lt p.c (by omega : 0 < p.b)
    have : p.mSteps * p.b = p.b * (p.c / p.b) + 2 * p.b := by
      dsimp only [p, kmpsParams]; ring
    omega
  have hcNeed_eq : p.extraBase + (2 * p.dPow + 1) * (p.kThr + 1) ^ 2 * p.bitW = cNeed := rfl
  have hB_def : B = cNeed + 37 ^ (p.dPow + 1) + p.pow3 + 64 := rfl
  have hcNeed_le_B : cNeed ≤ B := by
    rw [hB_def]
    exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have h64 : 64 ≤ B := by rw [hB_def]; exact Nat.le_add_left _ _
  have h37 : 37 ^ (p.dPow + 1) ≤ B := by
    rw [hB_def]
    exact (Nat.le_add_left _ cNeed).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have hp3B : p.pow3 ≤ B := by
    rw [hB_def]; exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ 64)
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
      rw [hW]; exact Nat.le_mul_of_pos_right _ htbk_pos
    exact h1.trans (h2.trans h3)
  have hbitW_ge : 2 ≤ p.bitW := by
    dsimp only [p, kmpsParams, ptmBitWidth]; exact Nat.le_add_left 2 _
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
    exact packW_lt (Nat.succ_lt_succ (eS M.initial).isLt) (by decide) (by omega) (by omega)
      (packTuple_lt (cleanTapeBase_pos _) fun _ =>
        packCleanTape_lt (by omega) (Nat.pow_pos (by decide : 0 < 3)))
  exact ⟨hb1, hkThr4, by omega, h2b, h2b_le_k, hmb, hcNeed_eq, hcNeed_le_B, h64, h37, hp3B,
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
  obtain ⟨_, _, _, h2W, h2bk, _, _, hcNeed_B, h64, _, _, hn2W, _, h2kC, _, _⟩ :=
    kmpsParams_props M eS dM pM w
  have hpn : p.n = w.length := rfl
  dsimp only [p, B] at hpn h2W h2bk hcNeed_B h64 hn2W h2kC ⊢
  omega

/-! ### Phase 1: Global physical head alignment (`reaches_align`) -/

private theorem reaches_align_in {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {B cTot : ℕ}
    (st : KMPSState) (cat : List Bool)
    (hmode : st.head.mode ≠ 0) (hB : st.Bounded B)
    (hin : st.head.inPos < w.length + 2) (htgt : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) :
    KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat)
      (kmpsCfg w { st with head := { st.head with inPos := st.head.tgtIn } } htgt cat) := by
  set d := st.head.inPos - st.head.tgtIn + (st.head.tgtIn - st.head.inPos)
  induction hd : d generalizing st hin with
  | zero =>
    have heq : st.head.inPos = st.head.tgtIn := by omega
    have hst : st = { st with head := { st.head with inPos := st.head.tgtIn } } := by
      rcases st with ⟨⟨m, ip, ti, cp, tc⟩, p, co, tr, bs, q, sr, pw, rp⟩
      dsimp only at heq; subst heq; rfl
    rw [kmpsCfg_ext hst rfl]
    exact KMPSReaches.refl (Int.natCast_nonneg _) (Int.ofNat_le.mpr hcat)
  | succ m ih =>
    obtain ⟨hmB, hiB, htiB, hcB, htcB⟩ := hB.head_le
    by_cases hlt : st.head.inPos < st.head.tgtIn
    · let st' : KMPSState := { st with head := { st.head with inPos := st.head.inPos + 1 } }
      have hin' : st'.head.inPos < w.length + 2 := by dsimp only [st']; omega
      have hstep : (kmpsStepMachine M eS dM pM).macroStep w (kmpsCfg w st hin cat) =
          kmpsCfg w st' hin' cat := by
        simp [CatalyticStepMachine.macroStep, kmpsStepMachine, kmpsStep, kmpsCfg, st',
          hmode, hlt, moveInputPos_right hin', StepDir.toInt]
      have hB' : st'.Bounded B := hB.with_head hmB (by omega) htiB hcB htcB
      exact (KMPSReaches.kmpsSingle hstep hB hcat hcat).trans
        (ih st' hmode hB' hin' htgt hcat (by dsimp only [st']; omega))
    · have hgt : st.head.tgtIn < st.head.inPos := by omega
      let st' : KMPSState := { st with head := { st.head with inPos := st.head.inPos - 1 } }
      have hin' : st'.head.inPos < w.length + 2 := by dsimp only [st']; omega
      have hstep : (kmpsStepMachine M eS dM pM).macroStep w (kmpsCfg w st hin cat) =
          kmpsCfg w st' hin' cat := by
        simp [CatalyticStepMachine.macroStep, kmpsStepMachine, kmpsStep, kmpsCfg, st',
          hmode, hlt, hgt, moveInputPos_left (show 0 < st.head.inPos by omega) hin, StepDir.toInt]
      have hB' : st'.Bounded B := hB.with_head hmB (by omega) htiB hcB htcB
      exact (KMPSReaches.kmpsSingle hstep hB hcat hcat).trans
        (ih st' hmode hB' hin' htgt hcat (by dsimp only [st']; omega))

private theorem reaches_align_cat {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {B cTot : ℕ}
    (st : KMPSState) (cat : List Bool)
    (hmode : st.head.mode ≠ 0) (hinEq : st.head.inPos = st.head.tgtIn) (hB : st.Bounded B)
    (hin : st.head.inPos < w.length + 2) (hcat : st.head.catPos ≤ cTot)
    (htgt : st.head.tgtCat ≤ cTot) :
    KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat)
      (kmpsCfg w { st with head := { st.head with catPos := st.head.tgtCat } } hin cat) := by
  set d := st.head.catPos - st.head.tgtCat + (st.head.tgtCat - st.head.catPos)
  induction hd : d generalizing st with
  | zero =>
    have heq : st.head.catPos = st.head.tgtCat := by omega
    have hst : st = { st with head := { st.head with catPos := st.head.tgtCat } } := by
      rcases st with ⟨⟨m, ip, ti, cp, tc⟩, p, co, tr, bs, q, sr, pw, rp⟩
      dsimp only at heq; subst heq; rfl
    rw [kmpsCfg_ext hst rfl]
    exact KMPSReaches.refl (Int.natCast_nonneg _) (Int.ofNat_le.mpr htgt)
  | succ m ih =>
    obtain ⟨hmB, hiB, htiB, hcB, htcB⟩ := hB.head_le
    by_cases hlt : st.head.catPos < st.head.tgtCat
    · let st' : KMPSState := { st with head := { st.head with catPos := st.head.catPos + 1 } }
      have hcat' : st'.head.catPos ≤ cTot := by dsimp only [st']; omega
      have hstep : (kmpsStepMachine M eS dM pM).macroStep w (kmpsCfg w st hin cat) =
          kmpsCfg w st' hin cat := by
        simp [CatalyticStepMachine.macroStep, kmpsStepMachine, kmpsStep, kmpsCfg, st',
          hmode, hinEq, hlt, moveInputPos_stay, StepDir.toInt]
      have hB' : st'.Bounded B := hB.with_head hmB hiB htiB (by omega) htcB
      exact (KMPSReaches.kmpsSingle hstep hB hcat hcat').trans
        (ih st' hmode hinEq hB' hin hcat' htgt (by dsimp only [st']; omega))
    · have hgt : st.head.tgtCat < st.head.catPos := by omega
      let st' : KMPSState := { st with head := { st.head with catPos := st.head.catPos - 1 } }
      have hcat' : st'.head.catPos ≤ cTot := by dsimp only [st']; omega
      have hsub : (st.head.catPos : ℤ) + (-1 : ℤ) = ((st.head.catPos - 1 : ℕ) : ℤ) := by omega
      have hstep : (kmpsStepMachine M eS dM pM).macroStep w (kmpsCfg w st hin cat) =
          kmpsCfg w st' hin cat := by
        simp [CatalyticStepMachine.macroStep, kmpsStepMachine, kmpsStep, kmpsCfg, st',
          hmode, hinEq, hlt, hgt, moveInputPos_stay, StepDir.toInt, hsub]
      have hB' : st'.Bounded B := hB.with_head hmB hiB htiB (by omega) htcB
      exact (KMPSReaches.kmpsSingle hstep hB hcat hcat').trans
        (ih st' hmode hinEq hB' hin hcat' htgt (by dsimp only [st']; omega))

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
  obtain ⟨hmB, _, htiB, hcB, htcB⟩ := hB.head_le
  have h1 := reaches_align_in M eS dM pM st cat hmode hB hin htgtIn hcat
  have hB1 : ({ st with head := { st.head with inPos := st.head.tgtIn } } : KMPSState).Bounded B :=
    hB.with_head hmB htiB htiB hcB htcB
  exact h1.trans (reaches_align_cat M eS dM pM
    { st with head := { st.head with inPos := st.head.tgtIn } } cat hmode rfl hB1 htgtIn hcat
    htgtCat)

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
        simp only [KMPSState.Bounded, stR, kmpsInitState]; omega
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
  have hstep : (kmpsStepMachine M eS dM pM).macroStep w
      (kmpsCfg w stEnd (by dsimp only [stEnd]; omega) cat) =
      kmpsCfg w stOut (by dsimp only [stOut]; omega) cat := by
    simp [CatalyticStepMachine.macroStep, kmpsStepMachine, kmpsStep, kmpsStepInit, kmpsCfg,
      kmpsInitState, stEnd, stOut, hsym, moveInputPos_stay, StepDir.toInt]
  have hBE : stEnd.Bounded B := by
    simp only [KMPSState.Bounded, stEnd, kmpsInitState]; omega
  exact (hloop w.length le_rfl).trans
    (KMPSReaches.kmpsSingle hstep hBE (Nat.zero_le _) (Nat.zero_le _))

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
  obtain ⟨_, _, hW2b, _, h2bk, _, hcNeed_eq, hcNeed_B, h64, _, _, hn2W, _, h2kC, _, _⟩ :=
    kmpsParams_props M eS dM pM w
  change _ ≤ p.b at *
  have hcB : p.c ≤ B := by
    have : p.c ≤ p.extraBase := Nat.le_add_right _ _
    dsimp only [p, B] at *; omega
  have hnB : p.n + 2 ≤ B := by dsimp only [p, B] at *; omega
  have hloop : ∀ r ≤ Nat.log2 p.n,
      let stR : KMPSState := { st1 with params := { st1.params with s := r, pow3 := 2 ^ r } }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st1 (by dsimp only [st1]; omega) cat)
        (kmpsCfg w stR (by dsimp only [stR, st1]; omega) cat) := by
    intro r
    induction r with
    | zero =>
      intro _
      exact KMPSReaches.refl (Int.natCast_nonneg 0) (Int.ofNat_le.mpr (Nat.zero_le cTot))
    | succ r ih =>
      intro hr
      let stR : KMPSState := { st1 with params := { st1.params with s := r, pow3 := 2 ^ r } }
      let stR' : KMPSState :=
        { st1 with params := { st1.params with s := r + 1, pow3 := 2 ^ (r + 1) } }
      have hpos : p.n ≠ 0 := by intro h0; rw [h0, Nat.log2_zero] at hr; omega
      have hle : 2 * 2 ^ r ≤ p.n := by
        rw [mul_comm, ← pow_succ]
        exact (Nat.pow_le_pow_right (by decide : 0 < 2) hr).trans (Nat.log2_self_le hpos)
      have hstep : (kmpsStepMachine M eS dM pM).macroStep w
          (kmpsCfg w stR (by dsimp only [stR, st1]; omega) cat) =
          kmpsCfg w stR' (by dsimp only [stR', st1]; omega) cat := by
        simp [CatalyticStepMachine.macroStep, kmpsStepMachine, kmpsStep, kmpsStepInit, kmpsCfg,
          kmpsInitState, st1, stR, stR', hle, pow_succ, mul_comm, moveInputPos_stay, StepDir.toInt]
      have hBR : stR.Bounded B := by
        have hr_le : r ≤ p.n := (Nat.le_of_lt hr).trans (Nat.log2_le_self p.n)
        have h2r_le : 2 ^ r ≤ p.n := by omega
        simp only [KMPSState.Bounded, stR, st1, kmpsInitState]; dsimp only [B] at *; omega
      exact (ih (by omega)).trans (KMPSReaches.kmpsSingle hstep hBR (Nat.zero_le _) (Nat.zero_le _))
  let stEnd : KMPSState :=
    { st1 with params := { st1.params with s := Nat.log2 p.n, pow3 := 2 ^ Nat.log2 p.n } }
  have hnotle : ¬ 2 * 2 ^ Nat.log2 p.n ≤ p.n := by
    have := Nat.lt_log2_self (n := p.n)
    rw [pow_succ, mul_comm] at this
    omega
  have h12 : (kmpsStepMachine M eS dM pM).macroStep w
      (kmpsCfg w stEnd (by dsimp only [stEnd, st1]; omega) cat) =
      kmpsCfg w st2 (by dsimp only [st2, st1]; omega) cat := by
    simp only [CatalyticStepMachine.macroStep, kmpsStepMachine, kmpsStep, kmpsStepInit, kmpsCfg,
      kmpsInitState, st1, stEnd, st2, hnotle, ↓reduceIte, StepDir.toInt]
    simp [p, kmpsParams, moveInputPos_stay]
  have hBEnd : stEnd.Bounded B := by
    have h1 : Nat.log2 p.n ≤ p.n := Nat.log2_le_self p.n
    have h2 : 2 ^ Nat.log2 p.n ≤ p.n + 1 := by
      rcases Nat.eq_zero_or_pos p.n with h0 | hpos
      · rw [h0]; decide
      · exact (Nat.log2_self_le hpos.ne').trans (by omega)
    simp only [KMPSState.Bounded, stEnd, st1, kmpsInitState]; dsimp only [B] at *; omega
  exact (hloop (Nat.log2 p.n) le_rfl).trans
    (KMPSReaches.kmpsSingle h12 hBEnd (Nat.zero_le _) (Nat.zero_le _))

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
  obtain ⟨_, _, hW2b, _, h2bk, _, hcNeed_eq, hcNeed_B, h64, _, hp3B, hn2W, h2sp3,
    h2kC, _, _⟩ := kmpsParams_props M eS dM pM w
  have hcB : p.c ≤ B := by
    have : p.c ≤ p.extraBase := Nat.le_add_right _ _
    dsimp only [p, B] at *; omega
  have hp3B' : p.pow3 ≤ B := hp3B
  have h2sp3' : 2 * p.s + 1 ≤ p.pow3 := h2sp3
  have hnB : p.n + 2 ≤ B := by dsimp only [p, B] at *; omega
  have hloop : ∀ r ≤ 2 * p.s + 1,
      let stR : KMPSState :=
        { st2 with
          params := { st2.params with pow3 := 3 ^ r },
          tour := { kmpsInitState.tour with steps := r } }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st2 (by dsimp only [st2]; omega) cat)
        (kmpsCfg w stR (by dsimp only [stR, st2]; omega) cat) := by
    intro r
    induction r with
    | zero =>
      intro _
      exact KMPSReaches.refl (Int.natCast_nonneg 0) (Int.ofNat_le.mpr (Nat.zero_le cTot))
    | succ r ih =>
      intro hr
      let stR : KMPSState :=
        { st2 with
          params := { st2.params with pow3 := 3 ^ r },
          tour := { kmpsInitState.tour with steps := r } }
      let stR' : KMPSState :=
        { st2 with
          params := { st2.params with pow3 := 3 ^ (r + 1) },
          tour := { kmpsInitState.tour with steps := r + 1 } }
      have hlt : r < 2 * p.s + 1 := by omega
      have hstep : (kmpsStepMachine M eS dM pM).macroStep w
          (kmpsCfg w stR (by dsimp only [stR, st2]; omega) cat) =
          kmpsCfg w stR' (by dsimp only [stR', st2]; omega) cat := by
        simp [CatalyticStepMachine.macroStep, kmpsStepMachine, kmpsStep, kmpsStepInit, kmpsCfg,
          kmpsInitState, st2, stR, stR', hlt, pow_succ, mul_comm, moveInputPos_stay, StepDir.toInt]
      have hBR : stR.Bounded B := by
        have hp3r : 3 ^ r ≤ p.pow3 :=
          Nat.pow_le_pow_right (by decide) (show r ≤ 2 * p.s + 1 by omega)
        simp only [KMPSState.Bounded, stR, st2, kmpsInitState]; dsimp only [B] at *; omega
      exact (ih (by omega)).trans (KMPSReaches.kmpsSingle hstep hBR (Nat.zero_le _) (Nat.zero_le _))
  let stEnd : KMPSState :=
    { st2 with
      params := { st2.params with pow3 := 3 ^ (2 * p.s + 1) },
      tour := { kmpsInitState.tour with steps := 2 * p.s + 1 } }
  have h23 : (kmpsStepMachine M eS dM pM).macroStep w
      (kmpsCfg w stEnd (by dsimp only [stEnd, st2]; omega) cat) =
      kmpsCfg w st3 (by dsimp only [st3]; omega) cat := by
    simp [CatalyticStepMachine.macroStep, kmpsStepMachine, kmpsStep, kmpsStepInit, kmpsCfg,
      kmpsInitState, st2, stEnd, st3, moveInputPos_stay, StepDir.toInt, p, kmpsParams,
      pow3Window, cleanTapeBase, ptmWCard, initCleanCode]
  have hBEnd : stEnd.Bounded B := by
    have : 3 ^ (2 * p.s + 1) = p.pow3 := rfl
    simp only [KMPSState.Bounded, stEnd, st2, kmpsInitState]; dsimp only [B] at *; omega
  exact (hloop (2 * p.s + 1) le_rfl).trans
    (KMPSReaches.kmpsSingle h23 hBEnd (Nat.zero_le _) (Nat.zero_le _))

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
  obtain ⟨hb1, _, hW2b, _, h2bk, _, hcNeed_eq, hcNeed_B, h64, _, hp3B, hn2W, h2sp3,
    h2kC, _, hinit⟩ := kmpsParams_props M eS dM pM w
  have hcB : p.c ≤ B := by
    have : p.c ≤ p.extraBase := Nat.le_add_right _ _
    dsimp only [p, B] at *; omega
  have h2bB : 2 ^ p.b ≤ B := by dsimp only [p, B] at *; omega
  have hWB : p.wCard ≤ B := by dsimp only [p, B] at *; omega
  have hnB : p.n + 2 ≤ B := by dsimp only [p, B] at *; omega
  have hp3B' : p.pow3 ≤ B := hp3B
  have h2sp3' : 2 * p.s + 1 ≤ p.pow3 := h2sp3
  have hinit' : p.initCode < p.wCard := hinit
  have hbB : p.b ≤ B := (Nat.lt_two_pow_self (n := p.b)).le.trans h2bB
  set clogW := Nat.clog 2 (p.wCard + 1)
  have hloop : ∀ r ≤ clogW,
      let stR : KMPSState := { st3 with params := { st3.params with b := r + 1, kThr := 2 ^ r } }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st3 (by dsimp only [st3]; omega) cat)
        (kmpsCfg w stR (by dsimp only [stR, st3]; omega) cat) := by
    intro r
    induction r with
    | zero =>
      intro _
      exact KMPSReaches.refl (Int.natCast_nonneg 0) (Int.ofNat_le.mpr (Nat.zero_le cTot))
    | succ r ih =>
      intro hr
      let stR : KMPSState := { st3 with params := { st3.params with b := r + 1, kThr := 2 ^ r } }
      let stR' : KMPSState :=
        { st3 with params := { st3.params with b := r + 2, kThr := 2 ^ (r + 1) } }
      have hlt : 2 ^ r < p.wCard + 1 := by
        by_contra hge
        have : clogW ≤ r := (Nat.clog_le_iff_le_pow (by decide)).mpr (by omega)
        omega
      have hstep : (kmpsStepMachine M eS dM pM).macroStep w
          (kmpsCfg w stR (by dsimp only [stR, st3]; omega) cat) =
          kmpsCfg w stR' (by dsimp only [stR', st3]; omega) cat := by
        simp [CatalyticStepMachine.macroStep, kmpsStepMachine, kmpsStep, kmpsStepInit, kmpsCfg,
          kmpsInitState, st3, stR, stR', hlt, pow_succ, mul_comm, moveInputPos_stay, StepDir.toInt]
      have hBR : stR.Bounded B := by
        have hrb : r + 1 ≤ p.b := by dsimp only [p, kmpsParams, clogW] at hr ⊢; omega
        have h2r : 2 ^ r ≤ p.wCard := by omega
        simp only [KMPSState.Bounded, stR, st3, kmpsInitState]; dsimp only [B] at *; omega
      exact (ih (by omega)).trans (KMPSReaches.kmpsSingle hstep hBR (Nat.zero_le _) (Nat.zero_le _))
  let stEnd : KMPSState :=
    { st3 with params := { st3.params with b := clogW + 1, kThr := 2 ^ clogW } }
  have hge3 : ¬ 2 ^ clogW < p.wCard + 1 := not_lt.mpr (Nat.le_pow_clog (by decide) _)
  have hkt_eq : (2 * 2 ^ clogW) * (2 * 2 ^ clogW) = p.kThr := by
    have h1 : 2 * 2 ^ clogW = 2 ^ p.b := by
      dsimp only [p, kmpsParams, clogW]; rw [pow_succ, mul_comm]
    rw [h1, ← sq, ← pow_mul, mul_comm p.b 2]; rfl
  have h34 : (kmpsStepMachine M eS dM pM).macroStep w
      (kmpsCfg w stEnd (by dsimp only [stEnd, st3]; omega) cat) =
      kmpsCfg w st4 (by dsimp only [st4, st3]; omega) cat := by
    have hb_eq : clogW + 1 = p.b := rfl
    simp only [CatalyticStepMachine.macroStep, kmpsStepMachine, kmpsStep, kmpsStepInit, kmpsCfg,
      kmpsInitState, st3, stEnd, st4, hge3, ↓reduceIte, hkt_eq, hb_eq, StepDir.toInt]
    simp [p, kmpsParams, moveInputPos_stay]
  have hBEnd : stEnd.Bounded B := by
    have h2c : 2 ^ clogW ≤ 2 ^ p.b :=
      Nat.pow_le_pow_right (by decide) (by dsimp only [p, kmpsParams, clogW]; omega)
    have : clogW + 1 = p.b := rfl
    simp only [KMPSState.Bounded, stEnd, st3, kmpsInitState]; dsimp only [B] at *; omega
  exact (hloop clogW le_rfl).trans
    (KMPSReaches.kmpsSingle h34 hBEnd (Nat.zero_le _) (Nat.zero_le _))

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
  obtain ⟨hb1, _, hW2b, _, h2bk, _, hcNeed_eq, hcNeed_B, h64, _, hp3B, hn2W, h2sp3,
    h2kC, h2bwC, hinit⟩ := kmpsParams_props M eS dM pM w
  have hcB : p.c ≤ B := by
    have : p.c ≤ p.extraBase := Nat.le_add_right _ _
    dsimp only [p, B] at *; omega
  have hexB : p.extraBase ≤ B := by dsimp only [p, B] at *; omega
  have hkB : p.kThr ≤ B := by dsimp only [p, B] at *; omega
  have h2bB : 2 ^ p.b ≤ B := by dsimp only [p, B] at *; omega
  have hWB : p.wCard ≤ B := by dsimp only [p, B] at *; omega
  have hnB : p.n + 2 ≤ B := by dsimp only [p, B] at *; omega
  have hp3B' : p.pow3 ≤ B := hp3B
  have h2sp3' : 2 * p.s + 1 ≤ p.pow3 := h2sp3
  have hinit' : p.initCode < p.wCard := hinit
  have hmB : p.mSteps ≤ B := by
    have h1 : p.mSteps ≤ p.mSteps * p.b := Nat.le_mul_of_pos_right _ hb1
    have h2 : p.mSteps * p.b ≤ p.extraBase := Nat.le_add_left _ _
    omega
  have hbB : p.b ≤ B := (Nat.lt_two_pow_self (n := p.b)).le.trans h2bB
  have hlB : p.lPow ≤ B := by
    have h1 : p.lPow ≤ p.bitW := by
      dsimp only [p, kmpsParams, ptmBitWidth]
      exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ 2)
    have h2 : p.bitW ≤ B := by dsimp only [p, B] at *; omega
    omega
  have hdB : p.dPow ≤ B := (Nat.lt_two_pow_self (n := p.dPow)).le.trans hlB
  have hloop : ∀ r ≤ p.dPow,
      let stR : KMPSState := { st4 with params := { st4.params with dPow := r, lPow := 2 ^ r } }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st4 (by dsimp only [st4]; omega) cat)
        (kmpsCfg w stR (by dsimp only [stR, st4]; omega) cat) := by
    intro r
    induction r with
    | zero =>
      intro _
      exact KMPSReaches.refl (Int.natCast_nonneg 0) (Int.ofNat_le.mpr (Nat.zero_le cTot))
    | succ r ih =>
      intro hr
      let stR : KMPSState := { st4 with params := { st4.params with dPow := r, lPow := 2 ^ r } }
      let stR' : KMPSState :=
        { st4 with params := { st4.params with dPow := r + 1, lPow := 2 ^ (r + 1) } }
      have hlt : 2 ^ r < p.kThr + 1 := by
        by_contra hge
        have : p.dPow ≤ r :=
          (Nat.clog_le_iff_le_pow (by decide)).mpr (show p.kThr + 1 ≤ 2 ^ r by omega)
        omega
      have hstep : (kmpsStepMachine M eS dM pM).macroStep w
          (kmpsCfg w stR (by dsimp only [stR, st4]; omega) cat) =
          kmpsCfg w stR' (by dsimp only [stR', st4]; omega) cat := by
        simp [CatalyticStepMachine.macroStep, kmpsStepMachine, kmpsStep, kmpsStepInit, kmpsCfg,
          kmpsInitState, st4, stR, stR', hlt, pow_succ, mul_comm, moveInputPos_stay, StepDir.toInt]
      have hBR : stR.Bounded B := by
        have : 2 ^ r ≤ p.lPow := by
          dsimp only [p, kmpsParams]
          exact Nat.pow_le_pow_right (by decide) (by dsimp only [p, kmpsParams] at hr; omega)
        simp only [KMPSState.Bounded, stR, st4, kmpsInitState]; dsimp only [B] at *; omega
      exact (ih (by omega)).trans (KMPSReaches.kmpsSingle hstep hBR (Nat.zero_le _) (Nat.zero_le _))
  let stEnd : KMPSState :=
    { st4 with params := { st4.params with dPow := p.dPow, lPow := p.lPow } }
  have hge4 : ¬ p.lPow < p.kThr + 1 := not_lt.mpr (Nat.le_pow_clog (by decide) _)
  have h440 : (kmpsStepMachine M eS dM pM).macroStep w
      (kmpsCfg w stEnd (by dsimp only [stEnd, st4]; omega) cat) =
      kmpsCfg w st40 (by dsimp only [st40]; omega) cat := by
    simp only [CatalyticStepMachine.macroStep, kmpsStepMachine, kmpsStep, kmpsStepInit, kmpsCfg,
      kmpsInitState, st4, stEnd, st40, hge4, ↓reduceIte, StepDir.toInt]
    simp [p, kmpsParams, ptmBitWidth, moveInputPos_stay]
  have hBEnd : stEnd.Bounded B := by
    simp only [KMPSState.Bounded, stEnd, st4, kmpsInitState]; dsimp only [B] at *; omega
  exact (hloop p.dPow le_rfl).trans
    (KMPSReaches.kmpsSingle h440 hBEnd (Nat.zero_le _) (Nat.zero_le _))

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
  obtain ⟨hb1, _, hW2b, _, h2bk, _, hcNeed_eq, hcNeed_B, h64, _, hp3B, hn2W, h2sp3,
    h2kC, h2bwC, hinit⟩ := kmpsParams_props M eS dM pM w
  have hcB : p.c ≤ B := by
    have : p.c ≤ p.extraBase := Nat.le_add_right _ _
    dsimp only [p, B] at *; omega
  have hexB : p.extraBase ≤ B := by dsimp only [p, B] at *; omega
  have hkB : p.kThr ≤ B := by dsimp only [p, B] at *; omega
  have h2bB : 2 ^ p.b ≤ B := by dsimp only [p, B] at *; omega
  have hWB : p.wCard ≤ B := by dsimp only [p, B] at *; omega
  have hnB : p.n + 2 ≤ B := by dsimp only [p, B] at *; omega
  have hbwB : p.bitW ≤ B := by dsimp only [p, B] at *; omega
  have hp3B' : p.pow3 ≤ B := hp3B
  have h2sp3' : 2 * p.s + 1 ≤ p.pow3 := h2sp3
  have hinit' : p.initCode < p.wCard := hinit
  have hmB : p.mSteps ≤ B := by
    have h1 : p.mSteps ≤ p.mSteps * p.b := Nat.le_mul_of_pos_right _ hb1
    have h2 : p.mSteps * p.b ≤ p.extraBase := Nat.le_add_left _ _
    omega
  have hbB : p.b ≤ B := (Nat.lt_two_pow_self (n := p.b)).le.trans h2bB
  have hlB : p.lPow ≤ B := by
    have h1 : p.lPow ≤ p.bitW := by
      dsimp only [p, kmpsParams, ptmBitWidth]
      exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ 2)
    omega
  have hdB : p.dPow ≤ B := (Nat.lt_two_pow_self (n := p.dPow)).le.trans hlB
  have h0 := reaches_init_mode0 M eS dM pM (w := w) (cat := cat) (B := B) (cTot := cTot) h64
    (by have : p.n = w.length := rfl; omega)
  let st1a : KMPSState :=
    { kmpsInitState with
      head := { kmpsInitState.head with
        mode := 1, inPos := w.length + 1, tgtIn := 1, tgtCat := 0 },
      params := { kmpsInitState.params with
        n := w.length, s := 0, c := pM.eval w.length, pow3 := 1 } }
  have hB1a : st1a.Bounded B := by
    have hn : p.n = w.length := rfl
    have hc : p.c = pM.eval w.length := rfl
    simp only [KMPSState.Bounded, st1a, kmpsInitState]; dsimp only [B] at *; omega
  have hal := reaches_align M eS dM pM (w := w) st1a cat (by dsimp only [st1a]; decide) hB1a
    (by dsimp only [st1a]; omega) (by dsimp only [st1a]; omega)
    (Nat.zero_le cTot) (Nat.zero_le cTot)
  have h1 := reaches_init_mode1 M eS dM pM (w := w) (cat := cat) (cTot := cTot)
  have h2 := reaches_init_mode2 M eS dM pM (w := w) (cat := cat) (cTot := cTot)
  have h3 := reaches_init_mode3 M eS dM pM (w := w) (cat := cat) (cTot := cTot)
  have h4 := reaches_init_mode4 M eS dM pM (w := w) (cat := cat) (cTot := cTot)
  refine ⟨((((h0.trans hal).trans h1).trans h2).trans h3).trans h4, ?_⟩
  simp only [KMPSState.Bounded, st40, kmpsInitState]
  dsimp only [B] at *; omega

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
      refine ⟨cat, st.head.tgtCat, hlenCat, htgtCat, htcB,
        fun j _ => by
          have hno : ¬(st.bits.clear = true ∧ st.bits.off ≤ j ∧ j < st.bits.off + 0) := by omega
          simp only [hno, ↓reduceIte],
        ?_, ?_⟩
      · have hal := reaches_align M eS dM pM st cat (by omega) hB hin htgtIn hcat htgtCat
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
          subst hmode; subst hidx0; subst hacc0; subst hpow0; rfl
        simpa only [readBitsVal, pow_zero, hst] using hal
      · exact (hB.with_head_at 14 st.head.tgtIn st.head.tgtIn st.head.tgtCat st.head.tgtCat
          (by omega) htiB htiB htcB htcB).with_bits hboB hblB (Nat.zero_le _)
          (Nat.zero_le _) (by omega) hbrB
    | succ r ih =>
      intro hr
      obtain ⟨catR, tcR, hlenR, htcR, htcRB, hgetR, hreachR, hBR⟩ := ih (by omega)
      let stR : KMPSState :=
        { st with
          head := { st.head with
            mode := 14, inPos := st.head.tgtIn, catPos := tcR, tgtCat := tcR },
          bits := { st.bits with idx := r, acc := readBitsVal cat st.bits.off r, pow2 := 2 ^ r } }
      let addr := st.bits.off + r
      have haddr_lt : addr < cTot := by dsimp only [addr]; omega
      have haddrB : addr ≤ B := by dsimp only [addr]; omega
      let st15a : KMPSState := { stR with head := { stR.head with mode := 15, tgtCat := addr } }
      let st15b : KMPSState := { st15a with head := { st15a.head with catPos := addr } }
      have hstep14 : (kmpsStepMachine M eS dM pM).macroStep w (kmpsCfg w stR htgtIn catR) =
          kmpsCfg w st15a htgtIn catR := by
        simp [CatalyticStepMachine.macroStep, kmpsStepMachine, kmpsStep, kmpsStepBits, kmpsCfg,
          stR, st15a, addr, show r < st.bits.len by omega, moveInputPos_stay, StepDir.toInt]
      have hB15a : st15a.Bounded B :=
        hBR.with_head (by omega) htiB htiB htcRB haddrB
      have hal15 := reaches_align M eS dM pM st15a catR (by dsimp only [st15a]; decide) hB15a
        htgtIn htgtIn htcR (by dsimp only [st15a, addr]; omega)
      have hB15b : st15b.Bounded B :=
        hB15a.with_head (by dsimp only [st15a]; omega) htiB htiB haddrB haddrB
      have hbitEq : catR.getD addr false = cat.getD addr false := by
        rw [hgetR addr haddr_lt]; simp [addr]
      let fl := st.bits.clear && cat.getD addr false
      let cat' := if fl then flipBitList catR addr else catR
      let stNext : KMPSState :=
        { st with
          head := { st.head with
            mode := 14, inPos := st.head.tgtIn, catPos := addr, tgtCat := addr },
          bits := { st.bits with
            idx := r + 1, acc := readBitsVal cat st.bits.off (r + 1), pow2 := 2 ^ (r + 1) } }
      have hstep15 : (kmpsStepMachine M eS dM pM).macroStep w (kmpsCfg w st15b htgtIn catR) =
          kmpsCfg w stNext htgtIn cat' := by
        simp only [CatalyticStepMachine.macroStep, kmpsStepMachine, kmpsStep, kmpsStepBits,
          kmpsCfg, st15b, st15a, stR, stNext,
          catalyticTape_at_nat (hlenR.symm ▸ haddr_lt), hbitEq, Option.getD_some,
          flipCell_catalyticTape_ite, StepDir.toInt]
        simp [readBitsVal, pow_succ, mul_comm, fl, cat', addr, moveInputPos_stay]
      have h2r1 : 2 ^ (r + 1) ≤ B := (Nat.pow_le_pow_right (by decide) hr).trans hpowB
      have hBNext : stNext.Bounded B :=
        (hB.with_head_at 14 st.head.tgtIn st.head.tgtIn addr addr (by omega) htiB htiB haddrB
          haddrB).with_bits hboB hblB (by omega)
          ((readBitsVal_lt cat st.bits.off (r + 1)).le.trans h2r1) h2r1 hbrB
      refine ⟨cat', addr, by rw [length_ite_flipBitList, hlenR], by omega, haddrB,
        fun j hj => ?_, ?_, hBNext⟩
      · rw [getD_ite_flipBitList (hlenR.symm ▸ haddr_lt)]
        by_cases hja : j = addr
        · rw [ite_eq_left hja, hja, hbitEq]
          have hinR : st.bits.off ≤ addr ∧ addr < st.bits.off + (r + 1) := by
            dsimp only [addr]; omega
          cases hcl : st.bits.clear <;> cases hcb : cat.getD addr false <;>
            (simp only [List.getD_eq_getElem?_getD] at hcb; simp [fl, hcl, hcb, hinR])
        · rw [ite_eq_right hja, hgetR j hj]
          have : (st.bits.off ≤ j ∧ j < st.bits.off + r) ↔
              (st.bits.off ≤ j ∧ j < st.bits.off + (r + 1)) := by dsimp only [addr] at hja; omega
          simp [this]
      · exact ((hreachR.trans (KMPSReaches.kmpsSingle hstep14 hBR htcR htcR)).trans
          (by simpa only [st15b] using hal15)).trans
          (KMPSReaches.kmpsSingle hstep15 hB15b (by dsimp only [st15b, st15a, addr]; omega)
            (by dsimp only [addr]; omega))
  obtain ⟨cat', tc', hlen', htc', htcB', hget', hreach', hB'⟩ := hloop st.bits.len le_rfl
  let stEnd : KMPSState :=
    { st with
      head := { st.head with mode := 14, inPos := st.head.tgtIn, catPos := tc', tgtCat := tc' },
      bits := { st.bits with
        idx := st.bits.len, acc := readBitsVal cat st.bits.off st.bits.len,
        pow2 := 2 ^ st.bits.len } }
  let stOut : KMPSState := { stEnd with head := { stEnd.head with mode := st.bits.ret } }
  have hstepEnd : (kmpsStepMachine M eS dM pM).macroStep w (kmpsCfg w stEnd htgtIn cat') =
      kmpsCfg w stOut htgtIn cat' := by
    simp [CatalyticStepMachine.macroStep, kmpsStepMachine, kmpsStep, kmpsStepBits, kmpsCfg,
      stEnd, stOut, moveInputPos_stay, StepDir.toInt]
  exact ⟨cat', tc', hlen', htc', htcB', hget',
    hreach'.trans (KMPSReaches.kmpsSingle hstepEnd hB' htc' htc'), hB'.with_head_mode hbrB⟩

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
      refine ⟨cat, st.head.tgtCat, hlenCat, htgtCat, htcB, fun j _ => by simp, ?_, ?_⟩
      · have hal := reaches_align M eS dM pM st cat (by omega) hB hin htgtIn hcat htgtCat
        have hst : { st with head := { st.head with
            inPos := st.head.tgtIn, catPos := st.head.tgtCat } } =
            { st with
              head := { st.head with
                mode := 16, inPos := st.head.tgtIn,
                catPos := st.head.tgtCat, tgtCat := st.head.tgtCat },
              bits := { st.bits with idx := 0 } } := by
          rcases st with ⟨⟨m, ip, ti, cp, tc⟩, p, co, tr, ⟨o, l, ix, ac, pw2, cl, rt⟩,
            q, sr, pw, rp⟩
          dsimp only at hmode hidx0; subst hmode; subst hidx0; rfl
        simpa only [hst] using hal
      · exact (hB.with_head_at 16 st.head.tgtIn st.head.tgtIn st.head.tgtCat st.head.tgtCat
          (by omega) htiB htiB htcB htcB).with_bits hboB hblB (Nat.zero_le _) hbaB hbpB hbrB
    | succ r ih =>
      intro hr
      obtain ⟨catR, tcR, hlenR, htcR, htcRB, hgetR, hreachR, hBR⟩ := ih (by omega)
      let stR : KMPSState :=
        { st with
          head := { st.head with
            mode := 16, inPos := st.head.tgtIn, catPos := tcR, tgtCat := tcR },
          bits := { st.bits with idx := r } }
      let addr := st.bits.off + r
      have haddr_lt : addr < cTot := by dsimp only [addr]; omega
      have haddrB : addr ≤ B := by dsimp only [addr]; omega
      let st17a : KMPSState := { stR with head := { stR.head with mode := 17, tgtCat := addr } }
      let st17b : KMPSState := { st17a with head := { st17a.head with catPos := addr } }
      have hstep16 : (kmpsStepMachine M eS dM pM).macroStep w (kmpsCfg w stR htgtIn catR) =
          kmpsCfg w st17a htgtIn catR := by
        simp [CatalyticStepMachine.macroStep, kmpsStepMachine, kmpsStep, kmpsStepBits, kmpsCfg,
          stR, st17a, addr, show r < st.bits.len by omega, moveInputPos_stay, StepDir.toInt]
      have hB17a : st17a.Bounded B :=
        hBR.with_head (by omega) htiB htiB htcRB haddrB
      have hal17 := reaches_align M eS dM pM st17a catR (by dsimp only [st17a]; decide) hB17a
        htgtIn htgtIn htcR (by dsimp only [st17a, addr]; omega)
      have hB17b : st17b.Bounded B :=
        hB17a.with_head (by dsimp only [st17a]; omega) htiB htiB haddrB haddrB
      let fl := st.bits.acc.testBit r
      let cat' := if fl then flipBitList catR addr else catR
      let stNext : KMPSState :=
        { st with
          head := { st.head with
            mode := 16, inPos := st.head.tgtIn, catPos := addr, tgtCat := addr },
          bits := { st.bits with idx := r + 1 } }
      have hstep17 : (kmpsStepMachine M eS dM pM).macroStep w (kmpsCfg w st17b htgtIn catR) =
          kmpsCfg w stNext htgtIn cat' := by
        simp only [CatalyticStepMachine.macroStep, kmpsStepMachine, kmpsStep, kmpsStepBits,
          kmpsCfg, st17b, st17a, stR, stNext, flipCell_catalyticTape_ite, StepDir.toInt]
        simp [fl, cat', addr, moveInputPos_stay]
      have hBNext : stNext.Bounded B :=
        (hB.with_head_at 16 st.head.tgtIn st.head.tgtIn addr addr (by omega) htiB htiB haddrB
          haddrB).with_bits hboB hblB (by omega) hbaB hbpB hbrB
      refine ⟨cat', addr, by rw [length_ite_flipBitList, hlenR], by omega, haddrB,
        fun j hj => ?_, ?_, hBNext⟩
      · rw [getD_ite_flipBitList (hlenR.symm ▸ haddr_lt)]
        by_cases hja : j = addr
        · subst hja
          have hinR : st.bits.off ≤ addr ∧ addr < st.bits.off + (r + 1) := by
            dsimp only [addr]; omega
          have hsub : addr - st.bits.off = r := by dsimp only [addr]; omega
          have hr0 : catR.getD addr false = cat.getD addr false := by
            rw [hgetR addr haddr_lt]; simp [addr]
          simp only [hr0, fl, hinR, hsub, and_self, ↓reduceIte]
        · rw [ite_eq_right hja, hgetR j hj]
          have : (st.bits.off ≤ j ∧ j < st.bits.off + r) ↔
              (st.bits.off ≤ j ∧ j < st.bits.off + (r + 1)) := by dsimp only [addr] at hja; omega
          simp [this]
      · exact ((hreachR.trans (KMPSReaches.kmpsSingle hstep16 hBR htcR htcR)).trans
          (by simpa only [st17b] using hal17)).trans
          (KMPSReaches.kmpsSingle hstep17 hB17b (by dsimp only [st17b, st17a, addr]; omega)
            (by dsimp only [addr]; omega))
  obtain ⟨cat', tc', hlen', htc', htcB', hget', hreach', hB'⟩ := hloop st.bits.len le_rfl
  let stEnd : KMPSState :=
    { st with
      head := { st.head with mode := 16, inPos := st.head.tgtIn, catPos := tc', tgtCat := tc' },
      bits := { st.bits with idx := st.bits.len } }
  let stOut : KMPSState := { stEnd with head := { stEnd.head with mode := st.bits.ret } }
  have hstepEnd : (kmpsStepMachine M eS dM pM).macroStep w (kmpsCfg w stEnd htgtIn cat') =
      kmpsCfg w stOut htgtIn cat' := by
    simp [CatalyticStepMachine.macroStep, kmpsStepMachine, kmpsStep, kmpsStepBits, kmpsCfg,
      stEnd, stOut, moveInputPos_stay, StepDir.toInt]
  exact ⟨cat', tc', hlen', htc', htcB', hget',
    hreach'.trans (KMPSReaches.kmpsSingle hstepEnd hB' htc' htc'), hB'.with_head_mode hbrB⟩

/-! ### Phase 2: Global reversible Euler-tour step and bounded loops (`modes 5..13`) -/

private theorem ptmStepFlat_forest_spec {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (w : List Bool) (s c : ℕ)
    (v : Fin (ptmWCard k (Fintype.card State) w.length s c)) (sym : Option Bool) :
    match (ptmForest M eS w s c).step v sym with
    | none =>
      ((ptmStepFlat M eS w.length s c (pow3Window s) true false v.val
          (inputSymAtNat w (wInPos (Fintype.card State) w.length v.val)) sym).1 &&
        decide ((ptmStepFlat M eS w.length s c (pow3Window s) true false v.val
          (inputSymAtNat w (wInPos (Fintype.card State) w.length v.val)) sym).2.1 ≤
          ptmWCard k (Fintype.card State) w.length s c)) = false
    | some (nx, fl) =>
      ptmStepFlat M eS w.length s c (pow3Window s) true false v.val
          (inputSymAtNat w (wInPos (Fintype.card State) w.length v.val)) sym =
        (true, valOf nx, fl) ∧
      (ptmStepFlat M eS w.length s c (pow3Window s) true false v.val
          (inputSymAtNat w (wInPos (Fintype.card State) w.length v.val)) sym).2.1 ≤
        ptmWCard k (Fintype.card State) w.length s c := by
  unfold ptmForest ptmStepFlat
  dsimp only
  cases hs : ptmStepCode M eS w.length s c (pow3Window s) true false v.val
      (inputSymAtNat w (wInPos (Fintype.card State) w.length v.val)) sym with
  | none => rfl
  | some q =>
    rcases q with ⟨_ | nx, fl⟩
    · simp [valOf]
    · by_cases hlt : nx < ptmWCard k (Fintype.card State) w.length s c
      · simp [hlt, valOf, show nx + 1 ≤ ptmWCard k (Fintype.card State) w.length s c by omega]
      · simp [hlt, show ¬ nx + 1 ≤ ptmWCard k (Fintype.card State) w.length s c by omega]

private theorem ptmForest_catCell_onCell {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (w : List Bool) (s c : ℕ)
    (v : Fin (ptmWCard k (Fintype.card State) w.length s c)) (σ : Fin c → Bool) :
    ((ptmForest M eS w s c).catCell v).isSome =
      decide (wState (Fintype.card State) v.val ≠ 0 ∧
        1 ≤ wCatPos (Fintype.card State) w.length c v.val ∧
        wCatPos (Fintype.card State) w.length c v.val ≤ c) ∧
    (((ptmForest M eS w s c).catCell v).map σ =
      if h : decide (wState (Fintype.card State) v.val ≠ 0 ∧
          1 ≤ wCatPos (Fintype.card State) w.length c v.val ∧
          wCatPos (Fintype.card State) w.length c v.val ≤ c) = true then
        some (σ ⟨wCatPos (Fintype.card State) w.length c v.val - 1,
          by simp only [decide_eq_true_eq] at h; omega⟩)
      else none) := by
  dsimp only [ptmForest, ptmCatCell]
  by_cases hst : wState (Fintype.card State) v.val = 0
  · simp [hst]
  · by_cases hrg : 1 ≤ wCatPos (Fintype.card State) w.length c v.val ∧
        wCatPos (Fintype.card State) w.length c v.val ≤ c
    · simp [hst, hrg]
    · simp [hst, hrg]

private theorem simCat_eq_catCell_map {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (w : List Bool) (s c actOff cTot : ℕ) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hoff : actOff + c ≤ cTot)
    (v : Fin (ptmWCard k (Fintype.card State) w.length s c)) (tcFallback : ℕ) :
    let F := ptmForest M eS w s c
    let cp := wCatPos (Fintype.card State) w.length c v.val
    let onCell := decide (wState (Fintype.card State) v.val ≠ 0 ∧ 1 ≤ cp ∧ cp ≤ c)
    let tc := if onCell then actOff + (cp - 1) else tcFallback
    (if onCell then catalyticTape cat (tc : ℤ) else none) =
      (F.catCell v).map (catSlice cat actOff c) := by
  intro F cp onCell tc
  rw [(ptmForest_catCell_onCell M eS w s c v (catSlice cat actOff c)).2]
  dsimp only [tc, onCell, cp]
  by_cases hon : decide (wState (Fintype.card State) v.val ≠ 0 ∧
      1 ≤ wCatPos (Fintype.card State) w.length c v.val ∧
      wCatPos (Fintype.card State) w.length c v.val ≤ c) = true
  · have hcp' : 1 ≤ wCatPos (Fintype.card State) w.length c v.val ∧
        wCatPos (Fintype.card State) w.length c v.val ≤ c := by
      simp only [decide_eq_true_eq] at hon; exact hon.2
    simp only [hon, ↓reduceDIte, ↓reduceIte]
    rw [catalyticTape_at_nat (show actOff + (wCatPos (Fintype.card State) w.length c v.val - 1) <
      cat.length by omega)]
    rfl
  · simp only [hon, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]

private theorem flipBitList_active_slice {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (w : List Bool) (s c actOff cTot : ℕ) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hoff : actOff + c ≤ cTot)
    (v : Fin (ptmWCard k (Fintype.card State) w.length s c)) (tcFallback : ℕ) (fl : Bool)
    (hfl_on : fl = true →
      decide (wState (Fintype.card State) v.val ≠ 0 ∧
        1 ≤ wCatPos (Fintype.card State) w.length c v.val ∧
        wCatPos (Fintype.card State) w.length c v.val ≤ c) = true) :
    let F := ptmForest M eS w s c
    let cp := wCatPos (Fintype.card State) w.length c v.val
    let onCell := decide (wState (Fintype.card State) v.val ≠ 0 ∧ 1 ≤ cp ∧ cp ≤ c)
    let tc := if onCell then actOff + (cp - 1) else tcFallback
    let cat' := if fl then flipBitList cat tc else cat
    catSlice cat' actOff c =
      (if fl then flipBitAt (catSlice cat actOff c) (F.catCell v) else catSlice cat actOff c) ∧
    (∀ j < cTot, (j < actOff ∨ actOff + c ≤ j) → cat'.getD j false = cat.getD j false) := by
  intro F cp onCell tc cat'
  cases hfl : fl
  · exact ⟨by simp [cat', hfl], fun _ _ _ => by simp [cat', hfl]⟩
  · have hon := hfl_on hfl
    have hcp' : 1 ≤ cp ∧ cp ≤ c := by
      simp only [decide_eq_true_eq] at hon; exact hon.2
    have hcc_eq : F.catCell v = some ⟨cp - 1, by omega⟩ := by
      dsimp only [F, ptmForest, ptmCatCell]
      simp only [decide_eq_true_eq] at hon
      simp [hon.1, hcp', cp]
    have htc_eq : tc = actOff + (cp - 1) := by
      dsimp only [tc, onCell, cp]; simp only [hon, ↓reduceIte]
    refine ⟨?_, fun j hj hout => ?_⟩
    · simp only [cat', hfl, ↓reduceIte, htc_eq, hcc_eq]
      exact catSlice_flipBitList_inside (j := ⟨cp - 1, by omega⟩) (by omega)
    · have htc_lt : tc < cat.length := by rw [htc_eq]; omega
      simp only [cat', hfl, ↓reduceIte, getD_flipBitList htc_lt]
      have hne : j ≠ tc := by rw [htc_eq]; omega
      simp [hne]

private theorem reaches_tourScan_step {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot : ℕ}
    (hcTot : kmpsCNeed k (Fintype.card State) dM pM w.length ≤ cTot)
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : st.params = kmpsParams M eS dM pM w)
    (hmode : st.head.mode = 7) (hnode : st.tour.node ≤ st.params.wCard)
    (hactive : ((st.tour.scanUp && decide (st.tour.scanIdx < 2 * st.params.wCard)) ||
      (!st.tour.scanUp && decide (0 < st.tour.scanIdx))) = true)
    (hidx_le : st.tour.scanIdx ≤ 2 * st.params.wCard)
    (hoff : st.comp.actOff + st.params.c ≤ kmpsCNeed k (Fintype.card State) dM pM w.length)
    (hB : st.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length))
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let p := kmpsParams M eS dM pM w
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    let W := ptmWCard k (Fintype.card State) w.length p.s p.c
    let F := ptmForest M eS w p.s p.c
    let curN := if st.tour.scanUp then st.tour.scanIdx else st.tour.scanIdx - 1
    have hcur : curN < 2 * W := by
      dsimp only [curN, W, p]
      rw [hp] at hactive hidx_le
      have hpW : (kmpsParams M eS dM pM w).wCard =
          ptmWCard k (Fintype.card State) w.length
            (kmpsParams M eS dM pM w).s (kmpsParams M eS dM pM w).c := rfl
      rw [hpW] at hactive hidx_le
      cases hsu : st.tour.scanUp <;> simp only [hsu, Bool.true_and, Bool.false_and,
        Bool.not_false, Bool.not_true, Bool.or_false, Bool.false_or, decide_eq_true_eq,
        ↓reduceIte, Bool.false_eq_true] at hactive ⊢ <;> omega
    let curIdx : Fin (2 * W) := ⟨curN, hcur⟩
    let v : LocalCatForest.Vertex W p.c :=
      (nodeOf W st.tour.node (by rw [show W = st.params.wCard by rw [hp]; rfl]; exact hnode),
        catSlice cat st.comp.actOff p.c)
    let wCode : Fin W := ⟨curN / 2, by omega⟩
    let fl : Bool := decide (curN % 2 = 1)
    let ip := wInPos (Fintype.card State) p.n wCode.val
    let cp := wCatPos (Fintype.card State) p.n p.c wCode.val
    let onCell := decide (wState (Fintype.card State) wCode.val ≠ 0 ∧ 1 ≤ cp ∧ cp ≤ p.c)
    let tc := if onCell then st.comp.actOff + (cp - 1) else st.head.tgtCat
    ∃ (hip : ip < w.length + 2), tc ≤ cTot ∧ tc ≤ B ∧
      if F.isChild v curIdx then
        let cat' := if fl then flipBitList cat tc else cat
        let st' : KMPSState :=
          { st with
            head := { st.head with
              mode := st.tour.ret, inPos := ip, tgtIn := ip, catPos := tc, tgtCat := tc },
            tour := { st.tour with node := wCode.val + 1, dir := st.tour.scanUp } }
        cat'.length = cTot ∧
        catSlice cat' st.comp.actOff p.c = (F.childVertex v curIdx).2 ∧
        (∀ j < cTot, (j < st.comp.actOff ∨ st.comp.actOff + p.c ≤ j) →
          cat'.getD j false = cat.getD j false) ∧
        KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' hip cat') ∧
        st'.Bounded B
      else
        let st' : KMPSState :=
          { st with
            head := { st.head with
              mode := 7, inPos := ip, tgtIn := ip, catPos := tc, tgtCat := tc },
            tour := { st.tour with
              scanIdx := if st.tour.scanUp then st.tour.scanIdx + 1 else st.tour.scanIdx - 1 } }
        KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' hip cat) ∧
        st'.Bounded B := by
  intro p B W F curN hcur curIdx v wCode fl ip cp onCell tc
  obtain ⟨hn2B, h2WB', _, hcNeed_B, h64⟩ := kmpsParams_bounds M eS dM pM w
  have hpW : p.wCard = W := rfl
  have hpn : p.n = w.length := rfl
  have hpp3 : p.pow3 = pow3Window p.s := rfl
  obtain ⟨_, _, htiB, _, htcB⟩ := hB.head_le
  obtain ⟨htnB, htsiB, htrB, htsB, htc2B, htgB, htlrB⟩ := hB.tour_le
  have hoff' : st.comp.actOff + p.c ≤ kmpsCNeed k (Fintype.card State) dM pM w.length := by
    rw [show p = st.params from hp.symm]; exact hoff
  have hip : ip < w.length + 2 := Nat.mod_lt _ (by omega)
  have hipB : ip ≤ B := by omega
  have h2WB : 2 * W ≤ B := by rw [← hpW]; exact h2WB'
  have htcB' : tc ≤ B := by
    dsimp only [tc]; split_ifs with h
    · simp only [onCell, decide_eq_true_eq] at h; omega
    · exact htcB
  have htcC : tc ≤ cTot := by
    dsimp only [tc]; split_ifs with h
    · simp only [onCell, decide_eq_true_eq] at h; omega
    · exact htgtCat
  have hal7 := reaches_align M eS dM pM st cat (by omega) hB hin htgtIn hcat htgtCat
  let st7A : KMPSState :=
    { st with head := { st.head with inPos := st.head.tgtIn, catPos := st.head.tgtCat } }
  have hB7A : st7A.Bounded B := hB.with_head_align
  let st8a : KMPSState :=
    { st7A with head := { st7A.head with mode := 8, tgtIn := ip, tgtCat := tc } }
  have hstep7 : (kmpsStepMachine M eS dM pM).macroStep w (kmpsCfg w st7A htgtIn cat) =
      kmpsCfg w st8a htgtIn cat := by
    have hact' : ((st.tour.scanUp && decide (st.tour.scanIdx < 2 * st.params.wCard)) ||
        (!st.tour.scanUp && decide (0 < st.tour.scanIdx))) = true := hactive
    simp only [CatalyticStepMachine.macroStep, kmpsStepMachine, kmpsStep, kmpsStepTour, kmpsCfg,
      st7A, st8a, hmode, hact', ↓reduceIte, StepDir.toInt]
    simp [hp, curN, wCode, ip, cp, onCell, tc, p, moveInputPos_stay]
  have hB8a : st8a.Bounded B :=
    hB7A.with_head ((by decide : 8 ≤ 64).trans h64) htiB hipB htcB htcB'
  have hal8 := reaches_align M eS dM pM st8a cat (by dsimp only [st8a]; decide) hB8a htgtIn hip
    htgtCat htcC
  let st8b : KMPSState := { st8a with head := { st8a.head with inPos := ip, catPos := tc } }
  have hB8b : st8b.Bounded B := hB8a.with_head_align
  have hcc := ptmForest_catCell_onCell M eS w p.s p.c wCode v.2
  have hsimCat : (if onCell then catalyticTape cat (tc : ℤ) else none) =
      (F.catCell wCode).map v.2 :=
    simCat_eq_catCell_map M eS w p.s p.c st.comp.actOff cTot cat hlenCat (by omega) wCode
      st.head.tgtCat
  have hresSpec := ptmStepFlat_forest_spec M eS w p.s p.c wCode
    (((F.catCell wCode).map v.2).map fun b => b ^^ fl)
  have hwCodeEq : (⟨curIdx.val / 2, by have := curIdx.isLt; omega⟩ : Fin W) = wCode :=
    Fin.ext rfl
  have hhitEq : (!(fl && !onCell) &&
      (ptmStepFlat M eS p.n p.s p.c p.pow3 true false wCode.val (inputSymAt w ⟨ip, hip⟩)
        ((if onCell then catalyticTape cat (tc : ℤ) else none).map fun b => b ^^ fl)).1 &&
      decide ((ptmStepFlat M eS p.n p.s p.c p.pow3 true false wCode.val (inputSymAt w ⟨ip, hip⟩)
        ((if onCell then catalyticTape cat (tc : ℤ) else none).map fun b => b ^^ fl)).2.1 =
          st.tour.node) &&
      decide ((ptmStepFlat M eS p.n p.s p.c p.pow3 true false wCode.val (inputSymAt w ⟨ip, hip⟩)
        ((if onCell then catalyticTape cat (tc : ℤ) else none).map fun b => b ^^ fl)).2.2 = fl)) =
      F.isChild v curIdx := by
    rw [hsimCat, inputSymAt_eq_nat]
    change (!(fl && !onCell) &&
      (ptmStepFlat M eS w.length p.s p.c (pow3Window p.s) true false wCode.val
        (inputSymAtNat w (wInPos (Fintype.card State) w.length wCode.val))
        (((F.catCell wCode).map v.2).map fun b => b ^^ fl)).1 &&
      decide ((ptmStepFlat M eS w.length p.s p.c (pow3Window p.s) true false wCode.val
        (inputSymAtNat w (wInPos (Fintype.card State) w.length wCode.val))
        (((F.catCell wCode).map v.2).map fun b => b ^^ fl)).2.1 = st.tour.node) &&
      decide ((ptmStepFlat M eS w.length p.s p.c (pow3Window p.s) true false wCode.val
        (inputSymAtNat w (wInPos (Fintype.card State) w.length wCode.val))
        (((F.catCell wCode).map v.2).map fun b => b ^^ fl)).2.2 = fl)) = F.isChild v curIdx
    have hcc1 : (F.catCell wCode).isSome = onCell := hcc.1
    dsimp only [LocalCatForest.isChild]
    rw [hwCodeEq, hcc1]
    by_cases hbad : (fl && !onCell) = true
    · simp [hbad, curIdx, curN, fl]
    · simp only [Bool.not_eq_true] at hbad
      have hmod : decide (curIdx.val % 2 = 1) = fl := rfl
      rw [hmod]
      simp only [hbad, Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      cases hst : F.step wCode (((F.catCell wCode).map v.2).map fun b => b ^^ fl) with
      | none =>
        rw [hst] at hresSpec
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at hresSpec
        rcases hresSpec with hf | hgt
        · simp only [hf, Bool.false_and]; rfl
        · have hne : (ptmStepFlat M eS w.length p.s p.c (pow3Window p.s) true false wCode.val
              (inputSymAtNat w (wInPos (Fintype.card State) w.length wCode.val))
              (((F.catCell wCode).map v.2).map fun b => b ^^ fl)).2.1 ≠
              st.tour.node := by
            have hnw : st.tour.node ≤ W := by
              rw [show W = st.params.wCard by rw [hp]; rfl]; exact hnode
            omega
          simp only [hne, decide_false, Bool.and_false, Bool.false_and]; rfl
      | some q =>
        rcases q with ⟨nx, fl'⟩
        rw [hst] at hresSpec; rw [hresSpec.1]
        have hnw : st.tour.node ≤ W := by
          rw [show W = st.params.wCard by rw [hp]; rfl]; exact hnode
        have hnode_eq : (valOf nx = st.tour.node) ↔ (nx = v.1) := by
          constructor
          · intro heq; rw [← nodeOf_valOf nx]; dsimp only [v]; simp only [heq]; rfl
          · intro heq; rw [heq]; exact valOf_nodeOf hnw
        simp [hnode_eq]
  have hr_to_8b := (hal7.trans (KMPSReaches.kmpsSingle hstep7 hB7A htgtCat htgtCat)).trans
    (by simpa only [st8b] using hal8)
  refine ⟨hip, htcC, htcB', ?_⟩
  by_cases hchild : F.isChild v curIdx = true
  · simp only [hchild, ↓reduceIte]
    let cat' := if fl then flipBitList cat tc else cat
    let stOut : KMPSState :=
      { st with
        head := { st.head with
          mode := st.tour.ret, inPos := ip, tgtIn := ip, catPos := tc, tgtCat := tc },
        tour := { st.tour with node := wCode.val + 1, dir := st.tour.scanUp } }
    have hstep8 : (kmpsStepMachine M eS dM pM).macroStep w (kmpsCfg w st8b hip cat) =
        kmpsCfg w stOut hip cat' := by
      have hhitTrue : _ = true := hhitEq.trans hchild
      simp only [CatalyticStepMachine.macroStep, kmpsStepMachine, kmpsStep, kmpsStepTour,
        kmpsCfg, st8b, st8a, st7A, stOut, flipCell_catalyticTape_ite, StepDir.toInt]
      simp only [show ¬(8 = 0) by decide, ↓reduceIte, lt_irrefl, show 8 ≤ 13 by decide,
        show ¬(8 ≤ 4) by decide, show ¬(8 = 5) by decide, show ¬(8 = 6) by decide,
        show ¬(8 = 7) by decide, hp, ptmFlatNext_eq_proj, ptmFlatFlip_eq_proj]
      dsimp only [curN, wCode, fl, ip, cp, onCell, tc, p] at hhitTrue
      rw [hhitTrue]
      simp [cat', curN, wCode, fl, ip, tc, moveInputPos_stay]
    have hfl_on : fl = true → onCell = true := fun hfl => by
      by_contra hon
      simp only [Bool.not_eq_true] at hon
      have hcc1 : (F.catCell wCode).isSome = onCell := hcc.1
      have : F.isChild v curIdx = false := by
        dsimp only [LocalCatForest.isChild]
        rw [hwCodeEq, hcc1]
        simp [curIdx, curN, fl, hfl, hon]
      rw [this] at hchild; cases hchild
    obtain ⟨hslice, hout⟩ := flipBitList_active_slice M eS w p.s p.c st.comp.actOff cTot cat
      hlenCat (by omega) wCode st.head.tgtCat fl hfl_on
    have hBOut : stOut.Bounded B :=
      (hB.with_head_at st.tour.ret ip ip tc tc htrB hipB hipB htcB' htcB').with_tour
        (by have := wCode.isLt; omega) htsiB htrB htsB htc2B htgB htlrB
    exact ⟨by rw [length_ite_flipBitList, hlenCat], hslice, hout,
      hr_to_8b.trans (KMPSReaches.kmpsSingle hstep8 hB8b htcC htcC), hBOut⟩
  · simp only [hchild]
    let stOut : KMPSState :=
      { st with
        head := { st.head with
          mode := 7, inPos := ip, tgtIn := ip, catPos := tc, tgtCat := tc },
        tour := { st.tour with
          scanIdx := if st.tour.scanUp then st.tour.scanIdx + 1 else st.tour.scanIdx - 1 } }
    have hstep8 : (kmpsStepMachine M eS dM pM).macroStep w (kmpsCfg w st8b hip cat) =
        kmpsCfg w stOut hip cat := by
      have hhitFalse : _ = false := hhitEq.trans (Bool.eq_false_iff.mpr hchild)
      simp only [CatalyticStepMachine.macroStep, kmpsStepMachine, kmpsStep, kmpsStepTour,
        kmpsCfg, st8b, st8a, st7A, stOut, StepDir.toInt]
      simp only [show ¬(8 = 0) by decide, ↓reduceIte, lt_irrefl, show 8 ≤ 13 by decide,
        show ¬(8 ≤ 4) by decide, show ¬(8 = 5) by decide, show ¬(8 = 6) by decide,
        show ¬(8 = 7) by decide, hp, ptmFlatNext_eq_proj, ptmFlatFlip_eq_proj]
      dsimp only [curN, wCode, fl, ip, cp, onCell, tc, p] at hhitFalse
      rw [hhitFalse]
      simp [moveInputPos_stay]
    have hBOut : stOut.Bounded B :=
      (hB.with_head_at 7 ip ip tc tc ((by decide : 7 ≤ 64).trans h64) hipB hipB htcB'
        htcB').with_tour htnB (by
          rw [hp] at hactive hidx_le; rw [hpW] at hactive hidx_le
          cases hsu : st.tour.scanUp <;> simp only [hsu, ↓reduceIte, Bool.false_eq_true,
            Bool.true_and, Bool.false_and, Bool.not_false, Bool.not_true, Bool.or_false,
            Bool.false_or, decide_eq_true_eq] at hactive ⊢ <;> omega)
        htrB htsB htc2B htgB htlrB
    exact ⟨hr_to_8b.trans (KMPSReaches.kmpsSingle hstep8 hB8b htcC htcC), hBOut⟩

private theorem reaches_tourScan_up {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot : ℕ}
    (hcTot : kmpsCNeed k (Fintype.card State) dM pM w.length ≤ cTot)
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : st.params = kmpsParams M eS dM pM w)
    (hmode : st.head.mode = 7) (hup : st.tour.scanUp = true)
    (hnode : st.tour.node ≤ st.params.wCard) (hidx : st.tour.scanIdx ≤ 2 * st.params.wCard)
    (hoff : st.comp.actOff + st.params.c ≤ kmpsCNeed k (Fintype.card State) dM pM w.length)
    (hB : st.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length))
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let p := kmpsParams M eS dM pM w
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    let W := ptmWCard k (Fintype.card State) w.length p.s p.c
    let F := ptmForest M eS w p.s p.c
    let v : LocalCatForest.Vertex W p.c :=
      (nodeOf W st.tour.node (by rw [show W = st.params.wCard by rw [hp]; rfl]; exact hnode),
        catSlice cat st.comp.actOff p.c)
    let res : LocalCatForest.Vertex W p.c × Bool :=
      match F.firstChildFrom v st.tour.scanIdx with
      | some ch => (F.childVertex v ch, true)
      | none => (v, false)
    ∃ (cat' : List Bool) (inP' catP' scanI' : ℕ) (hin' : inP' < w.length + 2),
      cat'.length = cTot ∧ catP' ≤ cTot ∧
      catSlice cat' st.comp.actOff p.c = res.1.2 ∧
      (∀ j < cTot, (j < st.comp.actOff ∨ st.comp.actOff + p.c ≤ j) →
        cat'.getD j false = cat.getD j false) ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := st.tour.ret, inPos := inP', tgtIn := inP',
            catPos := catP', tgtCat := catP' },
          tour := { st.tour with node := valOf res.1.1, dir := res.2, scanIdx := scanI' } }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' hin' cat') ∧
        st'.Bounded B := by
  intro p B W F
  generalize hrem : 2 * W - st.tour.scanIdx = rem
  induction rem generalizing st hin htgtIn hcat htgtCat with
  | zero =>
    have hge : ¬ st.tour.scanIdx < 2 * W := by omega
    have hfc : F.firstChildFrom (nodeOf W st.tour.node
        (by rw [show W = st.params.wCard by rw [hp]; rfl]; exact hnode),
        catSlice cat st.comp.actOff p.c) st.tour.scanIdx = none := by
      rw [LocalCatForest.firstChildFrom_eq_none_iff]
      intro j hj; have hjlt : j.val < 2 * W := j.isLt; omega
    have hal := reaches_align M eS dM pM st cat (by omega) hB hin htgtIn hcat htgtCat
    let stA : KMPSState :=
      { st with head := { st.head with inPos := st.head.tgtIn, catPos := st.head.tgtCat } }
    let stOut : KMPSState :=
      { stA with
        head := { stA.head with mode := st.tour.ret },
        tour := { st.tour with dir := false } }
    have hstep7 : (kmpsStepMachine M eS dM pM).macroStep w (kmpsCfg w stA htgtIn cat) =
        kmpsCfg w stOut htgtIn cat := by
      have hge' : ¬ st.tour.scanIdx < 2 * st.params.wCard := by
        rw [show st.params.wCard = W by rw [hp]; rfl]; exact hge
      simp [CatalyticStepMachine.macroStep, kmpsStepMachine, kmpsStep, kmpsStepTour, kmpsCfg,
        stA, stOut, hmode, hup, hge', moveInputPos_stay, StepDir.toInt]
    have hBOut : stOut.Bounded B := hB.with_head_align.with_head_mode hB.tour_le.2.2.1
    refine ⟨cat, st.head.tgtIn, st.head.tgtCat, st.tour.scanIdx, htgtIn, hlenCat, htgtCat,
      by simp [hfc], fun _ _ _ => rfl, ?_, ?_⟩
    · have heq : stOut = { st with
          head := { st.head with
            mode := st.tour.ret, inPos := st.head.tgtIn, tgtIn := st.head.tgtIn,
            catPos := st.head.tgtCat, tgtCat := st.head.tgtCat },
          tour := { st.tour with
            node := valOf (nodeOf W st.tour.node
              (by rw [show W = st.params.wCard by rw [hp]; rfl]; exact hnode)),
            dir := false, scanIdx := st.tour.scanIdx } } := by
        simp [stOut, stA, valOf_nodeOf]
      simpa only [hfc, ← heq] using
        hal.trans (KMPSReaches.kmpsSingle hstep7 hB.with_head_align htgtCat htgtCat)
    · have heq : stOut = { st with
          head := { st.head with
            mode := st.tour.ret, inPos := st.head.tgtIn, tgtIn := st.head.tgtIn,
            catPos := st.head.tgtCat, tgtCat := st.head.tgtCat },
          tour := { st.tour with
            node := valOf (nodeOf W st.tour.node
              (by rw [show W = st.params.wCard by rw [hp]; rfl]; exact hnode)),
            dir := false, scanIdx := st.tour.scanIdx } } := by
        simp [stOut, stA, valOf_nodeOf]
      simpa only [hfc, ← heq] using hBOut
  | succ r ih =>
    have hlt : st.tour.scanIdx < 2 * W := by omega
    have hact : ((st.tour.scanUp && decide (st.tour.scanIdx < 2 * st.params.wCard)) ||
        (!st.tour.scanUp && decide (0 < st.tour.scanIdx))) = true := by
      have hpw : st.params.wCard = W := by rw [hp]; rfl
      simp [hup, hpw, hlt]
    obtain ⟨hip, htcC, _, hstep⟩ := reaches_tourScan_step M eS dM pM hcTot st cat hlenCat
      hp hmode hnode hact hidx hoff hB hin htgtIn hcat htgtCat
    let v : LocalCatForest.Vertex W p.c :=
      (nodeOf W st.tour.node (by rw [show W = st.params.wCard by rw [hp]; rfl]; exact hnode),
        catSlice cat st.comp.actOff p.c)
    let curIdx : Fin (2 * W) := ⟨st.tour.scanIdx, hlt⟩
    have hcurEq : (⟨if st.tour.scanUp then st.tour.scanIdx else st.tour.scanIdx - 1, by
        rw [hup]; exact hlt⟩ : Fin (2 * W)) = curIdx := Fin.ext (by simp [hup, curIdx])
    by_cases hch : F.isChild v curIdx = true
    · have hch' : F.isChild v
          ⟨if st.tour.scanUp then st.tour.scanIdx else st.tour.scanIdx - 1,
            by rw [hup]; exact hlt⟩ = true := by
        rw [hcurEq]; exact hch
      rw [ite_eq_left hch'] at hstep
      simp only [hup, ↓reduceIte] at hip htcC hstep
      have hfc : F.firstChildFrom v st.tour.scanIdx = some curIdx := by
        rw [LocalCatForest.firstChildFrom_eq_some_iff]
        exact ⟨le_rfl, hch, fun j hj1 hj2 => by dsimp only [curIdx] at hj2; omega⟩
      obtain ⟨hlen', hslice', hout', hreach', hB'⟩ := hstep
      refine ⟨_, _, _, st.tour.scanIdx, hip, hlen', htcC, ?_, hout', ?_, ?_⟩
      · dsimp only [v, curIdx] at hfc; rw [hfc]; exact hslice'
      · dsimp only [v, curIdx] at hfc
        simp only [hfc, hup, LocalCatForest.childVertex, valOf]
        exact hreach'
      · dsimp only [v, curIdx] at hfc
        simp only [hfc, hup, LocalCatForest.childVertex, valOf]
        exact hB'
    · have hch' : ¬ F.isChild v
          ⟨if st.tour.scanUp then st.tour.scanIdx else st.tour.scanIdx - 1,
            by rw [hup]; exact hlt⟩ = true := by
        rw [hcurEq]; exact hch
      rw [ite_eq_right hch'] at hstep
      simp only [hup, ↓reduceIte] at hip htcC hstep
      have hfc_step : F.firstChildFrom v st.tour.scanIdx =
          F.firstChildFrom v (st.tour.scanIdx + 1) := by
        cases h1 : F.firstChildFrom v (st.tour.scanIdx + 1) with
        | none =>
          rw [LocalCatForest.firstChildFrom_eq_none_iff] at h1 ⊢
          intro j hj
          by_cases heq : j.val = st.tour.scanIdx
          · have : j = curIdx := Fin.ext heq; rw [this]; exact Bool.eq_false_iff.mpr hch
          · exact h1 j (by omega)
        | some ch =>
          rw [LocalCatForest.firstChildFrom_eq_some_iff] at h1 ⊢
          refine ⟨by omega, h1.2.1, fun j hj1 hj2 => ?_⟩
          by_cases heq : j.val = st.tour.scanIdx
          · have : j = curIdx := Fin.ext heq; rw [this]; exact Bool.eq_false_iff.mpr hch
          · exact h1.2.2 j (by omega) hj2
      obtain ⟨hreach1, hB1⟩ := hstep
      let ip1 := wInPos (Fintype.card State) p.n (st.tour.scanIdx / 2)
      let cp1 := wCatPos (Fintype.card State) p.n p.c (st.tour.scanIdx / 2)
      let onCell1 := decide (wState (Fintype.card State) (st.tour.scanIdx / 2) ≠ 0 ∧
        1 ≤ cp1 ∧ cp1 ≤ p.c)
      let tc1 := if onCell1 then st.comp.actOff + (cp1 - 1) else st.head.tgtCat
      let stNext : KMPSState :=
        { st with
          head := { st.head with
            mode := 7, inPos := ip1, tgtIn := ip1, catPos := tc1, tgtCat := tc1 },
          tour := { st.tour with scanUp := true, scanIdx := st.tour.scanIdx + 1 } }
      obtain ⟨cat', inP', catP', scanI', hin', hlen', hcatP', hslice', hout', hreach2, hB2⟩ :=
        ih stNext hp rfl rfl hnode
          (by rw [show stNext.params.wCard = W by rw [hp]; rfl]; dsimp only [stNext]; omega)
          hoff hB1 hip hip htcC htcC (by dsimp only [stNext]; omega)
      dsimp only [v] at hfc_step
      refine ⟨cat', inP', catP', scanI', hin', hlen', hcatP', ?_, hout', ?_, ?_⟩
      · rw [hfc_step]; exact hslice'
      · have htot := KMPSReaches.trans (B := B) hreach1 hreach2
        dsimp only [stNext] at htot; simp only [hup, hfc_step]; exact htot
      · dsimp only [stNext] at hB2; simp only [hup, hfc_step]; exact hB2

private theorem reaches_tourScan_down {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot : ℕ}
    (hcTot : kmpsCNeed k (Fintype.card State) dM pM w.length ≤ cTot)
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : st.params = kmpsParams M eS dM pM w)
    (hmode : st.head.mode = 7) (hdown : st.tour.scanUp = false)
    (hnode : st.tour.node ≤ st.params.wCard) (hidx : st.tour.scanIdx ≤ 2 * st.params.wCard)
    (hoff : st.comp.actOff + st.params.c ≤ kmpsCNeed k (Fintype.card State) dM pM w.length)
    (hB : st.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length))
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let p := kmpsParams M eS dM pM w
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    let W := ptmWCard k (Fintype.card State) w.length p.s p.c
    let F := ptmForest M eS w p.s p.c
    let v : LocalCatForest.Vertex W p.c :=
      (nodeOf W st.tour.node (by rw [show W = st.params.wCard by rw [hp]; rfl]; exact hnode),
        catSlice cat st.comp.actOff p.c)
    let res : LocalCatForest.Vertex W p.c × Bool :=
      match F.lastChildBelow v st.tour.scanIdx with
      | some ch => (F.childVertex v ch, false)
      | none => (v, true)
    ∃ (cat' : List Bool) (inP' catP' scanI' : ℕ) (hin' : inP' < w.length + 2),
      cat'.length = cTot ∧ catP' ≤ cTot ∧
      catSlice cat' st.comp.actOff p.c = res.1.2 ∧
      (∀ j < cTot, (j < st.comp.actOff ∨ st.comp.actOff + p.c ≤ j) →
        cat'.getD j false = cat.getD j false) ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := st.tour.ret, inPos := inP', tgtIn := inP',
            catPos := catP', tgtCat := catP' },
          tour := { st.tour with node := valOf res.1.1, dir := res.2, scanIdx := scanI' } }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' hin' cat') ∧
        st'.Bounded B := by
  intro p B W F
  generalize hrem : st.tour.scanIdx = rem
  induction rem generalizing st hin htgtIn hcat htgtCat with
  | zero =>
    have hlc : F.lastChildBelow (nodeOf W st.tour.node
        (by rw [show W = st.params.wCard by rw [hp]; rfl]; exact hnode),
        catSlice cat st.comp.actOff p.c) 0 = none := by
      rw [LocalCatForest.lastChildBelow_eq_none_iff]; intro j hj; omega
    have hal := reaches_align M eS dM pM st cat (by omega) hB hin htgtIn hcat htgtCat
    let stA : KMPSState :=
      { st with head := { st.head with inPos := st.head.tgtIn, catPos := st.head.tgtCat } }
    let stOut : KMPSState :=
      { stA with
        head := { stA.head with mode := st.tour.ret },
        tour := { st.tour with dir := true } }
    have hstep7 : (kmpsStepMachine M eS dM pM).macroStep w (kmpsCfg w stA htgtIn cat) =
        kmpsCfg w stOut htgtIn cat := by
      simp [CatalyticStepMachine.macroStep, kmpsStepMachine, kmpsStep, kmpsStepTour, kmpsCfg,
        stA, stOut, hmode, hdown, hrem, moveInputPos_stay, StepDir.toInt]
    have hBOut : stOut.Bounded B := hB.with_head_align.with_head_mode hB.tour_le.2.2.1
    refine ⟨cat, st.head.tgtIn, st.head.tgtCat, 0, htgtIn, hlenCat, htgtCat,
      by simp [hlc], fun _ _ _ => rfl, ?_, ?_⟩
    · have heq : stOut = { st with
          head := { st.head with
            mode := st.tour.ret, inPos := st.head.tgtIn, tgtIn := st.head.tgtIn,
            catPos := st.head.tgtCat, tgtCat := st.head.tgtCat },
          tour := { st.tour with
            node := valOf (nodeOf W st.tour.node
              (by rw [show W = st.params.wCard by rw [hp]; rfl]; exact hnode)),
            dir := true, scanIdx := 0 } } := by
        simp [stOut, stA, valOf_nodeOf, hrem]
      simpa only [hlc, ← heq] using
        hal.trans (KMPSReaches.kmpsSingle hstep7 hB.with_head_align htgtCat htgtCat)
    · have heq : stOut = { st with
          head := { st.head with
            mode := st.tour.ret, inPos := st.head.tgtIn, tgtIn := st.head.tgtIn,
            catPos := st.head.tgtCat, tgtCat := st.head.tgtCat },
          tour := { st.tour with
            node := valOf (nodeOf W st.tour.node
              (by rw [show W = st.params.wCard by rw [hp]; rfl]; exact hnode)),
            dir := true, scanIdx := 0 } } := by
        simp [stOut, stA, valOf_nodeOf, hrem]
      simpa only [hlc, ← heq] using hBOut
  | succ r ih =>
    have hpos : 0 < st.tour.scanIdx := by omega
    have hact : ((st.tour.scanUp && decide (st.tour.scanIdx < 2 * st.params.wCard)) ||
        (!st.tour.scanUp && decide (0 < st.tour.scanIdx))) = true := by simp [hdown, hpos]
    obtain ⟨hip, htcC, _, hstep⟩ := reaches_tourScan_step M eS dM pM hcTot st cat hlenCat
      hp hmode hnode hact hidx hoff hB hin htgtIn hcat htgtCat
    let v : LocalCatForest.Vertex W p.c :=
      (nodeOf W st.tour.node (by rw [show W = st.params.wCard by rw [hp]; rfl]; exact hnode),
        catSlice cat st.comp.actOff p.c)
    have hrlt : r < 2 * W := by rw [show st.params.wCard = W by rw [hp]; rfl] at hidx; omega
    let curIdx : Fin (2 * W) := ⟨r, hrlt⟩
    have hcur_eq : (⟨if st.tour.scanUp then st.tour.scanIdx else st.tour.scanIdx - 1, by
        simp only [hdown, Bool.false_eq_true, ↓reduceIte, hrem, Nat.add_sub_cancel]
        exact hrlt⟩ : Fin (2 * W)) = curIdx :=
      Fin.ext (by simp [hdown, hrem, curIdx])
    by_cases hch : F.isChild v curIdx = true
    · have hch' : F.isChild v
          ⟨if st.tour.scanUp then st.tour.scanIdx else st.tour.scanIdx - 1,
            by simp only [hdown, Bool.false_eq_true, ↓reduceIte, hrem, Nat.add_sub_cancel]
               exact hrlt⟩ = true := by
        rw [hcur_eq]; exact hch
      rw [ite_eq_left hch'] at hstep
      simp only [hdown, Bool.false_eq_true, ↓reduceIte, hrem, Nat.add_sub_cancel] at hip htcC hstep
      have hlc : F.lastChildBelow v (r + 1) = some curIdx := by
        rw [LocalCatForest.lastChildBelow_eq_some_iff]
        exact ⟨Nat.lt_succ_self _, hch, fun j hj1 hj2 => by dsimp only [curIdx] at hj1; omega⟩
      obtain ⟨hlen', hslice', hout', hreach', hB'⟩ := hstep
      dsimp only [v, curIdx] at hlc
      refine ⟨_, _, _, st.tour.scanIdx, hip, hlen', htcC, ?_, hout', ?_, ?_⟩
      · rw [hlc]; exact hslice'
      · simp only [hlc, hdown, hrem, LocalCatForest.childVertex, valOf]; exact hreach'
      · simp only [hlc, hdown, hrem, LocalCatForest.childVertex, valOf]; exact hB'
    · have hch' : ¬ F.isChild v
          ⟨if st.tour.scanUp then st.tour.scanIdx else st.tour.scanIdx - 1,
            by simp only [hdown, Bool.false_eq_true, ↓reduceIte, hrem, Nat.add_sub_cancel]
               exact hrlt⟩ = true := by
        rw [hcur_eq]; exact hch
      rw [ite_eq_right hch'] at hstep
      simp only [hdown, Bool.false_eq_true, ↓reduceIte, hrem, Nat.add_sub_cancel] at hip htcC hstep
      have hlc_step : F.lastChildBelow v (r + 1) = F.lastChildBelow v r := by
        cases h1 : F.lastChildBelow v r with
        | none =>
          rw [LocalCatForest.lastChildBelow_eq_none_iff] at h1 ⊢
          intro j hj
          by_cases heq : j.val = r
          · have : j = curIdx := Fin.ext heq; rw [this]; exact Bool.eq_false_iff.mpr hch
          · exact h1 j (by omega)
        | some ch =>
          rw [LocalCatForest.lastChildBelow_eq_some_iff] at h1 ⊢
          refine ⟨by omega, h1.2.1, fun j hj1 hj2 => ?_⟩
          by_cases heq : j.val = r
          · have : j = curIdx := Fin.ext heq; rw [this]; exact Bool.eq_false_iff.mpr hch
          · exact h1.2.2 j hj1 (by omega)
      obtain ⟨hreach1, hB1⟩ := hstep
      let ip1 := wInPos (Fintype.card State) p.n (r / 2)
      let cp1 := wCatPos (Fintype.card State) p.n p.c (r / 2)
      let onCell1 := decide (wState (Fintype.card State) (r / 2) ≠ 0 ∧ 1 ≤ cp1 ∧ cp1 ≤ p.c)
      let tc1 := if onCell1 then st.comp.actOff + (cp1 - 1) else st.head.tgtCat
      let stNext : KMPSState :=
        { st with
          head := { st.head with
            mode := 7, inPos := ip1, tgtIn := ip1, catPos := tc1, tgtCat := tc1 },
          tour := { st.tour with scanUp := false, scanIdx := r } }
      obtain ⟨cat', inP', catP', scanI', hin', hlen', hcatP', hslice', hout', hreach2, hB2⟩ :=
        ih stNext hp rfl rfl hnode
          (by rw [show stNext.params.wCard = W by rw [hp]; rfl]; dsimp only [stNext]; omega)
          hoff hB1 hip hip htcC htcC (by dsimp only [stNext])
      dsimp only [v] at hlc_step
      refine ⟨cat', inP', catP', scanI', hin', hlen', hcatP', ?_, hout', ?_, ?_⟩
      · rw [hlc_step]; exact hslice'
      · have htot := KMPSReaches.trans (B := B) hreach1 hreach2
        dsimp only [stNext] at htot; simp only [hdown, hlc_step]; exact htot
      · dsimp only [stNext] at hB2; simp only [hdown, hlc_step]; exact hB2

private theorem reaches_tourStep_parent {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot : ℕ}
    (hcTot : kmpsCNeed k (Fintype.card State) dM pM w.length ≤ cTot)
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : st.params = kmpsParams M eS dM pM w)
    (hmode : st.head.mode = 5) (hdiff : st.tour.dir = !st.tour.fwd)
    (hnode : st.tour.node ≤ st.params.wCard)
    (hoff : st.comp.actOff + st.params.c ≤ kmpsCNeed k (Fintype.card State) dM pM w.length)
    (hB : st.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length))
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let p := kmpsParams M eS dM pM w
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    let W := ptmWCard k (Fintype.card State) w.length p.s p.c
    let F := ptmForest M eS w p.s p.c
    let x : LocalCatForest.Vertex W p.c × Bool :=
      ((nodeOf W st.tour.node (by rw [show W = st.params.wCard by rw [hp]; rfl]; exact hnode),
        catSlice cat st.comp.actOff p.c), st.tour.dir)
    let x' := if st.tour.fwd then F.tourNext x else F.tourPrev x
    ∃ (cat' : List Bool) (inP' catP' scanI' : ℕ) (scanU' : Bool) (hin' : inP' < w.length + 2),
      cat'.length = cTot ∧ catP' ≤ cTot ∧
      catSlice cat' st.comp.actOff p.c = LocalCatForest.tourTape x' ∧
      (∀ j < cTot, (j < st.comp.actOff ∨ st.comp.actOff + p.c ≤ j) →
        cat'.getD j false = cat.getD j false) ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := st.tour.ret, inPos := inP', tgtIn := inP',
            catPos := catP', tgtCat := catP' },
          tour := { st.tour with
            node := valOf (LocalCatForest.tourCode x'), dir := x'.2,
            scanUp := scanU', scanIdx := scanI' } }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' hin' cat') ∧
        st'.Bounded B := by
  intro p B W F x x'
  obtain ⟨hn2B, h2WB', _, hcNeed_B, h64⟩ := kmpsParams_bounds M eS dM pM w
  have hpW : p.wCard = W := rfl
  have hpn : p.n = w.length := rfl
  obtain ⟨_, _, htiB, _, htcB⟩ := hB.head_le
  obtain ⟨htnB, htsiB, htrB, htsB, htc2B, htgB, htlrB⟩ := hB.tour_le
  have hal5 := reaches_align M eS dM pM st cat (by omega) hB hin htgtIn hcat htgtCat
  let stA : KMPSState :=
    { st with head := { st.head with inPos := st.head.tgtIn, catPos := st.head.tgtCat } }
  have hBA : stA.Bounded B := hB.with_head_align
  have hbranch : (st.tour.fwd && st.tour.dir) = false ∧ (!st.tour.fwd && !st.tour.dir) = false := by
    cases h : st.tour.fwd <;> simp [hdiff, h]
  by_cases hn0 : st.tour.node = 0
  · let stOut : KMPSState :=
      { stA with
        head := { stA.head with mode := st.tour.ret },
        tour := { st.tour with dir := !st.tour.dir } }
    have hstep5 : (kmpsStepMachine M eS dM pM).macroStep w (kmpsCfg w stA htgtIn cat) =
        kmpsCfg w stOut htgtIn cat := by
      simp [CatalyticStepMachine.macroStep, kmpsStepMachine, kmpsStep, kmpsStepTour, kmpsCfg,
        stA, stOut, hmode, hbranch.1, hbranch.2, hn0, moveInputPos_stay, StepDir.toInt]
    have hx' : x' = ((none, catSlice cat st.comp.actOff p.c), !st.tour.dir) := by
      have hx0 : x = ((none, catSlice cat st.comp.actOff p.c), st.tour.dir) := by
        simp [x, nodeOf, hn0]
      dsimp only [x']; rw [hx0]
      cases h : st.tour.fwd <;>
        simp [h, hdiff, LocalCatForest.tourNext, LocalCatForest.tourPrev,
          LocalCatForest.parentWithIdx]
    refine ⟨cat, st.head.tgtIn, st.head.tgtCat, st.tour.scanIdx, st.tour.scanUp, htgtIn,
      hlenCat, htgtCat, by simp [hx'], fun _ _ _ => rfl, ?_, ?_⟩
    · have heq : stOut = { st with
          head := { st.head with
            mode := st.tour.ret, inPos := st.head.tgtIn, tgtIn := st.head.tgtIn,
            catPos := st.head.tgtCat, tgtCat := st.head.tgtCat },
          tour := { st.tour with
            node := 0, dir := !st.tour.dir,
            scanUp := st.tour.scanUp, scanIdx := st.tour.scanIdx } } := by
        simp [stOut, stA, hn0]
      simpa only [hx', tourCode_eq_proj, valOf, ← heq] using
        hal5.trans (KMPSReaches.kmpsSingle hstep5 hBA htgtCat htgtCat)
    · simpa only [hx', tourCode_eq_proj, valOf] using
        (hBA.with_head_mode htrB).with_tour (Nat.zero_le _) htsiB htrB htsB htc2B htgB htlrB
  · let wCode : Fin W := ⟨st.tour.node - 1, by
      rw [show st.params.wCard = W by rw [hp]; rfl] at hnode; omega⟩
    let ip := wInPos (Fintype.card State) p.n wCode.val
    let cp := wCatPos (Fintype.card State) p.n p.c wCode.val
    let onCell := decide (wState (Fintype.card State) wCode.val ≠ 0 ∧ 1 ≤ cp ∧ cp ≤ p.c)
    let tc := if onCell then st.comp.actOff + (cp - 1) else st.head.tgtCat
    have hoff' : st.comp.actOff + p.c ≤ kmpsCNeed k (Fintype.card State) dM pM w.length := by
      rw [show p = st.params from hp.symm]; exact hoff
    have hip : ip < w.length + 2 := Nat.mod_lt _ (by omega)
    have hipB : ip ≤ B := by omega
    have h2WB : 2 * W ≤ B := by rw [← hpW]; exact h2WB'
    have htcB' : tc ≤ B := by
      dsimp only [tc]; split_ifs with h
      · simp only [onCell, decide_eq_true_eq] at h; omega
      · exact htcB
    have htcC : tc ≤ cTot := by
      dsimp only [tc]; split_ifs with h
      · simp only [onCell, decide_eq_true_eq] at h; omega
      · exact htgtCat
    let st6a : KMPSState :=
      { stA with head := { stA.head with mode := 6, tgtIn := ip, tgtCat := tc } }
    have hstep5 : (kmpsStepMachine M eS dM pM).macroStep w (kmpsCfg w stA htgtIn cat) =
        kmpsCfg w st6a htgtIn cat := by
      simp only [CatalyticStepMachine.macroStep, kmpsStepMachine, kmpsStep, kmpsStepTour, kmpsCfg,
        stA, st6a, hmode, hbranch.1, hbranch.2, hn0, ↓reduceIte, StepDir.toInt]
      simp [hp, wCode, ip, cp, onCell, tc, p, moveInputPos_stay]
    have hB6a : st6a.Bounded B :=
      hBA.with_head ((by decide : 6 ≤ 64).trans h64) htiB hipB htcB htcB'
    have hal6 := reaches_align M eS dM pM st6a cat (by dsimp only [st6a]; decide) hB6a htgtIn hip
      htgtCat htcC
    let st6b : KMPSState := { st6a with head := { st6a.head with inPos := ip, catPos := tc } }
    have hB6b : st6b.Bounded B := hB6a.with_head_align
    have hr_to_6b := (hal5.trans (KMPSReaches.kmpsSingle hstep5 hBA htgtCat htgtCat)).trans
      (by simpa only [st6b] using hal6)
    have hcc := ptmForest_catCell_onCell M eS w p.s p.c wCode x.1.2
    have hsimCat : (if onCell then catalyticTape cat (tc : ℤ) else none) =
        (F.catCell wCode).map x.1.2 :=
      simCat_eq_catCell_map M eS w p.s p.c st.comp.actOff cTot cat hlenCat (by omega) wCode
        st.head.tgtCat
    have hresSpec := ptmStepFlat_forest_spec M eS w p.s p.c wCode ((F.catCell wCode).map x.1.2)
    have hv_eq : nodeOf W st.tour.node
        (by rw [show W = st.params.wCard by rw [hp]; rfl]; exact hnode) = some wCode := by
      simp [nodeOf, hn0, wCode]
    cases hst : F.step wCode ((F.catCell wCode).map x.1.2) with
    | none =>
      rw [hst] at hresSpec
      let stOut : KMPSState :=
        { st6b with
          head := { st6b.head with mode := st.tour.ret },
          tour := { st.tour with dir := !st.tour.dir } }
      have hstep6 : (kmpsStepMachine M eS dM pM).macroStep w (kmpsCfg w st6b hip cat) =
          kmpsCfg w stOut hip cat := by
        simp only [CatalyticStepMachine.macroStep, kmpsStepMachine, kmpsStep, kmpsStepTour,
          kmpsCfg, st6b, st6a, stA, stOut, StepDir.toInt]
        simp only [show ¬(6 = 0) by decide, ↓reduceIte, lt_irrefl, show 6 ≤ 13 by decide,
          show ¬(6 ≤ 4) by decide, show ¬(6 = 5) by decide, hp, inputSymAt_eq_nat,
          ptmFlatNext_eq_proj, ptmFlatFlip_eq_proj]
        have hsimCat' : (if decide (wState (Fintype.card State) (st.tour.node - 1) ≠ 0 ∧
              1 ≤ wCatPos (Fintype.card State) (kmpsParams M eS dM pM w).n
                (kmpsParams M eS dM pM w).c (st.tour.node - 1) ∧
              wCatPos (Fintype.card State) (kmpsParams M eS dM pM w).n
                (kmpsParams M eS dM pM w).c (st.tour.node - 1) ≤ (kmpsParams M eS dM pM w).c) =
              true then catalyticTape cat (tc : ℤ) else none) = (F.catCell wCode).map x.1.2 :=
          hsimCat
        rw [hsimCat']
        have hres' : ((ptmStepFlat M eS (kmpsParams M eS dM pM w).n (kmpsParams M eS dM pM w).s
              (kmpsParams M eS dM pM w).c (kmpsParams M eS dM pM w).pow3 true false
              (st.tour.node - 1) (inputSymAtNat w ip) ((F.catCell wCode).map x.1.2)).1 &&
            decide ((ptmStepFlat M eS (kmpsParams M eS dM pM w).n (kmpsParams M eS dM pM w).s
              (kmpsParams M eS dM pM w).c (kmpsParams M eS dM pM w).pow3 true false
              (st.tour.node - 1) (inputSymAtNat w ip) ((F.catCell wCode).map x.1.2)).2.1 ≤
              (kmpsParams M eS dM pM w).wCard)) = false := hresSpec
        rw [hres']
        simp [moveInputPos_stay]
      have hx' : x' = (x.1, !st.tour.dir) := by
        dsimp only [x']
        have hx0 : x = ((some wCode, x.1.2), st.tour.dir) := Prod.ext (Prod.ext hv_eq rfl) rfl
        rw [hx0]
        cases h : st.tour.fwd <;>
          simp [h, hdiff, LocalCatForest.tourNext, LocalCatForest.tourPrev,
            LocalCatForest.parentWithIdx, hst, x]
      have hnw : st.tour.node ≤ W := by rw [show W = st.params.wCard by rw [hp]; rfl]; exact hnode
      have hvx : valOf x'.1.1 = st.tour.node := by rw [hx']; exact valOf_nodeOf hnw
      refine ⟨cat, ip, tc, st.tour.scanIdx, st.tour.scanUp, hip, hlenCat, htcC,
        by rw [hx', tourTape_eq_proj], fun _ _ _ => rfl, ?_, ?_⟩
      · have heq : stOut = { st with
            head := { st.head with
              mode := st.tour.ret, inPos := ip, tgtIn := ip, catPos := tc, tgtCat := tc },
            tour := { st.tour with
              node := valOf x'.1.1, dir := !st.tour.dir,
              scanUp := st.tour.scanUp, scanIdx := st.tour.scanIdx } } := by
          simp [stOut, st6b, st6a, stA, hvx]
        rw [hx'] at heq
        have htot := hr_to_6b.trans (KMPSReaches.kmpsSingle hstep6 hB6b htcC htcC)
        simp only [hx', tourCode_eq_proj, ← heq]; exact htot
      · have hvx1 : valOf x.1.1 = st.tour.node := valOf_nodeOf hnw
        simp only [hx', tourCode_eq_proj]
        exact (hB6b.with_head_mode htrB).with_tour (by rw [hvx1]; exact htnB) htsiB htrB htsB
          htc2B htgB htlrB
    | some q =>
      rcases q with ⟨nx, fl⟩
      rw [hst] at hresSpec
      let cat1 := if fl then flipBitList cat tc else cat
      let idx := 2 * wCode.val + fl.toNat
      let scan0 := if st.tour.fwd then idx + 1 else idx
      let st7 : KMPSState :=
        { st6b with
          head := { st6b.head with mode := 7 },
          tour := { st.tour with node := valOf nx, scanUp := st.tour.fwd, scanIdx := scan0 } }
      have hstep6 : (kmpsStepMachine M eS dM pM).macroStep w (kmpsCfg w st6b hip cat) =
          kmpsCfg w st7 hip cat1 := by
        simp only [CatalyticStepMachine.macroStep, kmpsStepMachine, kmpsStep, kmpsStepTour,
          kmpsCfg, st6b, st6a, stA, st7, flipCell_catalyticTape_ite, StepDir.toInt]
        simp only [show ¬(6 = 0) by decide, ↓reduceIte, lt_irrefl, show 6 ≤ 13 by decide,
          show ¬(6 ≤ 4) by decide, show ¬(6 = 5) by decide, hp, inputSymAt_eq_nat,
          ptmFlatNext_eq_proj, ptmFlatFlip_eq_proj]
        have hsimCat' : (if decide (wState (Fintype.card State) (st.tour.node - 1) ≠ 0 ∧
              1 ≤ wCatPos (Fintype.card State) (kmpsParams M eS dM pM w).n
                (kmpsParams M eS dM pM w).c (st.tour.node - 1) ∧
              wCatPos (Fintype.card State) (kmpsParams M eS dM pM w).n
                (kmpsParams M eS dM pM w).c (st.tour.node - 1) ≤ (kmpsParams M eS dM pM w).c) =
              true then catalyticTape cat (tc : ℤ) else none) = (F.catCell wCode).map x.1.2 :=
          hsimCat
        rw [hsimCat']
        have hres1 : ptmStepFlat M eS (kmpsParams M eS dM pM w).n (kmpsParams M eS dM pM w).s
              (kmpsParams M eS dM pM w).c (kmpsParams M eS dM pM w).pow3 true false
              (st.tour.node - 1) (inputSymAtNat w ip) ((F.catCell wCode).map x.1.2) =
            (true, valOf nx, fl) := hresSpec.1
        rw [hres1]
        have hcond : (true && decide (valOf nx ≤ (kmpsParams M eS dM pM w).wCard)) = true := by
          rw [show (kmpsParams M eS dM pM w).wCard = W from hpW,
            decide_eq_true (valOf_le nx)]; rfl
        rw [hcond]
        simp [wCode, idx, scan0, cat1, moveInputPos_stay]
      have hscan0_le : scan0 ≤ 2 * W := by
        dsimp only [scan0, idx]
        have hwlt : wCode.val < W := wCode.isLt
        cases st.tour.fwd <;> cases fl <;>
          (simp only [Bool.toNat_false, Bool.toNat_true, ↓reduceIte, Bool.false_eq_true]; omega)
      have hB7 : st7.Bounded B :=
        (hB6b.with_head_mode ((by decide : 7 ≤ 64).trans h64)).with_tour
          (by have : valOf nx ≤ W := valOf_le nx; omega)
          (by omega) htrB htsB htc2B htgB htlrB
      have hfl_on : fl = true → onCell = true := fun hfl => by
        have hcc1 : (F.catCell wCode).isSome = onCell := hcc.1
        rw [← hcc1]; exact F.flip_valid wCode _ nx (hfl ▸ hst)
      obtain ⟨hslice1, hout1⟩ := flipBitList_active_slice M eS w p.s p.c st.comp.actOff cTot cat
        hlenCat (by omega) wCode st.head.tgtCat fl hfl_on
      have hr_to_7 := hr_to_6b.trans (KMPSReaches.kmpsSingle hstep6 hB6b htcC htcC)
      cases hfwd : st.tour.fwd
      · obtain ⟨cat', inP', catP', scanI', hin', hlen', hcatP', hslice', hout', hreach7, hB'⟩ :=
          reaches_tourScan_down M eS dM pM hcTot st7 cat1
            (by rw [length_ite_flipBitList, hlenCat]) hp rfl hfwd
            (by rw [show st7.params.wCard = W by rw [hp]; rfl]; exact valOf_le nx)
            (by rw [show st7.params.wCard = W by rw [hp]; rfl]; exact hscan0_le)
            hoff hB7 hip hip htcC htcC
        have hx' : x' = match F.lastChildBelow (nx, catSlice cat1 st.comp.actOff p.c) idx with
            | some ch => (F.childVertex (nx, catSlice cat1 st.comp.actOff p.c) ch, false)
            | none => ((nx, catSlice cat1 st.comp.actOff p.c), true) := by
          dsimp only [x']
          have hx0 : x = ((some wCode, x.1.2), true) := by
            refine Prod.ext (Prod.ext hv_eq rfl) ?_; dsimp only [x]; rw [hdiff, hfwd]; rfl
          rw [hx0, hfwd]
          have hfl_eq : (if fl then flipBitAt x.1.2 (F.catCell wCode) else x.1.2) =
              catSlice cat1 st.comp.actOff p.c := hslice1.symm
          simp only [Bool.false_eq_true, ↓reduceIte, LocalCatForest.tourPrev,
            LocalCatForest.parentWithIdx, hst, hfl_eq]
          dsimp only [idx]
          cases F.lastChildBelow (nx, catSlice cat1 st.comp.actOff p.c)
            (2 * wCode.val + fl.toNat) <;> rfl
        refine ⟨cat', inP', catP', scanI', false, hin', hlen', hcatP', ?_,
          fun j hj hout => (hout' j hj hout).trans (hout1 j hj hout), ?_, ?_⟩
        · simp only [hx', st7, st6b, st6a, stA, scan0, hfwd, Bool.false_eq_true, ↓reduceIte,
            nodeOf_valOf] at hslice' ⊢; exact hslice'
        · have htot := KMPSReaches.trans (B := B) hr_to_7 hreach7
          simp only [hx', st7, st6b, st6a, stA, scan0, hfwd, Bool.false_eq_true, ↓reduceIte,
            nodeOf_valOf] at htot ⊢; exact htot
        · simp only [hx', st7, st6b, st6a, stA, scan0, hfwd, Bool.false_eq_true, ↓reduceIte,
            nodeOf_valOf] at hB' ⊢; exact hB'
      · obtain ⟨cat', inP', catP', scanI', hin', hlen', hcatP', hslice', hout', hreach7, hB'⟩ :=
          reaches_tourScan_up M eS dM pM hcTot st7 cat1
            (by rw [length_ite_flipBitList, hlenCat]) hp rfl hfwd
            (by rw [show st7.params.wCard = W by rw [hp]; rfl]; exact valOf_le nx)
            (by rw [show st7.params.wCard = W by rw [hp]; rfl]; exact hscan0_le)
            hoff hB7 hip hip htcC htcC
        have hx' : x' =
            match F.firstChildFrom (nx, catSlice cat1 st.comp.actOff p.c) (idx + 1) with
            | some ch => (F.childVertex (nx, catSlice cat1 st.comp.actOff p.c) ch, true)
            | none => ((nx, catSlice cat1 st.comp.actOff p.c), false) := by
          dsimp only [x']
          have hx0 : x = ((some wCode, x.1.2), false) := by
            refine Prod.ext (Prod.ext hv_eq rfl) ?_; dsimp only [x]; rw [hdiff, hfwd]; rfl
          rw [hx0, hfwd]
          have hfl_eq : (if fl then flipBitAt x.1.2 (F.catCell wCode) else x.1.2) =
              catSlice cat1 st.comp.actOff p.c := hslice1.symm
          simp only [↓reduceIte, LocalCatForest.tourNext, LocalCatForest.parentWithIdx, hst,
            hfl_eq]
          dsimp only [idx]
          cases F.firstChildFrom (nx, catSlice cat1 st.comp.actOff p.c)
            (2 * wCode.val + fl.toNat + 1) <;> rfl
        refine ⟨cat', inP', catP', scanI', true, hin', hlen', hcatP', ?_,
          fun j hj hout => (hout' j hj hout).trans (hout1 j hj hout), ?_, ?_⟩
        · simp only [hx', st7, st6b, st6a, stA, scan0, hfwd, ↓reduceIte,
            nodeOf_valOf] at hslice' ⊢; exact hslice'
        · have htot := KMPSReaches.trans (B := B) hr_to_7 hreach7
          simp only [hx', st7, st6b, st6a, stA, scan0, hfwd, ↓reduceIte,
            nodeOf_valOf] at htot ⊢; exact htot
        · simp only [hx', st7, st6b, st6a, stA, scan0, hfwd, ↓reduceIte,
            nodeOf_valOf] at hB' ⊢; exact hB'

/-- Complete single reversible Euler-tour step (`modes 5..8`): from `mode = 5`, computes exact
`F.tourNext` (when `fwd = true`) or `F.tourPrev` (when `fwd = false`) on slice `[actOff..+c)`,
leaving all bits outside `[actOff..+c)` unchanged and returning to `mode = tour.ret`. -/
theorem reaches_tourStep {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot : ℕ}
    (hcTot : kmpsCNeed k (Fintype.card State) dM pM w.length ≤ cTot)
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : st.params = kmpsParams M eS dM pM w)
    (hmode : st.head.mode = 5) (hnode : st.tour.node ≤ st.params.wCard)
    (hoff : st.comp.actOff + st.params.c ≤ kmpsCNeed k (Fintype.card State) dM pM w.length)
    (hB : st.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length))
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let p := kmpsParams M eS dM pM w
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    let W := ptmWCard k (Fintype.card State) w.length p.s p.c
    let F := ptmForest M eS w p.s p.c
    let x : LocalCatForest.Vertex W p.c × Bool :=
      ((nodeOf W st.tour.node (by rw [show W = st.params.wCard by rw [hp]; rfl]; exact hnode),
        catSlice cat st.comp.actOff p.c), st.tour.dir)
    let x' := if st.tour.fwd then F.tourNext x else F.tourPrev x
    ∃ (cat' : List Bool) (inP' catP' scanI' : ℕ) (scanU' : Bool) (hin' : inP' < w.length + 2),
      cat'.length = cTot ∧ catP' ≤ cTot ∧
      catSlice cat' st.comp.actOff p.c = LocalCatForest.tourTape x' ∧
      (∀ j < cTot, (j < st.comp.actOff ∨ st.comp.actOff + p.c ≤ j) →
        cat'.getD j false = cat.getD j false) ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := st.tour.ret, inPos := inP', tgtIn := inP',
            catPos := catP', tgtCat := catP' },
          tour := { st.tour with
            node := valOf (LocalCatForest.tourCode x'), dir := x'.2,
            scanUp := scanU', scanIdx := scanI' } }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' hin' cat') ∧
        st'.Bounded B := by
  intro p B W F x x'
  obtain ⟨_, h2WB', _, _, h64⟩ := kmpsParams_bounds M eS dM pM w
  have hpW : p.wCard = W := rfl
  obtain ⟨htnB, _, htrB, htsB, htc2B, htgB, htlrB⟩ := hB.tour_le
  rcases hfwd : st.tour.fwd with _ | _ <;> rcases hdir : st.tour.dir with _ | _
  · have hal5 := reaches_align M eS dM pM st cat (by omega) hB hin htgtIn hcat htgtCat
    let stA : KMPSState :=
      { st with head := { st.head with inPos := st.head.tgtIn, catPos := st.head.tgtCat } }
    let st7 : KMPSState :=
      { stA with
        head := { stA.head with mode := 7 },
        tour := { st.tour with scanUp := false, scanIdx := 2 * W } }
    have hstep5 : (kmpsStepMachine M eS dM pM).macroStep w (kmpsCfg w stA htgtIn cat) =
        kmpsCfg w st7 htgtIn cat := by
      have hpW' : (kmpsParams M eS dM pM w).wCard = W := rfl
      simp [CatalyticStepMachine.macroStep, kmpsStepMachine, kmpsStep, kmpsStepTour, kmpsCfg,
        stA, st7, hmode, hfwd, hdir, hp, hpW', moveInputPos_stay, StepDir.toInt]
    have hB7 : st7.Bounded B :=
      (hB.with_head_align.with_head_mode ((by decide : 7 ≤ 64).trans h64)).with_tour htnB
        (by rw [← hpW]; exact h2WB') htrB htsB htc2B htgB htlrB
    obtain ⟨cat', inP', catP', scanI', hin', hlen', hcatP', hslice', hout', hreach7, hB'⟩ :=
      reaches_tourScan_down M eS dM pM hcTot st7 cat hlenCat hp rfl rfl hnode
        (by rw [show st7.params.wCard = W by rw [hp]; rfl]) hoff hB7 htgtIn htgtIn htgtCat htgtCat
    have hx' : x' = match F.lastChildBelow x.1 (2 * W) with
        | some ch => (F.childVertex x.1 ch, false)
        | none => (x.1, true) := by
      dsimp only [x', x]; rw [hfwd, hdir]; simp only [Bool.false_eq_true, ↓reduceIte,
        LocalCatForest.tourPrev]
      cases F.lastChildBelow (nodeOf W st.tour.node
        (by rw [show W = st.params.wCard by rw [hp]; rfl]; exact hnode),
        catSlice cat st.comp.actOff p.c) (2 * W) <;> rfl
    refine ⟨cat', inP', catP', scanI', false, hin', hlen', hcatP', ?_, hout', ?_, ?_⟩
    · simp only [hx', st7, stA] at hslice' ⊢; exact hslice'
    · have htot := KMPSReaches.trans (B := B)
        (hal5.trans (KMPSReaches.kmpsSingle hstep5 hB.with_head_align htgtCat htgtCat)) hreach7
      simp only [hx', st7, stA] at htot ⊢; exact htot
    · simp only [hx', st7, stA] at hB' ⊢; exact hB'
  · exact reaches_tourStep_parent M eS dM pM hcTot st cat hlenCat hp hmode (by simp [hfwd, hdir])
      hnode hoff hB hin htgtIn hcat htgtCat
  · exact reaches_tourStep_parent M eS dM pM hcTot st cat hlenCat hp hmode (by simp [hfwd, hdir])
      hnode hoff hB hin htgtIn hcat htgtCat
  · have hal5 := reaches_align M eS dM pM st cat (by omega) hB hin htgtIn hcat htgtCat
    let stA : KMPSState :=
      { st with head := { st.head with inPos := st.head.tgtIn, catPos := st.head.tgtCat } }
    let st7 : KMPSState :=
      { stA with
        head := { stA.head with mode := 7 },
        tour := { st.tour with scanUp := true, scanIdx := 0 } }
    have hstep5 : (kmpsStepMachine M eS dM pM).macroStep w (kmpsCfg w stA htgtIn cat) =
        kmpsCfg w st7 htgtIn cat := by
      simp [CatalyticStepMachine.macroStep, kmpsStepMachine, kmpsStep, kmpsStepTour, kmpsCfg,
        stA, st7, hmode, hfwd, hdir, moveInputPos_stay, StepDir.toInt]
    have hB7 : st7.Bounded B :=
      (hB.with_head_align.with_head_mode ((by decide : 7 ≤ 64).trans h64)).with_tour htnB
        (Nat.zero_le _) htrB htsB htc2B htgB htlrB
    obtain ⟨cat', inP', catP', scanI', hin', hlen', hcatP', hslice', hout', hreach7, hB'⟩ :=
      reaches_tourScan_up M eS dM pM hcTot st7 cat hlenCat hp rfl rfl hnode (Nat.zero_le _)
        hoff hB7 htgtIn htgtIn htgtCat htgtCat
    have hx' : x' = match F.firstChildFrom x.1 0 with
        | some ch => (F.childVertex x.1 ch, true)
        | none => (x.1, false) := by
      dsimp only [x', x]; rw [hfwd, hdir]; simp only [↓reduceIte, LocalCatForest.tourNext]
      cases F.firstChildFrom (nodeOf W st.tour.node
        (by rw [show W = st.params.wCard by rw [hp]; rfl]; exact hnode),
        catSlice cat st.comp.actOff p.c) 0 <;> rfl
    refine ⟨cat', inP', catP', scanI', true, hin', hlen', hcatP', ?_, hout', ?_, ?_⟩
    · simp only [hx', st7, stA] at hslice' ⊢; exact hslice'
    · have htot := KMPSReaches.trans (B := B)
        (hal5.trans (KMPSReaches.kmpsSingle hstep5 hB.with_head_align htgtCat htgtCat)) hreach7
      simp only [hx', st7, stA] at htot ⊢; exact htot
    · simp only [hx', st7, stA] at hB' ⊢; exact hB'

/-- Fixed-length Euler-tour walk (`mode 9`): performs `goal - steps` forward or backward tour steps
and returns to `mode = tour.loopRet`. -/
theorem reaches_tourWalkN {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot : ℕ}
    (hcTot : kmpsCNeed k (Fintype.card State) dM pM w.length ≤ cTot)
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : st.params = kmpsParams M eS dM pM w)
    (hmode : st.head.mode = 9) (hnode : st.tour.node ≤ st.params.wCard)
    (hsteps : st.tour.steps ≤ st.tour.goal)
    (hoff : st.comp.actOff + st.params.c ≤ kmpsCNeed k (Fintype.card State) dM pM w.length)
    (hB : st.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length))
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let p := kmpsParams M eS dM pM w
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    let W := ptmWCard k (Fintype.card State) w.length p.s p.c
    let F := ptmForest M eS w p.s p.c
    let x : LocalCatForest.Vertex W p.c × Bool :=
      ((nodeOf W st.tour.node (by rw [show W = st.params.wCard by rw [hp]; rfl]; exact hnode),
        catSlice cat st.comp.actOff p.c), st.tour.dir)
    let x' := (if st.tour.fwd then F.tourNext else F.tourPrev)^[st.tour.goal - st.tour.steps] x
    ∃ (cat' : List Bool) (inP' catP' scanI' ret' : ℕ) (scanU' : Bool) (hin' : inP' < w.length + 2),
      cat'.length = cTot ∧ catP' ≤ cTot ∧
      catSlice cat' st.comp.actOff p.c = LocalCatForest.tourTape x' ∧
      (∀ j < cTot, (j < st.comp.actOff ∨ st.comp.actOff + p.c ≤ j) →
        cat'.getD j false = cat.getD j false) ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := st.tour.loopRet, inPos := inP', tgtIn := inP',
            catPos := catP', tgtCat := catP' },
          tour := { st.tour with
            node := valOf (LocalCatForest.tourCode x'), dir := x'.2, scanUp := scanU',
            scanIdx := scanI', ret := ret', steps := st.tour.goal } }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' hin' cat') ∧
        st'.Bounded B := by
  intro p B W F
  obtain ⟨_, _, _, _, _, _, _, _, h64, _, _, _, _, _, _, _⟩ := kmpsParams_props M eS dM pM w
  generalize hrem : st.tour.goal - st.tour.steps = rem
  induction rem generalizing st cat hin htgtIn hcat htgtCat with
  | zero =>
    have hge : ¬ st.tour.steps < st.tour.goal := by omega
    have heq : st.tour.steps = st.tour.goal := by omega
    have hal := reaches_align M eS dM pM st cat (by omega) hB hin htgtIn hcat htgtCat
    let stA : KMPSState :=
      { st with head := { st.head with inPos := st.head.tgtIn, catPos := st.head.tgtCat } }
    let stOut : KMPSState := { stA with head := { stA.head with mode := st.tour.loopRet } }
    have hstep9 : (kmpsStepMachine M eS dM pM).macroStep w (kmpsCfg w stA htgtIn cat) =
        kmpsCfg w stOut htgtIn cat := by
      simp [CatalyticStepMachine.macroStep, kmpsStepMachine, kmpsStep, kmpsStepTour, kmpsCfg,
        stA, stOut, hmode, hge, moveInputPos_stay, StepDir.toInt]
    have hBOut : stOut.Bounded B := hB.with_head_align.with_head_mode hB.tour_le.2.2.2.2.2.2
    have hnw : st.tour.node ≤ W := by rw [show W = st.params.wCard by rw [hp]; rfl]; exact hnode
    have hstEq : stOut = { st with
        head := { st.head with
          mode := st.tour.loopRet, inPos := st.head.tgtIn, tgtIn := st.head.tgtIn,
          catPos := st.head.tgtCat, tgtCat := st.head.tgtCat },
        tour := { st.tour with
          node := valOf (nodeOf W st.tour.node hnw),
          dir := st.tour.dir, scanUp := st.tour.scanUp, scanIdx := st.tour.scanIdx,
          ret := st.tour.ret, steps := st.tour.goal } } := by
      have hv : valOf (nodeOf W st.tour.node hnw) = st.tour.node := valOf_nodeOf hnw
      rcases st with ⟨hd, pr, co, ⟨fw, nd, dr, su, si, rt, sp, cn, gl, lr⟩, bs, q, sr, pw, rp⟩
      dsimp only [stOut, stA] at heq hv ⊢
      rw [hv, heq]
    refine ⟨cat, st.head.tgtIn, st.head.tgtCat, st.tour.scanIdx, st.tour.ret, st.tour.scanUp,
      htgtIn, hlenCat, htgtCat, by simp, fun _ _ _ => rfl, ?_, ?_⟩
    · simpa only [Function.iterate_zero_apply, tourCode_eq_proj, ← hstEq] using
        hal.trans (KMPSReaches.kmpsSingle hstep9 hB.with_head_align htgtCat htgtCat)
    · simpa only [Function.iterate_zero_apply, tourCode_eq_proj, ← hstEq] using hBOut
  | succ r ih =>
    obtain ⟨htnB, htsiB, _, _, htc2B, htgB, htlrB⟩ := hB.tour_le
    have hlt : st.tour.steps < st.tour.goal := by omega
    have hal := reaches_align M eS dM pM st cat (by omega) hB hin htgtIn hcat htgtCat
    let stA : KMPSState :=
      { st with head := { st.head with inPos := st.head.tgtIn, catPos := st.head.tgtCat } }
    let st5 : KMPSState :=
      { stA with
        head := { stA.head with mode := 5 },
        tour := { st.tour with steps := st.tour.steps + 1, ret := 9 } }
    have hstep9 : (kmpsStepMachine M eS dM pM).macroStep w (kmpsCfg w stA htgtIn cat) =
        kmpsCfg w st5 htgtIn cat := by
      simp [CatalyticStepMachine.macroStep, kmpsStepMachine, kmpsStep, kmpsStepTour, kmpsCfg,
        stA, st5, hmode, hlt, moveInputPos_stay, StepDir.toInt]
    have hB5 : st5.Bounded B :=
      (hB.with_head_align.with_head_mode ((by decide : 5 ≤ 64).trans h64)).with_tour htnB htsiB
        ((by decide : 9 ≤ 64).trans h64) (by omega) htc2B htgB htlrB
    obtain ⟨cat1, inP1, catP1, scanI1, scanU1, hin1, hlen1, hcatP1, hslice1, hout1, hreach5, hB1⟩ :=
      reaches_tourStep M eS dM pM hcTot st5 cat hlenCat hp rfl hnode hoff hB5 htgtIn htgtIn
        htgtCat htgtCat
    let x0 : LocalCatForest.Vertex W p.c × Bool :=
      ((nodeOf W st.tour.node (by rw [show W = st.params.wCard by rw [hp]; rfl]; exact hnode),
        catSlice cat st.comp.actOff p.c), st.tour.dir)
    let x1 : LocalCatForest.Vertex W p.c × Bool :=
      if st.tour.fwd then F.tourNext x0 else F.tourPrev x0
    let st9_next : KMPSState :=
      { st5 with
        head := { st5.head with
          mode := 9, inPos := inP1, tgtIn := inP1, catPos := catP1, tgtCat := catP1 },
        tour := { st5.tour with
          node := valOf x1.1.1, dir := x1.2, scanUp := scanU1, scanIdx := scanI1 } }
    have hiter : (if st.tour.fwd then F.tourNext else F.tourPrev)^[r + 1] x0 =
        (if st.tour.fwd then F.tourNext else F.tourPrev)^[r] x1 := by
      rw [Function.iterate_succ_apply]; dsimp only [x1]; cases st.tour.fwd <;> rfl
    dsimp only [x0] at hiter
    obtain ⟨cat', inP', catP', scanI', ret', scanU', hin', hlen', hcatP', hslice', hout',
      hreach2, hB2⟩ :=
      ih st9_next cat1 hlen1 hp rfl
        (by rw [show st9_next.params.wCard = W by rw [hp]; rfl]
            dsimp only [st9_next]; exact valOf_le _)
        (by dsimp only [st9_next, st5]; omega) hoff hB1 hin1 hin1 hcatP1 hcatP1
        (by dsimp only [st9_next, st5]; omega)
    have hslice1' : catSlice cat1 st.comp.actOff p.c = x1.1.2 := by
      simpa only [st5, stA, x1, x0, tourTape_eq_proj] using hslice1
    have hx1_eta : ((nodeOf W st9_next.tour.node
        (by rw [show W = st9_next.params.wCard by rw [hp]; rfl]
            dsimp only [st9_next, st5]
            rw [show st.params.wCard = W by rw [hp]; rfl]
            exact valOf_le _),
        catSlice cat1 st9_next.comp.actOff p.c), st9_next.tour.dir) = x1 := by
      dsimp only [st9_next, st5, stA]; rw [nodeOf_valOf, hslice1']
    refine ⟨cat', inP', catP', scanI', ret', scanU', hin', hlen', hcatP', ?_,
      fun j hj hout => (hout' j hj hout).trans (hout1 j hj hout), ?_, ?_⟩
    · simp only [hiter, hx1_eta, st9_next, st5, stA] at hslice' ⊢
      exact hslice'
    · have htot := KMPSReaches.trans (B := B)
        ((hal.trans (KMPSReaches.kmpsSingle hstep9 hB.with_head_align htgtCat htgtCat)).trans
          hreach5) hreach2
      simp only [hiter, hx1_eta, st9_next, st5, stA] at htot ⊢
      exact htot
    · simp only [hiter, hx1_eta, st9_next, st5, stA] at hB2 ⊢
      exact hB2

/-- Tree-size test (`mode 10`): walks forward from `((none, σ), true)` up to `2 * K` steps;
if `|treeFinset σ| < K`, stops at `steps = 2 * |treeFinset σ| < 2 * K` restoring `cat` bit-for-bit;
otherwise stops at `steps = 2 * K` at `F.tourNext^[2 * K] ((none, σ), true)`. -/
theorem reaches_sizeTest {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot : ℕ}
    (hcTot : kmpsCNeed k (Fintype.card State) dM pM w.length ≤ cTot)
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : st.params = kmpsParams M eS dM pM w)
    (hmode : st.head.mode = 10) (hfwd : st.tour.fwd = true)
    (hn0 : st.tour.node = 0) (hd0 : st.tour.dir = true)
    (hs0 : st.tour.steps = 0) (hgoal : st.tour.goal = 2 * st.params.kThr)
    (hoff : st.comp.actOff + st.params.c ≤ kmpsCNeed k (Fintype.card State) dM pM w.length)
    (hB : st.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length))
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let p := kmpsParams M eS dM pM w
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    let F := ptmForest M eS w p.s p.c
    let σ := catSlice cat st.comp.actOff p.c
    let T := min (2 * (F.treeFinset σ).card) (2 * p.kThr)
    let x' := F.tourNext^[T] ((none, σ), true)
    ∃ (cat' : List Bool) (inP' catP' scanI' ret' : ℕ) (scanU' : Bool) (hin' : inP' < w.length + 2),
      cat'.length = cTot ∧ catP' ≤ cTot ∧
      catSlice cat' st.comp.actOff p.c = LocalCatForest.tourTape x' ∧
      (∀ j < cTot, (j < st.comp.actOff ∨ st.comp.actOff + p.c ≤ j) →
        cat'.getD j false = cat.getD j false) ∧
      ((F.treeFinset σ).card < p.kThr → cat' = cat) ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := st.tour.loopRet, inPos := inP', tgtIn := inP',
            catPos := catP', tgtCat := catP' },
          tour := { st.tour with
            node := valOf (LocalCatForest.tourCode x'), dir := x'.2, scanUp := scanU',
            scanIdx := scanI', ret := ret', steps := T } }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' hin' cat') ∧
        st'.Bounded B := by
  intro p B F σ T x'
  obtain ⟨_, _, _, _, _, _, _, _, h64, _, _, _, _, _, _, _⟩ := kmpsParams_props M eS dM pM w
  have hNpos : 0 < (F.treeFinset σ).card :=
    Finset.card_pos.mpr ⟨_, F.mem_treeFinset.mpr (F.root_inTree σ)⟩
  have hloop : ∀ r ≤ T,
      let xR := F.tourNext^[r] ((none, σ), true)
      ∃ (catR : List Bool) (inR catRPos scanI retR : ℕ) (scanU : Bool) (hinR : inR < w.length + 2),
        catR.length = cTot ∧ catRPos ≤ cTot ∧
        catSlice catR st.comp.actOff p.c = xR.1.2 ∧
        (∀ j < cTot, (j < st.comp.actOff ∨ st.comp.actOff + p.c ≤ j) →
          catR.getD j false = cat.getD j false) ∧
        let stR : KMPSState :=
          { st with
            head := { st.head with
              mode := 10, inPos := inR, tgtIn := inR, catPos := catRPos, tgtCat := catRPos },
            tour := { st.tour with
              node := valOf xR.1.1, dir := xR.2, scanUp := scanU, scanIdx := scanI,
              ret := retR, steps := r } }
        KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w stR hinR catR) ∧
          stR.Bounded B := by
    intro r
    induction r with
    | zero =>
      intro _
      have hal := reaches_align M eS dM pM st cat (by omega) hB hin htgtIn hcat htgtCat
      have hstEq : { st with head := { st.head with
          inPos := st.head.tgtIn, catPos := st.head.tgtCat } } =
          { st with
            head := { st.head with
              mode := 10, inPos := st.head.tgtIn, tgtIn := st.head.tgtIn,
              catPos := st.head.tgtCat, tgtCat := st.head.tgtCat },
            tour := { st.tour with
              node := 0, dir := true, scanUp := st.tour.scanUp, scanIdx := st.tour.scanIdx,
              ret := st.tour.ret, steps := 0 } } := by
        rcases st with ⟨⟨m, ip, ti, cp, tc⟩, pr, co, ⟨fw, nd, dr, su, si, rt, sp, cn, gl, lr⟩,
          bs, q, sr, pw, rp⟩
        dsimp only at hmode hn0 hd0 hs0; subst hmode; subst hn0; subst hd0; subst hs0; rfl
      refine ⟨cat, st.head.tgtIn, st.head.tgtCat, st.tour.scanIdx, st.tour.ret, st.tour.scanUp,
        htgtIn, hlenCat, htgtCat, rfl, fun _ _ _ => rfl, ?_, ?_⟩
      · simpa only [Function.iterate_zero_apply, valOf, ← hstEq] using hal
      · simpa only [Function.iterate_zero_apply, valOf, ← hstEq] using hB.with_head_align
    | succ r ih =>
      intro hr
      obtain ⟨catR, inR, catRPos, scanI, retR, scanU, hinR, hlenR, hcatR, hsliceR, houtR,
        hreachR, hBR⟩ := ih (by omega)
      set xR := F.tourNext^[r] ((none, σ), true)
      let stR : KMPSState :=
        { st with
          head := { st.head with
            mode := 10, inPos := inR, tgtIn := inR, catPos := catRPos, tgtCat := catRPos },
          tour := { st.tour with
            node := valOf xR.1.1, dir := xR.2, scanUp := scanU, scanIdx := scanI,
            ret := retR, steps := r } }
      have hnotRet : (decide (0 < r) && decide (valOf xR.1.1 = 0) && xR.2) = false := by
        by_cases hr0 : r = 0
        · simp [hr0]
        · have hne := F.tourNext_ne_root_true (τ := σ) (show 0 < r by omega)
            (show r < 2 * (F.treeFinset σ).card by dsimp only [T] at hr; omega)
          by_cases hn : xR.1.1 = none
          · have hd : xR.2 = false := Bool.eq_false_iff.mpr fun h => hne ⟨hn, h⟩
            simp [hd]
          · have hv : valOf xR.1.1 ≠ 0 := by cases h : xR.1.1 with
              | none => exact absurd h hn
              | some _ => simp [valOf]
            simp [hv]
      have hltGoal : r < st.tour.goal := by
        rw [hgoal, hp]; dsimp only [T, p] at hr ⊢; omega
      let st5 : KMPSState :=
        { stR with
          head := { stR.head with mode := 5 },
          tour := { stR.tour with steps := r + 1, ret := 10 } }
      have hstep10 : (kmpsStepMachine M eS dM pM).macroStep w (kmpsCfg w stR hinR catR) =
          kmpsCfg w st5 hinR catR := by
        simp [CatalyticStepMachine.macroStep, kmpsStepMachine, kmpsStep, kmpsStepTour, kmpsCfg,
          stR, st5, hnotRet, hltGoal, moveInputPos_stay, StepDir.toInt]
      obtain ⟨htnB, htsiB, _, _, htc2B, htgB, htlrB⟩ := hBR.tour_le
      have hB5 : st5.Bounded B :=
        (hBR.with_head_mode ((by decide : 5 ≤ 64).trans h64)).with_tour htnB htsiB
          ((by decide : 10 ≤ 64).trans h64) (by dsimp only [stR] at htgB; omega) htc2B htgB htlrB
      have hnode5 : st5.tour.node ≤ st5.params.wCard := by
        dsimp only [st5, stR]
        rw [show st.params.wCard = ptmWCard k (Fintype.card State) w.length p.s p.c by rw [hp]; rfl]
        exact valOf_le xR.1.1
      obtain ⟨cat1, in1, cat1Pos, scanI1, scanU1, hin1, hlen1, hcat1, hslice1, hout1,
        hreach5, hB1⟩ := reaches_tourStep M eS dM pM hcTot st5 catR hlenR hp rfl hnode5 hoff hB5
        hinR hinR hcatR hcatR
      have hnext : F.tourNext xR = F.tourNext^[r + 1] ((none, σ), true) :=
        (Function.iterate_succ_apply' F.tourNext r _).symm
      have hst5x : ((nodeOf (ptmWCard k (Fintype.card State) w.length p.s p.c) st5.tour.node
          (by rw [show ptmWCard k (Fintype.card State) w.length p.s p.c = st5.params.wCard by
            rw [hp]; rfl]; exact hnode5), catSlice catR st5.comp.actOff p.c), st5.tour.dir) =
          xR := by
        dsimp only [st5, stR]; rw [nodeOf_valOf, hsliceR]
      dsimp only [p, F, σ] at hst5x hnext
      refine ⟨cat1, in1, cat1Pos, scanI1, 10, scanU1, hin1, hlen1, hcat1, ?_,
        fun j hj hout => (hout1 j hj hout).trans (houtR j hj hout), ?_, ?_⟩
      · dsimp only [p, F, σ]
        simp only [st5, stR, hfwd, ↓reduceIte, hst5x, hnext] at hslice1 ⊢; exact hslice1
      · have htot := KMPSReaches.trans (B := B)
          (hreachR.trans (KMPSReaches.kmpsSingle hstep10 hBR hcatR hcatR)) hreach5
        dsimp only [p, F, σ] at htot ⊢
        simp only [st5, stR, hfwd, ↓reduceIte, hst5x, hnext] at htot ⊢; exact htot
      · dsimp only [p, F, σ]
        simp only [st5, stR, hfwd, ↓reduceIte, hst5x, hnext] at hB1 ⊢; exact hB1
  obtain ⟨cat', inP', catP', scanI', ret', scanU', hin', hlen', hcatP', hslice', hout',
    hreachT, hBT⟩ := hloop T le_rfl
  let stT : KMPSState :=
    { st with
      head := { st.head with
        mode := 10, inPos := inP', tgtIn := inP', catPos := catP', tgtCat := catP' },
      tour := { st.tour with
        node := valOf x'.1.1, dir := x'.2, scanUp := scanU', scanIdx := scanI',
        ret := ret', steps := T } }
  let stOut : KMPSState := { stT with head := { stT.head with mode := st.tour.loopRet } }
  have hstop : (decide (0 < T) && decide (valOf x'.1.1 = 0) && x'.2) = true ∨
      ¬ T < st.tour.goal := by
    by_cases hsm : (F.treeFinset σ).card < p.kThr
    · left
      have hTeq : T = 2 * (F.treeFinset σ).card := by dsimp only [T]; omega
      have hx_eq : x' = ((none, σ), true) := by
        dsimp only [x']; rw [hTeq]; exact (F.tourNext_tree_spec σ).1
      simp [hx_eq, valOf, hTeq, hNpos]
    · right; rw [hgoal, hp]; dsimp only [T, p] at hsm ⊢; omega
  have hstepEnd : (kmpsStepMachine M eS dM pM).macroStep w (kmpsCfg w stT hin' cat') =
      kmpsCfg w stOut hin' cat' := by
    rcases hstop with h1 | h2
    · simp [CatalyticStepMachine.macroStep, kmpsStepMachine, kmpsStep, kmpsStepTour, kmpsCfg,
        stT, stOut, h1, moveInputPos_stay, StepDir.toInt]
    · simp [CatalyticStepMachine.macroStep, kmpsStepMachine, kmpsStep, kmpsStepTour, kmpsCfg,
        stT, stOut, h2, moveInputPos_stay, StepDir.toInt]
  have hrest : (F.treeFinset σ).card < p.kThr → cat' = cat := fun hsm => by
    have hTeq : T = 2 * (F.treeFinset σ).card := by dsimp only [T]; omega
    have hx_eq : x' = ((none, σ), true) := by
      dsimp only [x']; rw [hTeq]; exact (F.tourNext_tree_spec σ).1
    exact list_eq_of_slice_and_outside hlenCat hlen'
      (by rw [hslice']; dsimp only [x'] at hx_eq; rw [hx_eq]) hout'
  exact ⟨cat', inP', catP', scanI', ret', scanU', hin', hlen', hcatP', hslice', hout', hrest,
    hreachT.trans (KMPSReaches.kmpsSingle hstepEnd hBT hcatP' hcatP'),
    hBT.with_head_mode hB.tour_le.2.2.2.2.2.2⟩

private theorem findRank_stop_exists {W c : ℕ} (F : LocalCatForest W c) (σ : Fin c → Bool)
    {goal K : ℕ} (hgoal : goal ≤ K)
    (hsmallOrLt : goal < (F.treeFinset σ).card ∨ (F.treeFinset σ).card < K) :
    ∃ T ≤ 2 * K,
      T ≤ 2 * (F.treeFinset σ).card ∧
      (∀ r < T, ¬((F.tourNext^[r] ((none, σ), true)).2 = true ∧
          F.enterCount ((none, σ), true) r = goal) ∧
        ¬(0 < r ∧ (F.tourNext^[r] ((none, σ), true)).1.1 = none ∧
          (F.tourNext^[r] ((none, σ), true)).2 = true)) ∧
      ((goal < (F.treeFinset σ).card ∧ T < 2 * (F.treeFinset σ).card ∧
          (F.tourNext^[T] ((none, σ), true)).2 = true ∧
          F.enterCount ((none, σ), true) T = goal) ∨
       ((F.treeFinset σ).card ≤ goal ∧ T = 2 * (F.treeFinset σ).card)) := by
  have hNpos : 0 < (F.treeFinset σ).card :=
    Finset.card_pos.mpr ⟨_, F.mem_treeFinset.mpr (F.root_inTree σ)⟩
  by_cases hlt : goal < (F.treeFinset σ).card
  · obtain ⟨t, ⟨ht, hdir, hcnt⟩, huniq⟩ := F.existsUnique_tourStep_of_rank σ hlt
    have ht_le : t ≤ 2 * K := by
      have := F.step_le_two_mul_enterCount ht hdir
      rw [hcnt] at this; omega
    refine ⟨t, ht_le, ht.le, fun r hr => ⟨fun ⟨hd', hc'⟩ => ?_, fun ⟨hr0, hn', hd'⟩ => ?_⟩,
      Or.inl ⟨hlt, ht, hdir, hcnt⟩⟩
    · have := huniq r ⟨by omega, hd', hc'⟩; omega
    · exact F.tourNext_ne_root_true hr0 (by omega) ⟨hn', hd'⟩
  · have hsm : (F.treeFinset σ).card < K := hsmallOrLt.resolve_left hlt
    refine ⟨2 * (F.treeFinset σ).card, by omega, le_rfl, fun r hr => ⟨fun ⟨hd', hc'⟩ => ?_,
      fun ⟨hr0, hn', hd'⟩ => F.tourNext_ne_root_true hr0 hr ⟨hn', hd'⟩⟩,
      Or.inr ⟨by omega, rfl⟩⟩
    have hle := F.enterCount_mono ((none, σ), true)
      (show r ≤ 2 * (F.treeFinset σ).card - 1 by omega)
    rw [F.enterCount_full_tree] at hle
    omega

/-- Pre-order rank finder (`modes 11..12`): walks forward from `((none, σ), true)` looking for
discovery rank `goal ≤ K`. -/
theorem reaches_findRank {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot : ℕ}
    (hcTot : kmpsCNeed k (Fintype.card State) dM pM w.length ≤ cTot)
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : st.params = kmpsParams M eS dM pM w)
    (hmode : st.head.mode = 11) (hfwd : st.tour.fwd = true)
    (hn0 : st.tour.node = 0) (hd0 : st.tour.dir = true)
    (hs0 : st.tour.steps = 0) (hc0 : st.tour.cnt = 0)
    (hgoal : st.tour.goal ≤ st.params.kThr)
    (hsmallOrLt : st.tour.goal < ((ptmForest M eS w st.params.s st.params.c).treeFinset
      (catSlice cat st.comp.actOff st.params.c)).card ∨
      ((ptmForest M eS w st.params.s st.params.c).treeFinset
        (catSlice cat st.comp.actOff st.params.c)).card < st.params.kThr)
    (hoff : st.comp.actOff + st.params.c ≤ kmpsCNeed k (Fintype.card State) dM pM w.length)
    (hB : st.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length))
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let p := kmpsParams M eS dM pM w
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    let F := ptmForest M eS w p.s p.c
    let σ := catSlice cat st.comp.actOff p.c
    ∃ (T cnt' : ℕ) (cat' : List Bool) (inP' catP' scanI' ret' : ℕ) (scanU' : Bool)
      (hin' : inP' < w.length + 2),
      let x' := F.tourNext^[T] ((none, σ), true)
      T ≤ 2 * p.kThr ∧ cat'.length = cTot ∧ catP' ≤ cTot ∧
      catSlice cat' st.comp.actOff p.c = LocalCatForest.tourTape x' ∧
      (∀ j < cTot, (j < st.comp.actOff ∨ st.comp.actOff + p.c ≤ j) →
        cat'.getD j false = cat.getD j false) ∧
      (st.tour.goal < (F.treeFinset σ).card →
        T < 2 * (F.treeFinset σ).card ∧ x'.2 = true ∧
        F.enterCount ((none, σ), true) T = st.tour.goal ∧ cnt' = st.tour.goal) ∧
      ((F.treeFinset σ).card ≤ st.tour.goal →
        x' = ((none, σ), true) ∧ cat' = cat) ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := st.tour.loopRet, inPos := inP', tgtIn := inP',
            catPos := catP', tgtCat := catP' },
          tour := { st.tour with
            node := valOf (LocalCatForest.tourCode x'), dir := x'.2, scanUp := scanU',
            scanIdx := scanI', ret := ret', steps := T, cnt := cnt' } }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' hin' cat') ∧
        st'.Bounded B := by
  intro p B F σ
  obtain ⟨_, _, h2kB, _, h64⟩ := kmpsParams_bounds M eS dM pM w
  have hNpos : 0 < (F.treeFinset σ).card :=
    Finset.card_pos.mpr ⟨_, F.mem_treeFinset.mpr (F.root_inTree σ)⟩
  have hgoal' : st.tour.goal ≤ p.kThr := by rw [hp] at hgoal; exact hgoal
  have hsmallOrLt' : st.tour.goal < (F.treeFinset σ).card ∨ (F.treeFinset σ).card < p.kThr := by
    rw [hp] at hsmallOrLt; exact hsmallOrLt
  obtain ⟨T, hT2K, _, hnotStop, hstopSpec⟩ :=
    findRank_stop_exists F σ (goal := st.tour.goal) (K := p.kThr) hgoal' hsmallOrLt'
  have hloop : ∀ r ≤ T,
      let xR := F.tourNext^[r] ((none, σ), true)
      ∃ (catR : List Bool) (inR catRPos scanI retR : ℕ) (scanU : Bool) (hinR : inR < w.length + 2),
        catR.length = cTot ∧ catRPos ≤ cTot ∧
        catSlice catR st.comp.actOff p.c = xR.1.2 ∧
        (∀ j < cTot, (j < st.comp.actOff ∨ st.comp.actOff + p.c ≤ j) →
          catR.getD j false = cat.getD j false) ∧
        let stR : KMPSState :=
          { st with
            head := { st.head with
              mode := 11, inPos := inR, tgtIn := inR, catPos := catRPos, tgtCat := catRPos },
            tour := { st.tour with
              node := valOf xR.1.1, dir := xR.2, scanUp := scanU, scanIdx := scanI,
              ret := retR, steps := r, cnt := F.enterCount ((none, σ), true) r } }
        KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w stR hinR catR) ∧
          stR.Bounded B := by
    intro r
    induction r with
    | zero =>
      intro _
      have hal := reaches_align M eS dM pM st cat (by omega) hB hin htgtIn hcat htgtCat
      have hstEq : { st with head := { st.head with
          inPos := st.head.tgtIn, catPos := st.head.tgtCat } } =
          { st with
            head := { st.head with
              mode := 11, inPos := st.head.tgtIn, tgtIn := st.head.tgtIn,
              catPos := st.head.tgtCat, tgtCat := st.head.tgtCat },
            tour := { st.tour with
              node := 0, dir := true, scanUp := st.tour.scanUp, scanIdx := st.tour.scanIdx,
              ret := st.tour.ret, steps := 0, cnt := 0 } } := by
        rcases st with ⟨⟨m, ip, ti, cp, tc⟩, pr, co, ⟨fw, nd, dr, su, si, rt, sp, cn, gl, lr⟩,
          bs, q, sr, pw, rp⟩
        dsimp only at hmode hn0 hd0 hs0 hc0
        subst hmode; subst hn0; subst hd0; subst hs0; subst hc0; rfl
      refine ⟨cat, st.head.tgtIn, st.head.tgtCat, st.tour.scanIdx, st.tour.ret, st.tour.scanUp,
        htgtIn, hlenCat, htgtCat, rfl, fun _ _ _ => rfl, ?_, ?_⟩
      · simpa only [Function.iterate_zero_apply, LocalCatForest.enterCount, valOf, ← hstEq] using
          hal
      · simpa only [Function.iterate_zero_apply, LocalCatForest.enterCount, valOf, ← hstEq] using
          hB.with_head_align
    | succ r ih =>
      intro hr
      obtain ⟨catR, inR, catRPos, scanI, retR, scanU, hinR, hlenR, hcatR, hsliceR, houtR,
        hreachR, hBR⟩ := ih (by omega)
      set xR := F.tourNext^[r] ((none, σ), true)
      let stR : KMPSState :=
        { st with
          head := { st.head with
            mode := 11, inPos := inR, tgtIn := inR, catPos := catRPos, tgtCat := catRPos },
          tour := { st.tour with
            node := valOf xR.1.1, dir := xR.2, scanUp := scanU, scanIdx := scanI,
            ret := retR, steps := r, cnt := F.enterCount ((none, σ), true) r } }
      obtain ⟨hns1, hns2⟩ := hnotStop r (by omega)
      have hc1 : (xR.2 && decide (F.enterCount ((none, σ), true) r = st.tour.goal)) = false := by
        by_contra h; simp only [Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at h
        exact hns1 h
      have hc2 : (decide (0 < r) && decide (valOf xR.1.1 = 0) && xR.2) = false := by
        by_contra h; simp only [Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at h
        have hn : xR.1.1 = none := by cases hx : xR.1.1 with
          | none => rfl | some _ => simp [hx, valOf] at h
        exact hns2 ⟨h.1.1, hn, h.2⟩
      let st5 : KMPSState :=
        { stR with
          head := { stR.head with mode := 5 },
          tour := { stR.tour with steps := r + 1, ret := 12 } }
      have hstep11 : (kmpsStepMachine M eS dM pM).macroStep w (kmpsCfg w stR hinR catR) =
          kmpsCfg w st5 hinR catR := by
        simp [CatalyticStepMachine.macroStep, kmpsStepMachine, kmpsStep, kmpsStepTour, kmpsCfg,
          stR, st5, hc1, hc2, moveInputPos_stay, StepDir.toInt]
      obtain ⟨htnB, htsiB, _, _, htc2B, htgB, htlrB⟩ := hBR.tour_le
      have hTB : T ≤ B := by dsimp only [p, B] at hT2K h2kB ⊢; omega
      have hB5 : st5.Bounded B :=
        (hBR.with_head_mode ((by decide : 5 ≤ 64).trans h64)).with_tour htnB htsiB
          ((by decide : 12 ≤ 64).trans h64) (by dsimp only [B] at hTB ⊢; omega) htc2B htgB htlrB
      have hnode5 : st5.tour.node ≤ st5.params.wCard := by
        dsimp only [st5, stR]
        rw [show st.params.wCard = ptmWCard k (Fintype.card State) w.length p.s p.c by rw [hp]; rfl]
        exact valOf_le xR.1.1
      obtain ⟨cat1, in1, cat1Pos, scanI1, scanU1, hin1, hlen1, hcat1, hslice1, hout1,
        hreach5, hB1⟩ := reaches_tourStep M eS dM pM hcTot st5 catR hlenR hp rfl hnode5 hoff hB5
        hinR hinR hcatR hcatR
      have hnext : F.tourNext xR = F.tourNext^[r + 1] ((none, σ), true) :=
        (Function.iterate_succ_apply' F.tourNext r _).symm
      have hst5x : ((nodeOf (ptmWCard k (Fintype.card State) w.length p.s p.c) st5.tour.node
          (by rw [show ptmWCard k (Fintype.card State) w.length p.s p.c = st5.params.wCard by
            rw [hp]; rfl]; exact hnode5), catSlice catR st5.comp.actOff p.c), st5.tour.dir) =
          xR := by
        dsimp only [st5, stR]; rw [nodeOf_valOf, hsliceR]
      dsimp only [p, F, σ] at hst5x hnext
      set xNext := F.tourNext^[r + 1] ((none, σ), true)
      let st12 : KMPSState :=
        { st with
          head := { st.head with
            mode := 12, inPos := in1, tgtIn := in1, catPos := cat1Pos, tgtCat := cat1Pos },
          tour := { st.tour with
            node := valOf xNext.1.1, dir := xNext.2, scanUp := scanU1, scanIdx := scanI1,
            ret := 12, steps := r + 1, cnt := F.enterCount ((none, σ), true) r } }
      let stNext : KMPSState :=
        { st12 with
          head := { st12.head with mode := 11 },
          tour := { st12.tour with cnt := F.enterCount ((none, σ), true) (r + 1) } }
      have henter : F.enterCount ((none, σ), true) (r + 1) =
          F.enterCount ((none, σ), true) r + if xNext.2 then 1 else 0 := by
        rw [LocalCatForest.enterCount]
      have hstep12 : (kmpsStepMachine M eS dM pM).macroStep w (kmpsCfg w st12 hin1 cat1) =
          kmpsCfg w stNext hin1 cat1 := by
        simp [CatalyticStepMachine.macroStep, kmpsStepMachine, kmpsStep, kmpsStepTour, kmpsCfg,
          st12, stNext, henter, moveInputPos_stay, StepDir.toInt]
      have hB12 : st12.Bounded B := by
        dsimp only [st12, xNext, p, F, σ]
        simp only [st5, stR, hfwd, ↓reduceIte, hst5x, hnext] at hB1 ⊢; exact hB1
      have hcnt_le : F.enterCount ((none, σ), true) (r + 1) ≤ B := by
        have h1 : ∀ m, F.enterCount ((none, σ), true) m ≤ m := fun m => by
          induction m with
          | zero => simp [LocalCatForest.enterCount]
          | succ m ihm => rw [LocalCatForest.enterCount]; split_ifs <;> omega
        have := h1 (r + 1); dsimp only [B] at hTB ⊢; omega
      obtain ⟨htn12, htsi12, htr12, hts12, _, htg12, htlr12⟩ := hB12.tour_le
      have hBNext : stNext.Bounded B :=
        (hB12.with_head_mode ((by decide : 11 ≤ 64).trans h64)).with_tour htn12 htsi12 htr12 hts12
          hcnt_le htg12 htlr12
      refine ⟨cat1, in1, cat1Pos, scanI1, 12, scanU1, hin1, hlen1, hcat1, ?_,
        fun j hj hout => (hout1 j hj hout).trans (houtR j hj hout), ?_, hBNext⟩
      · dsimp only [xNext, p, F, σ]
        simp only [st5, stR, hfwd, ↓reduceIte, hst5x, hnext] at hslice1 ⊢; exact hslice1
      · have hr5' : KMPSReaches M eS dM pM w B cTot (kmpsCfg w st5 hinR catR)
            (kmpsCfg w st12 hin1 cat1) := by
          dsimp only [st12, xNext, p, F, σ]
          simp only [st5, stR, hfwd, ↓reduceIte, hst5x, hnext] at hreach5 ⊢; exact hreach5
        exact ((hreachR.trans (KMPSReaches.kmpsSingle hstep11 hBR hcatR hcatR)).trans hr5').trans
          (KMPSReaches.kmpsSingle hstep12 hB12 hcat1 hcat1)
  obtain ⟨cat', inP', catP', scanI', ret', scanU', hin', hlen', hcatP', hslice', hout',
    hreachT, hBT⟩ := hloop T le_rfl
  set x' := F.tourNext^[T] ((none, σ), true)
  let stT : KMPSState :=
    { st with
      head := { st.head with
        mode := 11, inPos := inP', tgtIn := inP', catPos := catP', tgtCat := catP' },
      tour := { st.tour with
        node := valOf x'.1.1, dir := x'.2, scanUp := scanU', scanIdx := scanI',
        ret := ret', steps := T, cnt := F.enterCount ((none, σ), true) T } }
  let stOut : KMPSState := { stT with head := { stT.head with mode := st.tour.loopRet } }
  have hstepEnd : (kmpsStepMachine M eS dM pM).macroStep w (kmpsCfg w stT hin' cat') =
      kmpsCfg w stOut hin' cat' := by
    rcases hstopSpec with ⟨_, _, hdT, hcT⟩ | ⟨_, hTeq⟩
    · simp [CatalyticStepMachine.macroStep, kmpsStepMachine, kmpsStep, kmpsStepTour, kmpsCfg,
        stT, stOut, hdT, hcT, moveInputPos_stay, StepDir.toInt]
    · have hx_eq : x' = ((none, σ), true) := by
        dsimp only [x']; rw [hTeq]; exact (F.tourNext_tree_spec σ).1
      have h2 : (decide (0 < T) && decide (valOf x'.1.1 = 0) && x'.2) = true := by
        simp [hx_eq, valOf, hTeq, hNpos]
      by_cases h1 : (x'.2 && decide (F.enterCount ((none, σ), true) T = st.tour.goal)) = true
      · simp [CatalyticStepMachine.macroStep, kmpsStepMachine, kmpsStep, kmpsStepTour, kmpsCfg,
          stT, stOut, h1, moveInputPos_stay, StepDir.toInt]
      · simp [CatalyticStepMachine.macroStep, kmpsStepMachine, kmpsStep, kmpsStepTour, kmpsCfg,
          stT, stOut, h1, h2, moveInputPos_stay, StepDir.toInt]
  refine ⟨T, F.enterCount ((none, σ), true) T, cat', inP', catP', scanI', ret', scanU', hin',
    hT2K, hlen', hcatP', hslice', hout', ?_, ?_,
    hreachT.trans (KMPSReaches.kmpsSingle hstepEnd hBT hcatP' hcatP'),
    hBT.with_head_mode hB.tour_le.2.2.2.2.2.2⟩
  · intro hlt
    rcases hstopSpec with ⟨_, ht, hdT, hcT⟩ | ⟨hge, _⟩
    · exact ⟨ht, hdT, hcT, hcT⟩
    · omega
  · intro hge
    rcases hstopSpec with ⟨hlt, _⟩ | ⟨_, hTeq⟩
    · omega
    · have hx_eq : x' = ((none, σ), true) := by
        dsimp only [x']; rw [hTeq]; exact (F.tourNext_tree_spec σ).1
      exact ⟨hx_eq, list_eq_of_slice_and_outside hlenCat hlen'
        (by rw [hslice', hx_eq]) hout'⟩

/-- Bounded backward unwind (`mode 13`): tracks `boundedRankAux F (goal - steps) x cnt` step-by-step
using `tourPrev`, returning to `mode = loopRet` with exact `steps ≤ goal` and `cnt`. -/
theorem reaches_unwindBounded {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot : ℕ}
    (hcTot : kmpsCNeed k (Fintype.card State) dM pM w.length ≤ cTot)
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : st.params = kmpsParams M eS dM pM w)
    (hmode : st.head.mode = 13) (hnode : st.tour.node ≤ st.params.wCard)
    (hsteps : st.tour.steps ≤ st.tour.goal)
    (hgoalB : st.tour.cnt + (st.tour.goal - st.tour.steps) ≤
      kmpsRegBound k (Fintype.card State) dM pM w.length)
    (hoff : st.comp.actOff + st.params.c ≤ kmpsCNeed k (Fintype.card State) dM pM w.length)
    (hB : st.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length))
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let p := kmpsParams M eS dM pM w
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    let W := ptmWCard k (Fintype.card State) w.length p.s p.c
    let F := ptmForest M eS w p.s p.c
    let x : LocalCatForest.Vertex W p.c × Bool :=
      ((nodeOf W st.tour.node (by rw [show W = st.params.wCard by rw [hp]; rfl]; exact hnode),
        catSlice cat st.comp.actOff p.c), st.tour.dir)
    ∃ (s cnt' : ℕ) (cat' : List Bool) (inP' catP' scanI' ret' : ℕ) (fwd' scanU' : Bool)
      (hin' : inP' < w.length + 2),
      let x' := F.tourPrev^[s] x
      s ≤ st.tour.goal - st.tour.steps ∧ cat'.length = cTot ∧ catP' ≤ cTot ∧
      catSlice cat' st.comp.actOff p.c = LocalCatForest.tourTape x' ∧
      (∀ j < cTot, (j < st.comp.actOff ∨ st.comp.actOff + p.c ≤ j) →
        cat'.getD j false = cat.getD j false) ∧
      ((if (LocalCatForest.tourCode x').isNone && x'.2 then some cnt' else none) =
        boundedRankAux F (st.tour.goal - st.tour.steps) x st.tour.cnt) ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := st.tour.loopRet, inPos := inP', tgtIn := inP',
            catPos := catP', tgtCat := catP' },
          tour := { st.tour with
            fwd := fwd', node := valOf (LocalCatForest.tourCode x'), dir := x'.2,
            scanUp := scanU', scanIdx := scanI', ret := ret', steps := st.tour.steps + s,
            cnt := cnt' } }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' hin' cat') ∧
        st'.Bounded B := by
  intro p B W F
  obtain ⟨_, _, _, _, _, _, _, _, h64, _, _, _, _, _, _, _⟩ := kmpsParams_props M eS dM pM w
  generalize hrem : st.tour.goal - st.tour.steps = rem
  induction rem generalizing st cat hin htgtIn hcat htgtCat with
  | zero =>
    have heq : st.tour.steps = st.tour.goal := by omega
    have hal := reaches_align M eS dM pM st cat (by omega) hB hin htgtIn hcat htgtCat
    let stA : KMPSState :=
      { st with head := { st.head with inPos := st.head.tgtIn, catPos := st.head.tgtCat } }
    let stOut : KMPSState := { stA with head := { stA.head with mode := st.tour.loopRet } }
    have hstep13 : (kmpsStepMachine M eS dM pM).macroStep w (kmpsCfg w stA htgtIn cat) =
        kmpsCfg w stOut htgtIn cat := by
      simp [CatalyticStepMachine.macroStep, kmpsStepMachine, kmpsStep, kmpsStepTour, kmpsCfg,
        stA, stOut, hmode, heq, moveInputPos_stay, StepDir.toInt]
    have hstEq : stOut = { st with
        head := { st.head with
          mode := st.tour.loopRet, inPos := st.head.tgtIn, tgtIn := st.head.tgtIn,
          catPos := st.head.tgtCat, tgtCat := st.head.tgtCat },
        tour := { st.tour with
          node := valOf (nodeOf W st.tour.node
            (by rw [show W = st.params.wCard by rw [hp]; rfl]; exact hnode)),
          steps := st.tour.steps + 0 } } := by
      simp [stOut, stA, valOf_nodeOf]
    refine ⟨0, st.tour.cnt, cat, st.head.tgtIn, st.head.tgtCat, st.tour.scanIdx, st.tour.ret,
      st.tour.fwd, st.tour.scanUp, htgtIn, le_rfl, hlenCat, htgtCat, rfl, fun _ _ _ => rfl, ?_,
      ?_, ?_⟩
    · simp only [boundedRankAux]
      have hnw : st.tour.node ≤ W := by
        rw [show W = st.params.wCard by rw [hp]; rfl]; exact hnode
      cases nodeOf W st.tour.node hnw <;> cases st.tour.dir <;> simp
    · simpa only [Function.iterate_zero_apply, tourCode_eq_proj, ← hstEq] using
        hal.trans (KMPSReaches.kmpsSingle hstep13 hB.with_head_align htgtCat htgtCat)
    · simpa only [Function.iterate_zero_apply, tourCode_eq_proj, ← hstEq] using
        hB.with_head_align.with_head_mode hB.tour_le.2.2.2.2.2.2
  | succ r ih =>
    have hal := reaches_align M eS dM pM st cat (by omega) hB hin htgtIn hcat htgtCat
    let stA : KMPSState :=
      { st with head := { st.head with inPos := st.head.tgtIn, catPos := st.head.tgtCat } }
    by_cases hrt : st.tour.node = 0 ∧ st.tour.dir = true
    · let stOut : KMPSState := { stA with head := { stA.head with mode := st.tour.loopRet } }
      have hstep13 : (kmpsStepMachine M eS dM pM).macroStep w (kmpsCfg w stA htgtIn cat) =
          kmpsCfg w stOut htgtIn cat := by
        simp [CatalyticStepMachine.macroStep, kmpsStepMachine, kmpsStep, kmpsStepTour, kmpsCfg,
          stA, stOut, hmode, hrt.1, hrt.2, moveInputPos_stay, StepDir.toInt]
      have hstEq : stOut = { st with
          head := { st.head with
            mode := st.tour.loopRet, inPos := st.head.tgtIn, tgtIn := st.head.tgtIn,
            catPos := st.head.tgtCat, tgtCat := st.head.tgtCat },
          tour := { st.tour with
            node := valOf (nodeOf W st.tour.node
              (by rw [show W = st.params.wCard by rw [hp]; rfl]; exact hnode)),
            steps := st.tour.steps + 0 } } := by
        simp [stOut, stA, valOf_nodeOf]
      refine ⟨0, st.tour.cnt, cat, st.head.tgtIn, st.head.tgtCat, st.tour.scanIdx, st.tour.ret,
        st.tour.fwd, st.tour.scanUp, htgtIn, Nat.zero_le _, hlenCat, htgtCat, rfl,
        fun _ _ _ => rfl, ?_, ?_, ?_⟩
      · have hnd : nodeOf W st.tour.node
            (by rw [show W = st.params.wCard by rw [hp]; rfl]; exact hnode) = none := by
          simp [nodeOf, hrt.1]
        simp [Function.iterate_zero_apply, boundedRankAux, hnd, hrt.2]
      · simpa only [Function.iterate_zero_apply, tourCode_eq_proj, ← hstEq] using
          hal.trans (KMPSReaches.kmpsSingle hstep13 hB.with_head_align htgtCat htgtCat)
      · simpa only [Function.iterate_zero_apply, tourCode_eq_proj, ← hstEq] using
          hB.with_head_align.with_head_mode hB.tour_le.2.2.2.2.2.2
    · have hcond : ((decide (st.tour.node = 0) && st.tour.dir) ||
          decide (st.tour.steps = st.tour.goal)) = false := by
        by_contra h
        simp only [Bool.not_eq_false, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
        rcases h with h1 | h2
        · exact hrt h1
        · omega
      let cnt1 := st.tour.cnt + if st.tour.dir then 1 else 0
      let st5 : KMPSState :=
        { stA with
          head := { stA.head with mode := 5 },
          tour := { st.tour with
            fwd := false, cnt := cnt1, steps := st.tour.steps + 1, ret := 13 } }
      have hstep13 : (kmpsStepMachine M eS dM pM).macroStep w (kmpsCfg w stA htgtIn cat) =
          kmpsCfg w st5 htgtIn cat := by
        simp [CatalyticStepMachine.macroStep, kmpsStepMachine, kmpsStep, kmpsStepTour, kmpsCfg,
          stA, st5, hmode, hcond, cnt1, moveInputPos_stay, StepDir.toInt]
      obtain ⟨htnB, htsiB, _, _, _, htgB, htlrB⟩ := hB.tour_le
      have hcnt1_le : cnt1 ≤ B := by dsimp only [cnt1]; split_ifs <;> omega
      have hB5 : st5.Bounded B :=
        (hB.with_head_align.with_head_mode ((by decide : 5 ≤ 64).trans h64)).with_tour htnB htsiB
          ((by decide : 13 ≤ 64).trans h64) (by omega) hcnt1_le htgB htlrB
      obtain ⟨cat1, in1, cat1Pos, scanI1, scanU1, hin1, hlen1, hcat1, hslice1, hout1,
        hreach5, hB1⟩ := reaches_tourStep M eS dM pM hcTot st5 cat hlenCat hp rfl hnode hoff hB5
        htgtIn htgtIn htgtCat htgtCat
      let xPrev := F.tourPrev ((nodeOf W st.tour.node
        (by rw [show W = st.params.wCard by rw [hp]; rfl]; exact hnode),
        catSlice cat st.comp.actOff p.c), st.tour.dir)
      let st13_next : KMPSState :=
        { st5 with
          head := { st5.head with
            mode := 13, inPos := in1, tgtIn := in1, catPos := cat1Pos, tgtCat := cat1Pos },
          tour := { st5.tour with
            node := valOf xPrev.1.1, dir := xPrev.2, scanUp := scanU1, scanIdx := scanI1 } }
      have hB1' : st13_next.Bounded B := by
        simpa only [st13_next, xPrev, st5, Bool.false_eq_true, ↓reduceIte,
          tourCode_eq_proj] using hB1
      have hreach5' : KMPSReaches M eS dM pM w B cTot (kmpsCfg w st5 htgtIn cat)
          (kmpsCfg w st13_next hin1 cat1) := by
        simpa only [st13_next, xPrev, st5, Bool.false_eq_true, ↓reduceIte,
          tourCode_eq_proj] using hreach5
      obtain ⟨s, cnt', cat', inP', catP', scanI', ret', fwd', scanU', hin', hs_le, hlen', hcatP',
        hslice', hout', hbr', hreach2, hB2⟩ :=
        ih st13_next cat1 hlen1 hp rfl
          (by rw [show st13_next.params.wCard = W by rw [hp]; rfl]; exact valOf_le _)
          (by dsimp only [st13_next, st5]; omega)
          (by dsimp only [st13_next, st5, cnt1]; split_ifs <;> omega)
          hoff hB1' hin1 hin1 hcat1 hcat1 (by dsimp only [st13_next, st5]; omega)
      have hbr_step : boundedRankAux F (r + 1)
          ((nodeOf W st.tour.node (by rw [show W = st.params.wCard by rw [hp]; rfl]; exact hnode),
            catSlice cat st.comp.actOff p.c), st.tour.dir) st.tour.cnt =
          boundedRankAux F r xPrev cnt1 := by
        have hnr : ¬(nodeOf W st.tour.node
            (by rw [show W = st.params.wCard by rw [hp]; rfl]; exact hnode) = none ∧
            st.tour.dir = true) := by
          intro ⟨hn, hd⟩
          have h0 : st.tour.node = 0 := by
            have hnw : st.tour.node ≤ W := by
              rw [show W = st.params.wCard by rw [hp]; rfl]; exact hnode
            have := valOf_nodeOf hnw
            rw [hn] at this; exact this.symm
          exact hrt ⟨h0, hd⟩
        simp only [boundedRankAux, hnr, ↓reduceIte, cnt1, xPrev]
      have hsteps_eq : st.tour.steps + 1 + s = st.tour.steps + (s + 1) := by omega
      have hslice1' : catSlice cat1 st.comp.actOff p.c = xPrev.1.2 := by
        simpa only [xPrev, st5, stA, Bool.false_eq_true, ↓reduceIte, tourTape_eq_proj] using hslice1
      have hnode13 : st13_next.tour.node ≤ W := by
        dsimp only [st13_next, st5]; exact valOf_le xPrev.1.1
      have hst13x : ((nodeOf W st13_next.tour.node hnode13,
          catSlice cat1 st13_next.comp.actOff p.c), st13_next.tour.dir) = xPrev := by
        dsimp only [st13_next, st5, stA]; rw [nodeOf_valOf, hslice1']
      refine ⟨s + 1, cnt', cat', inP', catP', scanI', ret', fwd', scanU', hin', by omega,
        hlen', hcatP', ?_, fun j hj hout => (hout' j hj hout).trans (hout1 j hj hout), ?_, ?_, ?_⟩
      · simp only [Function.iterate_succ_apply, st13_next, st5, stA, hst13x] at hslice' ⊢
        exact hslice'
      · rw [hbr_step]
        simp only [Function.iterate_succ_apply, st13_next, st5, stA, hst13x] at hbr' ⊢
        exact hbr'
      · have htot := KMPSReaches.trans (B := B)
          ((hal.trans (KMPSReaches.kmpsSingle hstep13 hB.with_head_align htgtCat htgtCat)).trans
            hreach5') hreach2
        simp only [Function.iterate_succ_apply, st13_next, st5, stA, hst13x, hsteps_eq] at htot ⊢
        exact htot
      · simp only [Function.iterate_succ_apply, st13_next, st5, stA, hst13x, hsteps_eq] at hB2 ⊢
        exact hB2

/-! ### Phase 4: On-the-fly bounded-unwind matrix entry oracle (`modes 18..24`) -/

private theorem ptmStepCode_flip_implies_onCell {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (n s c pow3Val wCode nx : ℕ) (bit : Bool) (inSym catSym : Option Bool)
    (hsc : ptmStepCode M eS n s c pow3Val false bit wCode inSym catSym = some (some nx, true)) :
    decide (wState (Fintype.card State) wCode ≠ 0 ∧
      1 ≤ wCatPos (Fintype.card State) n c wCode ∧
      wCatPos (Fintype.card State) n c wCode ≤ c) = true := by
  by_contra hon
  simp only [Bool.not_eq_true, decide_eq_false_iff_not] at hon
  unfold ptmStepCode at hsc; dsimp only at hsc
  by_cases hst0 : wState (Fintype.card State) wCode = 0
  · simp [hst0] at hsc
  · simp only [hst0, ↓reduceIte] at hsc
    by_cases hltS : wState (Fintype.card State) wCode - 1 < Fintype.card State
    · simp only [hltS, ↓reduceDIte] at hsc
      have honf : decide (1 ≤ wCatPos (Fintype.card State) n c wCode ∧
          wCatPos (Fintype.card State) n c wCode ≤ c) = false :=
        decide_eq_false fun h => hon ⟨hst0, h⟩
      simp only [catFlipOpt, honf, Bool.false_eq_true, ↓reduceIte] at hsc
      cases hact : ((Action.emptyOracleEquiv (M.tr
          (eS.symm ⟨wState (Fintype.card State) wCode - 1, hltS⟩) inSym
          (Fin.lastCases catSym _) Empty.elim bit)).workTapes (Fin.last k)).1 with
      | none =>
        rw [hact] at hsc; dsimp only at hsc
        generalize shiftBounded (wCatPos (Fintype.card State) n c wCode) (c + 1) _ = sh at hsc
        generalize stepCleanTapes s pow3Val.size ((2 * s + 1) * pow3Val) k
          (wTapes (Fintype.card State) n c wCode) _ = tp at hsc
        cases sh <;> cases tp <;> simp at hsc
      | some opt =>
        cases opt with
        | none =>
          rw [hact] at hsc; dsimp only at hsc
          generalize shiftBounded (wCatPos (Fintype.card State) n c wCode) (c + 1) _ = sh at hsc
          generalize stepCleanTapes s pow3Val.size ((2 * s + 1) * pow3Val) k
            (wTapes (Fintype.card State) n c wCode) _ = tp at hsc
          cases sh <;> cases tp <;> simp at hsc
        | some _ => rw [hact] at hsc; simp at hsc
    · simp only [hltS, ↓reduceDIte] at hsc; cases hsc

private theorem reaches_queryCoin_miss {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot : ℕ}
    (st21b : KMPSState) (cat : List Bool)
    (hmode : st21b.head.mode = 21) (hinEq : st21b.head.inPos = st21b.head.tgtIn)
    (hcatEq : st21b.head.catPos = st21b.head.tgtCat)
    (hB21b : st21b.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length))
    (hip : st21b.head.inPos < w.length + 2) (hcellC : st21b.head.catPos ≤ cTot)
    (hcondFalse :
      let p := st21b.params
      let w0 := st21b.query.savedNode - 1
      let cp := wCatPos (Fintype.card State) p.n p.c w0
      let onCell := decide (wState (Fintype.card State) w0 ≠ 0 ∧ 1 ≤ cp ∧ cp ≤ p.c)
      let simCat := if onCell then catalyticTape cat (st21b.head.catPos : ℤ) else none
      let res := ptmStepFlat M eS p.n p.s p.c p.pow3 false st21b.query.coin w0
        (inputSymAt w ⟨st21b.head.inPos, hip⟩) simCat
      (res.1 && decide (0 < res.2.1) && decide (res.2.1 ≤ p.wCard)) = false) :
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    let st' : KMPSState :=
      if !st21b.query.coin then
        { st21b with
          head := { st21b.head with mode := 20 },
          query := { st21b.query with coin := true } }
      else
        { st21b with
          head := { st21b.head with mode := 9 },
          tour := { st21b.tour with
            fwd := false, node := st21b.query.savedNode, dir := true,
            goal := st21b.query.savedSteps, steps := 0, loopRet := 27 } }
    have hip' : st'.head.inPos < w.length + 2 := by dsimp only [st']; split_ifs <;> exact hip
    KMPSReaches M eS dM pM w B cTot (kmpsCfg w st21b hip cat) (kmpsCfg w st' hip' cat) ∧
      st'.Bounded B := by
  intro B st' hip'
  obtain ⟨_, _, _, _, h64⟩ := kmpsParams_bounds M eS dM pM w
  obtain ⟨_, htsiB, htrB, _, htc2B, _, _⟩ := hB21b.tour_le
  obtain ⟨hquB, hqvB, hqvalB, hqsnB, hqssB, hqscB⟩ := hB21b.query_le
  have hstep21 : (kmpsStepMachine M eS dM pM).macroStep w (kmpsCfg w st21b hip cat) =
      kmpsCfg w st' hip' cat := by
    dsimp only at hcondFalse
    have hlt1 : ¬(st21b.head.inPos < st21b.head.tgtIn) := by omega
    have hlt2 : ¬(st21b.head.tgtIn < st21b.head.inPos) := by omega
    have hlt3 : ¬(st21b.head.catPos < st21b.head.tgtCat) := by omega
    have hlt4 : ¬(st21b.head.tgtCat < st21b.head.catPos) := by omega
    cases hc : st21b.query.coin
    · rw [hc] at hcondFalse
      simp only [CatalyticStepMachine.macroStep, kmpsStepMachine, kmpsStep, kmpsStepQuery,
        kmpsCfg, st', hmode, hlt1, hlt2, hlt3, hlt4, hc, StepDir.toInt, StepDir.toSign,
        show ¬(21 = 0) by decide, show ¬(21 ≤ 4) by decide, show ¬(21 ≤ 13) by decide,
        show ¬(21 ≤ 17) by decide, show 21 ≤ 24 by decide, show ¬(21 = 18) by decide,
        show ¬(21 = 19) by decide, show ¬(21 = 20) by decide, ↓reduceIte,
        ptmFlatNext_eq_proj, ptmFlatFlip_eq_proj]
      rw [hcondFalse]
      simp
    · rw [hc] at hcondFalse
      simp only [CatalyticStepMachine.macroStep, kmpsStepMachine, kmpsStep, kmpsStepQuery,
        kmpsCfg, st', hmode, hlt1, hlt2, hlt3, hlt4, hc, StepDir.toInt, StepDir.toSign,
        show ¬(21 = 0) by decide, show ¬(21 ≤ 4) by decide, show ¬(21 ≤ 13) by decide,
        show ¬(21 ≤ 17) by decide, show 21 ≤ 24 by decide, show ¬(21 = 18) by decide,
        show ¬(21 = 19) by decide, show ¬(21 = 20) by decide, ↓reduceIte,
        ptmFlatNext_eq_proj, ptmFlatFlip_eq_proj]
      rw [hcondFalse]
      simp
  have hB' : st'.Bounded B := by
    dsimp only [st']; cases st21b.query.coin
    · exact (hB21b.with_head_mode ((by decide : 20 ≤ 64).trans h64)).with_query hquB hqvB hqvalB
        hqsnB hqssB hqscB
    · exact (hB21b.with_head_mode ((by decide : 9 ≤ 64).trans h64)).with_tour hqsnB htsiB htrB
        (Nat.zero_le _) htc2B hqssB ((by decide : 27 ≤ 64).trans h64)
  exact ⟨KMPSReaches.kmpsSingle hstep21 hB21b hcellC
    (by dsimp only [st']; split_ifs <;> exact hcellC), hB'⟩

private theorem reaches_queryCoin {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot : ℕ}
    (hcTot : kmpsCNeed k (Fintype.card State) dM pM w.length ≤ cTot)
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : st.params = kmpsParams M eS dM pM w)
    (hmode : st.head.mode = 20) (hpos : 0 < st.query.savedNode)
    (hnode : st.query.savedNode ≤ st.params.wCard) (hval_le : st.query.val ≤ 1)
    (hoff : st.comp.actOff + st.params.c ≤ kmpsCNeed k (Fintype.card State) dM pM w.length)
    (hB : st.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length))
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let p := kmpsParams M eS dM pM w
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    let W := ptmWCard k (Fintype.card State) w.length p.s p.c
    let wCode : Fin W := ⟨st.query.savedNode - 1, by
      rw [show st.params.wCard = W by rw [hp]; rfl] at hnode; omega⟩
    let x : LocalCatForest.Vertex W p.c := (some wCode, catSlice cat st.comp.actOff p.c)
    let hit := ptmStepHitsRank M eS w p.s p.c p.kThr st.query.coin x st.query.v
    ∃ (inP' catP' : ℕ) (q' : KMPSQuery) (tr' : KMPSTour) (hin' : inP' < w.length + 2),
      catP' ≤ cTot ∧
      q'.u = st.query.u ∧ q'.v = st.query.v ∧ q'.val = st.query.val + hit.toNat ∧
      q'.savedNode = st.query.savedNode ∧ q'.savedSteps = st.query.savedSteps ∧
      let st' : KMPSState :=
        if !st.query.coin then
          { st with
            head := { st.head with
              mode := 20, inPos := inP', tgtIn := inP', catPos := catP', tgtCat := catP' },
            query := { q' with coin := true }, tour := tr' }
        else
          { st with
            head := { st.head with
              mode := 9, inPos := inP', tgtIn := inP', catPos := catP', tgtCat := catP' },
            query := q',
            tour := { tr' with
              fwd := false, node := st.query.savedNode, dir := true,
              goal := st.query.savedSteps, steps := 0, loopRet := 27 } }
      have hin'' : st'.head.inPos < w.length + 2 := by dsimp only [st']; split_ifs <;> exact hin'
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' hin'' cat) ∧
        st'.Bounded B := by
  intro p B W wCode x hit
  obtain ⟨hn2B, h2WB', h2kB, hcNeed_B, h64⟩ := kmpsParams_bounds M eS dM pM w
  have hpW : p.wCard = W := rfl
  have hpn : p.n = w.length := rfl
  have hpp3 : p.pow3 = pow3Window p.s := rfl
  obtain ⟨_, _, htiB, _, htcB⟩ := hB.head_le
  obtain ⟨hquB, hqvB, _, hqsnB, hqssB, _⟩ := hB.query_le
  obtain ⟨_, htsiB, htrB, _, _, _, _⟩ := hB.tour_le
  let F := ptmForest M eS w p.s p.c
  let ip := wInPos (Fintype.card State) p.n wCode.val
  let cp := wCatPos (Fintype.card State) p.n p.c wCode.val
  let onCell := decide (wState (Fintype.card State) wCode.val ≠ 0 ∧ 1 ≤ cp ∧ cp ≤ p.c)
  let cell := if onCell then st.comp.actOff + (cp - 1) else st.head.tgtCat
  have hoff' : st.comp.actOff + p.c ≤ kmpsCNeed k (Fintype.card State) dM pM w.length := by
    rw [show p = st.params from hp.symm]; exact hoff
  have hip : ip < w.length + 2 := Nat.mod_lt _ (by omega)
  have hipB : ip ≤ B := by omega
  have h2WB : 2 * W ≤ B := by rw [← hpW]; exact h2WB'
  have hcellB : cell ≤ B := by
    dsimp only [cell]; split_ifs with h
    · simp only [onCell, decide_eq_true_eq] at h; omega
    · exact htcB
  have hcellC : cell ≤ cTot := by
    dsimp only [cell]; split_ifs with h
    · simp only [onCell, decide_eq_true_eq] at h; omega
    · exact htgtCat
  have hal20 := reaches_align M eS dM pM st cat (by omega) hB hin htgtIn hcat htgtCat
  let stA : KMPSState :=
    { st with head := { st.head with inPos := st.head.tgtIn, catPos := st.head.tgtCat } }
  let st21a : KMPSState :=
    { stA with
      head := { stA.head with mode := 21, tgtIn := ip, tgtCat := cell },
      query := { st.query with savedCell := cell } }
  have hstep20 : (kmpsStepMachine M eS dM pM).macroStep w (kmpsCfg w stA htgtIn cat) =
      kmpsCfg w st21a htgtIn cat := by
    simp only [CatalyticStepMachine.macroStep, kmpsStepMachine, kmpsStep, kmpsStepQuery, kmpsCfg,
      stA, st21a, hmode, hp, StepDir.toInt]
    simp [wCode, ip, cp, onCell, cell, p, moveInputPos_stay]
  have hB21a : st21a.Bounded B :=
    (hB.with_head_at 21 st.head.tgtIn ip st.head.tgtCat cell ((by decide : 21 ≤ 64).trans h64) htiB
      hipB htcB hcellB).with_query hquB hqvB (by omega) hqsnB hqssB hcellB
  have hal21 := reaches_align M eS dM pM st21a cat (by dsimp only [st21a]; decide) hB21a htgtIn hip
    htgtCat hcellC
  let st21b : KMPSState := { st21a with head := { st21a.head with inPos := ip, catPos := cell } }
  have hB21b : st21b.Bounded B := hB21a.with_head_align
  have hr_to_21b :=
    (hal20.trans (KMPSReaches.kmpsSingle hstep20 hB.with_head_align htgtCat htgtCat)).trans
      (by simpa only [st21b] using hal21)
  have hsimCat : (if onCell then catalyticTape cat (cell : ℤ) else none) =
      (F.catCell wCode).map x.2 :=
    simCat_eq_catCell_map M eS w p.s p.c st.comp.actOff cTot cat hlenCat (by omega) wCode
      st.head.tgtCat
  let res := ptmStepFlat M eS p.n p.s p.c p.pow3 false st.query.coin wCode.val
    (inputSymAtNat w ip) ((F.catCell wCode).map x.2)
  by_cases hvalid : ∃ (nx : ℕ) (fl : Bool),
      nx < W ∧
      ptmStepCode M eS w.length p.s p.c (pow3Window p.s) false st.query.coin wCode.val
        (inputSymAtNat w ip) ((F.catCell wCode).map x.2) = some (some nx, fl)
  · rcases hvalid with ⟨nx, fl, hlt, hsc⟩
    have hres_eq : res = (true, nx + 1, fl) := by
      dsimp only [res, ptmStepFlat]; rw [hpn, hpp3, hsc]
    let cat1 := if fl then flipBitList cat cell else cat
    let st13 : KMPSState :=
      { st21b with
        head := { st21b.head with mode := 13 },
        query := { st21b.query with savedFlip := fl },
        tour := { st.tour with
          fwd := false, node := nx + 1, dir := true, steps := 0, cnt := 0,
          goal := 2 * p.kThr, loopRet := 22 } }
    have hstep21 : (kmpsStepMachine M eS dM pM).macroStep w (kmpsCfg w st21b hip cat) =
        kmpsCfg w st13 hip cat1 := by
      simp only [CatalyticStepMachine.macroStep, kmpsStepMachine, kmpsStep, kmpsStepQuery,
        kmpsCfg, st21b, st21a, stA, st13, hp, flipCell_catalyticTape_ite, StepDir.toInt]
      simp only [show ¬(21 = 0) by decide, ↓reduceIte, lt_irrefl, show 21 ≤ 24 by decide,
        show ¬(21 ≤ 4) by decide, show ¬(21 ≤ 13) by decide, show ¬(21 ≤ 17) by decide,
        show ¬(21 = 18) by decide, show ¬(21 = 19) by decide, show ¬(21 = 20) by decide,
        inputSymAt_eq_nat]
      have hsimCat' : (if decide (wState (Fintype.card State) (st.query.savedNode - 1) ≠ 0 ∧
            1 ≤ wCatPos (Fintype.card State) (kmpsParams M eS dM pM w).n
              (kmpsParams M eS dM pM w).c (st.query.savedNode - 1) ∧
            wCatPos (Fintype.card State) (kmpsParams M eS dM pM w).n
              (kmpsParams M eS dM pM w).c (st.query.savedNode - 1) ≤ (kmpsParams M eS dM pM w).c) =
            true then catalyticTape cat (cell : ℤ) else none) = (F.catCell wCode).map x.2 :=
        hsimCat
      rw [hsimCat']
      have hres1 : ptmStepFlat M eS (kmpsParams M eS dM pM w).n (kmpsParams M eS dM pM w).s
            (kmpsParams M eS dM pM w).c (kmpsParams M eS dM pM w).pow3 false st.query.coin
            (st.query.savedNode - 1) (inputSymAtNat w ip) ((F.catCell wCode).map x.2) =
          (true, nx + 1, fl) := hres_eq
      rw [hres1]
      have hleW : nx + 1 ≤ (kmpsParams M eS dM pM w).wCard := by rw [hpW]; omega
      simp [ptmFlatNext, ptmFlatFlip, hleW, cat1, p, moveInputPos_stay]
    have hB13 : st13.Bounded B :=
      (hB21b.with_head_mode ((by decide : 13 ≤ 64).trans h64)).with_tour (by omega) htsiB htrB
        (Nat.zero_le _) (Nat.zero_le _) h2kB ((by decide : 22 ≤ 64).trans h64)
    have hfl_on : fl = true → onCell = true := fun hfl =>
      ptmStepCode_flip_implies_onCell M eS w.length p.s p.c (pow3Window p.s) wCode.val nx
        st.query.coin _ _ (hfl ▸ hsc)
    obtain ⟨hslice1, _⟩ := flipBitList_active_slice M eS w p.s p.c st.comp.actOff cTot cat
      hlenCat (by omega) wCode st.head.tgtCat fl hfl_on
    obtain ⟨s, cnt', cat2, in2, cat2Pos, scanI2, ret2, fwd2, scanU2, hin2, hs_le, hlen2,
      hcat2, hslice2, hout2, hbr2, hreach13, hB2⟩ :=
      reaches_unwindBounded M eS dM pM hcTot st13 cat1
        (by rw [length_ite_flipBitList, hlenCat]) hp rfl
        (by rw [show st13.params.wCard = W by rw [hp]; rfl]; dsimp only [st13]; omega)
        (Nat.zero_le _) (by dsimp only [st13]; simp only [Nat.zero_add, Nat.sub_zero]; exact h2kB)
        hoff hB13 hip hip hcellC hcellC
    set x1 : LocalCatForest.Vertex W p.c × Bool :=
      ((some ⟨nx, hlt⟩, catSlice cat1 st.comp.actOff p.c), true)
    set x2 := F.tourPrev^[s] x1
    have hnode1 : nodeOf W (nx + 1) hlt = some ⟨nx, hlt⟩ := by simp [nodeOf]
    have hnode13 : st13.tour.node ≤ W := by dsimp only [st13]; omega
    have hst13x : ((nodeOf W st13.tour.node hnode13,
        catSlice cat1 st13.comp.actOff p.c), st13.tour.dir) = x1 := by
      dsimp only [st13, st21b, st21a, stA, x1]; exact Prod.ext (Prod.ext hnode1 rfl) rfl
    have hhit_eq : (decide (valOf x2.1.1 = 0) && x2.2 && decide (cnt' = st.query.v)) = hit := by
      have hbr_eq : boundedRank F p.kThr x1.1 =
          if x2.1.1.isNone && x2.2 then some cnt' else none := by
        unfold boundedRank
        have hbr2' := hbr2.symm
        simp only [st13, st21b, st21a, stA, Nat.sub_zero, x2] at hbr2' ⊢
        exact hbr2'
      have hhit_def : hit = decide (boundedRank F p.kThr x1.1 = some st.query.v) := by
        dsimp only [hit, ptmStepHitsRank]
        have hip_eq : wInPos (Fintype.card State) w.length wCode.val = ip := by
          dsimp only [ip]; rw [hpn]
        dsimp only [x]
        rw [hip_eq]
        have hsc' : ptmStepCode M eS w.length p.s p.c (pow3Window p.s) false st.query.coin
            wCode.val (inputSymAtNat w ip)
            (((ptmForest M eS w p.s p.c).catCell wCode).map (catSlice cat st.comp.actOff p.c)) =
            some (some nx, fl) := hsc
        rw [hsc']; dsimp only
        rw [dite_eq_left (show nx < ptmWCard k (Fintype.card State) w.length p.s p.c from hlt)]
        have hslice1' : (if fl = true then flipBitAt (catSlice cat st.comp.actOff p.c)
            ((ptmForest M eS w p.s p.c).catCell wCode)
            else catSlice cat st.comp.actOff p.c) = catSlice cat1 st.comp.actOff p.c := hslice1.symm
        rw [hslice1']
      rw [hhit_def, hbr_eq]
      cases hx2 : x2.1.1 <;> cases hd2 : x2.2 <;> simp [valOf]
    let st22 : KMPSState :=
      { st13 with
        head := { st13.head with
          mode := 22, inPos := in2, tgtIn := in2, catPos := cat2Pos, tgtCat := cat2Pos },
        tour := { st13.tour with
          fwd := fwd2, node := valOf x2.1.1, dir := x2.2, scanUp := scanU2, scanIdx := scanI2,
          ret := ret2, steps := s, cnt := cnt' } }
    let st9 : KMPSState :=
      { st22 with
        head := { st22.head with mode := 9 },
        query := { st22.query with val := st.query.val + hit.toNat },
        tour := { st22.tour with fwd := true, goal := s, steps := 0, loopRet := 23 } }
    have hB22 : st22.Bounded B := by
      simp only [st13, st21b, st21a, stA, Nat.zero_add] at hB2 ⊢; exact hB2
    have hstep22 : (kmpsStepMachine M eS dM pM).macroStep w (kmpsCfg w st22 hin2 cat2) =
        kmpsCfg w st9 hin2 cat2 := by
      simp only [CatalyticStepMachine.macroStep, kmpsStepMachine, kmpsStep, kmpsStepQuery,
        kmpsCfg, st22, st9, st13, st21b, st21a, stA, StepDir.toInt]
      simp [hhit_eq, moveInputPos_stay]
    obtain ⟨htn22, htsi22, htr22, _, htc22, _, _⟩ := hB22.tour_le
    have hsB : s ≤ B := by
      dsimp only [st13] at hs_le; dsimp only [p, B] at h2kB ⊢; omega
    have hB9 : st9.Bounded B :=
      ((hB22.with_head_mode ((by decide : 9 ≤ 64).trans h64)).with_query hquB hqvB
        (by cases hit <;> (simp only [Bool.toNat_false, Bool.toNat_true]; omega))
        hqsnB hqssB hcellB).with_tour htn22 htsi22 htr22 (Nat.zero_le _) htc22
        hsB ((by decide : 23 ≤ 64).trans h64)
    have hnode9 : st9.tour.node ≤ st9.params.wCard := by
      dsimp only [st9, st22, st13, st21b, st21a, stA]
      rw [show st.params.wCard = W by rw [hp]; rfl]; exact valOf_le x2.1.1
    obtain ⟨cat3, in3, cat3Pos, scanI3, ret3, scanU3, hin3, hlen3, hcat3, hslice3, hout3,
      hreach9, hB3⟩ :=
      reaches_tourWalkN M eS dM pM hcTot st9 cat2 hlen2 hp rfl hnode9 (Nat.zero_le _) hoff hB9
        hin2 hin2 hcat2 hcat2
    have hback : F.tourNext^[s] x2 = x1 := F.tourNext_iterate_tourPrev s x1
    have hslice2' : catSlice cat2 st.comp.actOff p.c = x2.1.2 := by
      simp only [st13, st21b, st21a, stA] at hslice2 ⊢; exact hslice2
    have hst9x : ((nodeOf W (valOf x2.1.1) (valOf_le x2.1.1),
        catSlice cat2 st.comp.actOff p.c), x2.2) = x2 := by
      rw [nodeOf_valOf, hslice2']
    dsimp only [p, W, F] at hst9x hback
    have hcat3_eq : cat3 = cat1 := list_eq_of_slice_and_outside
      (by rw [length_ite_flipBitList, hlenCat]) hlen3
      (by simp only [st9, st22, st13, st21b, st21a, stA, Nat.sub_zero, ↓reduceIte, hst9x,
            hback] at hslice3 ⊢; exact hslice3)
      (fun j hj hout => (hout3 j hj hout).trans (hout2 j hj hout))
    let st23 : KMPSState :=
      { st9 with
        head := { st9.head with
          mode := 23, inPos := in3, tgtIn := in3, catPos := cat3Pos, tgtCat := cat3Pos },
        tour := { st9.tour with
          node := nx + 1, dir := true, scanUp := scanU3, scanIdx := scanI3, ret := ret3,
          steps := s } }
    have hB23 : st23.Bounded B := by
      simp only [st9, st22, st13, st21b, st21a, stA, Nat.sub_zero, ↓reduceIte, hst9x,
        hback, tourCode_eq_proj] at hB3
      simpa only [st23, st9, st22, st13, st21b, st21a, stA, x1, valOf] using hB3
    let st24a : KMPSState := { st23 with head := { st23.head with mode := 24, tgtCat := cell } }
    have hstep23 : (kmpsStepMachine M eS dM pM).macroStep w (kmpsCfg w st23 hin3 cat1) =
        kmpsCfg w st24a hin3 cat1 := by
      simp [CatalyticStepMachine.macroStep, kmpsStepMachine, kmpsStep, kmpsStepQuery, kmpsCfg,
        st23, st24a, st9, st22, st13, st21b, st21a, moveInputPos_stay, StepDir.toInt]
    obtain ⟨_, hi23, hti23, hc23, _⟩ := hB23.head_le
    have hB24a : st24a.Bounded B :=
      hB23.with_head ((by decide : 24 ≤ 64).trans h64) hi23 hti23 hc23 hcellB
    have hal24 := reaches_align M eS dM pM st24a cat1 (by dsimp only [st24a]; decide) hB24a hin3
      hin3 hcat3 hcellC
    let st24b : KMPSState := { st24a with head := { st24a.head with catPos := cell } }
    have hB24b : st24b.Bounded B := hB24a.with_head_align
    have hcat_unflip : (if fl then flipBitList cat1 cell else cat1) = cat := by
      dsimp only [cat1]; cases fl
      · rfl
      · have hcell_lt : cell < cTot := by
          have hon := hfl_on rfl
          dsimp only [cell]; simp only [hon, ↓reduceIte]
          simp only [onCell, decide_eq_true_eq] at hon; omega
        simp only [↓reduceIte]
        refine list_eq_of_length_and_getD (by simp) fun j hj => ?_
        simp only [length_flipBitList, hlenCat] at hj
        rw [getD_flipBitList (by rw [length_flipBitList, hlenCat]; exact hcell_lt)]
        by_cases hjc : j = cell
        · subst hjc
          rw [ite_eq_left rfl, getD_flipBitList (by rw [hlenCat]; exact hcell_lt), ite_eq_left rfl]
          simp
        · rw [ite_eq_right hjc, getD_flipBitList (by rw [hlenCat]; exact hcell_lt),
            ite_eq_right hjc]
    have hr13' : KMPSReaches M eS dM pM w B cTot (kmpsCfg w st13 hip cat1)
        (kmpsCfg w st22 hin2 cat2) := by
      simp only [st13, st21b, st21a, stA, Nat.zero_add] at hreach13 ⊢; exact hreach13
    have hr9' : KMPSReaches M eS dM pM w B cTot (kmpsCfg w st9 hin2 cat2)
        (kmpsCfg w st23 hin3 cat1) := by
      simp only [st9, st22, st13, st21b, st21a, stA, Nat.sub_zero, ↓reduceIte, hst9x,
        hback, hcat3_eq, tourCode_eq_proj] at hreach9
      simpa only [st23, st9, st22, st13, st21b, st21a, stA, x1, valOf] using hreach9
    have hr_to_24b :=
      ((((hr_to_21b.trans (KMPSReaches.kmpsSingle hstep21 hB21b hcellC hcellC)).trans
        hr13').trans (KMPSReaches.kmpsSingle hstep22 hB22 hcat2 hcat2)).trans hr9').trans
      ((KMPSReaches.kmpsSingle hstep23 hB23 hcat3 hcat3).trans (by simpa only [st24b] using hal24))
    refine ⟨in3, cell, st24b.query, st24b.tour, hin3, hcellC, rfl, rfl, rfl, rfl, rfl, ?_⟩
    cases hc : st.query.coin
    · let stOut : KMPSState :=
        { st24b with
          head := { st24b.head with mode := 20 },
          query := { st24b.query with coin := true } }
      have hstep24 : (kmpsStepMachine M eS dM pM).macroStep w (kmpsCfg w st24b hin3 cat1) =
          kmpsCfg w stOut hin3 cat := by
        simp only [CatalyticStepMachine.macroStep, kmpsStepMachine, kmpsStep, kmpsStepQuery,
          kmpsCfg, st24b, st24a, st23, st9, st22, st13, st21b, st21a, stA, stOut, hc,
          StepDir.toInt]
        simp only [show ¬(24 = 0) by decide, show ¬(24 ≤ 4) by decide, show ¬(24 ≤ 13) by decide,
          show ¬(24 ≤ 17) by decide, show 24 ≤ 24 by decide, show ¬(24 = 18) by decide,
          show ¬(24 = 19) by decide, show ¬(24 = 20) by decide, show ¬(24 = 21) by decide,
          show ¬(24 = 22) by decide, show ¬(24 = 23) by decide, lt_irrefl, Bool.not_false,
          ↓reduceIte, flipCell_catalyticTape_ite, hcat_unflip, moveInputPos_stay, add_zero]
      obtain ⟨hqu24, hqv24, hqva24, hqsn24, hqss24, hqsc24⟩ := hB24b.query_le
      simpa only [hc, Bool.not_false, ↓reduceIte] using
        ⟨hr_to_24b.trans (KMPSReaches.kmpsSingle hstep24 hB24b hcellC hcellC),
          (hB24b.with_head_mode ((by decide : 20 ≤ 64).trans h64)).with_query hqu24 hqv24 hqva24
            hqsn24 hqss24 hqsc24⟩
    · let stOut : KMPSState :=
        { st24b with
          head := { st24b.head with mode := 9 },
          tour := { st24b.tour with
            fwd := false, node := st.query.savedNode, dir := true,
            goal := st.query.savedSteps, steps := 0, loopRet := 27 } }
      have hstep24 : (kmpsStepMachine M eS dM pM).macroStep w (kmpsCfg w st24b hin3 cat1) =
          kmpsCfg w stOut hin3 cat := by
        simp only [CatalyticStepMachine.macroStep, kmpsStepMachine, kmpsStep, kmpsStepQuery,
          kmpsCfg, st24b, st24a, st23, st9, st22, st13, st21b, st21a, stA, stOut, hc,
          StepDir.toInt]
        simp only [show ¬(24 = 0) by decide, show ¬(24 ≤ 4) by decide, show ¬(24 ≤ 13) by decide,
          show ¬(24 ≤ 17) by decide, show 24 ≤ 24 by decide, show ¬(24 = 18) by decide,
          show ¬(24 = 19) by decide, show ¬(24 = 20) by decide, show ¬(24 = 21) by decide,
          show ¬(24 = 22) by decide, show ¬(24 = 23) by decide, lt_irrefl, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte, flipCell_catalyticTape_ite, hcat_unflip,
          moveInputPos_stay, add_zero]
      obtain ⟨_, htsi24, htr24, _, htc24, _, _⟩ := hB24b.tour_le
      simpa only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] using
        ⟨hr_to_24b.trans (KMPSReaches.kmpsSingle hstep24 hB24b hcellC hcellC),
          (hB24b.with_head_mode ((by decide : 9 ≤ 64).trans h64)).with_tour hqsnB htsi24 htr24
            (Nat.zero_le _) htc24 hqssB ((by decide : 27 ≤ 64).trans h64)⟩
  · have hhit0 : hit = false := by
      dsimp only [hit, ptmStepHitsRank, x, F]
      have hip_eq : wInPos (Fintype.card State) w.length wCode.val = ip := by
        dsimp only [ip]; rw [hpn]
      rw [hip_eq]
      cases hsc : ptmStepCode M eS w.length p.s p.c (pow3Window p.s) false st.query.coin wCode.val
          (inputSymAtNat w ip) ((F.catCell wCode).map x.2) with
      | none => rfl
      | some q0 =>
        rcases q0 with ⟨_ | nx, fl⟩
        · rfl
        · have hge : ¬ nx < ptmWCard k (Fintype.card State) w.length p.s p.c :=
            fun hlt => hvalid ⟨nx, fl, hlt, hsc⟩
          simp [hge]
    have hcondF :
        let p0 := st21b.params
        let w0 := st21b.query.savedNode - 1
        let cp0 := wCatPos (Fintype.card State) p0.n p0.c w0
        let onCell0 := decide (wState (Fintype.card State) w0 ≠ 0 ∧ 1 ≤ cp0 ∧ cp0 ≤ p0.c)
        let simCat0 := if onCell0 then catalyticTape cat (st21b.head.catPos : ℤ) else none
        let res0 := ptmStepFlat M eS p0.n p0.s p0.c p0.pow3 false st21b.query.coin w0
          (inputSymAt w ⟨st21b.head.inPos, hip⟩) simCat0
        (res0.1 && decide (0 < res0.2.1) && decide (res0.2.1 ≤ p0.wCard)) = false := by
      dsimp only [st21b, st21a, stA]
      simp only [hp, inputSymAt_eq_nat]
      have hsimCat' : (if decide (wState (Fintype.card State) (st.query.savedNode - 1) ≠ 0 ∧
            1 ≤ wCatPos (Fintype.card State) (kmpsParams M eS dM pM w).n
              (kmpsParams M eS dM pM w).c (st.query.savedNode - 1) ∧
            wCatPos (Fintype.card State) (kmpsParams M eS dM pM w).n
              (kmpsParams M eS dM pM w).c (st.query.savedNode - 1) ≤ (kmpsParams M eS dM pM w).c) =
            true then catalyticTape cat (cell : ℤ) else none) = (F.catCell wCode).map x.2 :=
        hsimCat
      rw [hsimCat']
      dsimp only [ptmStepFlat]
      change ((match ptmStepCode M eS w.length p.s p.c (pow3Window p.s) false st.query.coin
            wCode.val (inputSymAtNat w ip) ((F.catCell wCode).map x.2) with
          | none => (false, 0, false)
          | some (none, flip) => (true, 0, flip)
          | some (some nx, flip) => (true, nx + 1, flip)).1 &&
        decide (0 < (match ptmStepCode M eS w.length p.s p.c (pow3Window p.s) false st.query.coin
            wCode.val (inputSymAtNat w ip) ((F.catCell wCode).map x.2) with
          | none => (false, 0, false)
          | some (none, flip) => (true, 0, flip)
          | some (some nx, flip) => (true, nx + 1, flip)).2.1) &&
        decide ((match ptmStepCode M eS w.length p.s p.c (pow3Window p.s) false st.query.coin
            wCode.val (inputSymAtNat w ip) ((F.catCell wCode).map x.2) with
          | none => (false, 0, false)
          | some (none, flip) => (true, 0, flip)
          | some (some nx, flip) => (true, nx + 1, flip)).2.1 ≤ W)) = false
      cases hsc : ptmStepCode M eS w.length p.s p.c (pow3Window p.s) false st.query.coin wCode.val
          (inputSymAtNat w ip) ((F.catCell wCode).map x.2) with
      | none => rfl
      | some q0 =>
        rcases q0 with ⟨_ | nx, fl⟩
        · rfl
        · have hge : ¬ nx < W := fun hlt => hvalid ⟨nx, fl, hlt, hsc⟩
          simp [show ¬ nx + 1 ≤ W by omega]
    obtain ⟨hmiss, hBmiss⟩ := reaches_queryCoin_miss M eS dM pM st21b cat rfl rfl rfl hB21b
      hip hcellC hcondF
    have htot := KMPSReaches.trans (B := B) hr_to_21b hmiss
    refine ⟨ip, cell, st21b.query, st.tour, hip, hcellC, rfl, rfl,
      by dsimp only [st21b, st21a, stA]; rw [hhit0]; rfl, rfl, rfl, ?_⟩
    cases hc : st.query.coin <;> (
      simp only [st21b, st21a, stA, hc, Bool.not_false, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte] at htot hBmiss ⊢
      exact ⟨htot, hBmiss⟩)

/-- **On-the-fly matrix entry oracle (`modes 18..24`)**: on any small tree `|treeFinset σ| < K`,
computes `query.val = ptmTreeMatrix M eS w s c σ K u v`, returns to `mode = 27`, and restores
the entire catalytic tape `cat` bit-for-bit. -/
theorem reaches_queryEntry {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot : ℕ}
    (hcTot : kmpsCNeed k (Fintype.card State) dM pM w.length ≤ cTot)
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : st.params = kmpsParams M eS dM pM w)
    (hmode : st.head.mode = 18)
    (hu : st.query.u ≤ st.params.kThr) (hv : st.query.v ≤ st.params.kThr)
    (hsmall : ((ptmForest M eS w st.params.s st.params.c).treeFinset
      (catSlice cat st.comp.actOff st.params.c)).card < st.params.kThr)
    (hoff : st.comp.actOff + st.params.c ≤ kmpsCNeed k (Fintype.card State) dM pM w.length)
    (hB : st.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length))
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let p := kmpsParams M eS dM pM w
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    let σ := catSlice cat st.comp.actOff p.c
    let entry := ptmTreeMatrix M eS w p.s p.c σ p.kThr
      ⟨st.query.u, by rw [show p = st.params from hp.symm]; omega⟩
      ⟨st.query.v, by rw [show p = st.params from hp.symm]; omega⟩
    ∃ (inP' catP' : ℕ) (q' : KMPSQuery) (tr' : KMPSTour) (hin' : inP' < w.length + 2),
      catP' ≤ cTot ∧ q'.val = entry ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := 27, inPos := inP', tgtIn := inP', catPos := catP', tgtCat := catP' },
          query := q', tour := tr' }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' hin' cat) ∧
        st'.Bounded B := by
  intro p B σ entry
  obtain ⟨_, _, _, _, h64⟩ := kmpsParams_bounds M eS dM pM w
  obtain ⟨hquB, hqvB, _, hqsnB, hqssB, hqscB⟩ := hB.query_le
  obtain ⟨_, htsiB, htrB, _, _, _, _⟩ := hB.tour_le
  let F := ptmForest M eS w p.s p.c
  have hal18 := reaches_align M eS dM pM st cat (by omega) hB hin htgtIn hcat htgtCat
  let stA : KMPSState :=
    { st with head := { st.head with inPos := st.head.tgtIn, catPos := st.head.tgtCat } }
  by_cases huK : st.query.u = p.kThr
  · let stOut : KMPSState :=
      { stA with
        head := { stA.head with mode := 27 },
        query := { st.query with val := 0, coin := false } }
    have hstep18 : (kmpsStepMachine M eS dM pM).macroStep w (kmpsCfg w stA htgtIn cat) =
        kmpsCfg w stOut htgtIn cat := by
      simp [CatalyticStepMachine.macroStep, kmpsStepMachine, kmpsStep, kmpsStepQuery, kmpsCfg,
        stA, stOut, hmode, hp, huK, p, moveInputPos_stay, StepDir.toInt]
    refine ⟨st.head.tgtIn, st.head.tgtCat, stOut.query, st.tour, htgtIn, htgtCat,
      by dsimp only [stOut, entry, ptmTreeMatrix, Matrix.of_apply]; simp [huK],
      hal18.trans (KMPSReaches.kmpsSingle hstep18 hB.with_head_align htgtCat htgtCat),
      (hB.with_head_align.with_head_mode ((by decide : 27 ≤ 64).trans h64)).with_query hquB hqvB
        (Nat.zero_le _) hqsnB hqssB hqscB⟩
  · have huLt : st.query.u < p.kThr := by rw [hp] at hu; dsimp only [p] at huK ⊢; omega
    let st11 : KMPSState :=
      { stA with
        head := { stA.head with mode := 11 },
        query := { st.query with val := 0, coin := false },
        tour := { st.tour with
          fwd := true, node := 0, dir := true, steps := 0, cnt := 0,
          goal := st.query.u, loopRet := 19 } }
    have hstep18 : (kmpsStepMachine M eS dM pM).macroStep w (kmpsCfg w stA htgtIn cat) =
        kmpsCfg w st11 htgtIn cat := by
      simp [CatalyticStepMachine.macroStep, kmpsStepMachine, kmpsStep, kmpsStepQuery, kmpsCfg,
        stA, st11, hmode, hp, huK, p, moveInputPos_stay, StepDir.toInt]
    have hB11 : st11.Bounded B :=
      ((hB.with_head_align.with_head_mode ((by decide : 11 ≤ 64).trans h64)).with_query hquB hqvB
        (Nat.zero_le _) hqsnB hqssB hqscB).with_tour (Nat.zero_le _) htsiB htrB (Nat.zero_le _)
        (Nat.zero_le _) hquB ((by decide : 19 ≤ 64).trans h64)
    obtain ⟨T, cnt1, cat1, in1, cat1Pos, scanI1, ret1, scanU1, hin1, _, hlen1, hcat1,
      hslice1, hout1, hltSpec, hgeSpec, hreach11, hB1⟩ :=
      reaches_findRank M eS dM pM hcTot st11 cat hlenCat hp rfl rfl rfl rfl rfl rfl hu
        (Or.inr hsmall) hoff hB11 htgtIn htgtIn htgtCat htgtCat
    set x1 := F.tourNext^[T] ((none, σ), true)
    let st19 : KMPSState :=
      { st11 with
        head := { st11.head with
          mode := 19, inPos := in1, tgtIn := in1, catPos := cat1Pos, tgtCat := cat1Pos },
        tour := { st11.tour with
          node := valOf x1.1.1, dir := x1.2, scanUp := scanU1, scanIdx := scanI1,
          ret := ret1, steps := T, cnt := cnt1 } }
    have hr_to_19 :=
      (hal18.trans (KMPSReaches.kmpsSingle hstep18 hB.with_head_align htgtCat htgtCat)).trans
        hreach11
    by_cases huIn : st.query.u < (F.treeFinset σ).card
    · obtain ⟨hTlt, hd1, hcnt1, hcntEq⟩ := hltSpec huIn
      have hrv : rankVertex F σ st.query.u = some x1.1 :=
        rankVertex_eq_some_of_tourStep F huIn hTlt hd1 hcnt1
      by_cases hxn : x1.1.1 = none
      · let stOut : KMPSState := { st19 with head := { st19.head with mode := 27 } }
        have hstep19 : (kmpsStepMachine M eS dM pM).macroStep w (kmpsCfg w st19 hin1 cat1) =
            kmpsCfg w stOut hin1 cat1 := by
          simp [CatalyticStepMachine.macroStep, kmpsStepMachine, kmpsStep, kmpsStepQuery, kmpsCfg,
            st19, stOut, st11, stA, hcntEq, hxn, valOf, moveInputPos_stay, StepDir.toInt]
        have hT0 : T = 0 := by
          by_contra hne; exact F.tourNext_ne_root_true (by omega) hTlt ⟨hxn, hd1⟩
        have hcat1_eq : cat1 = cat := list_eq_of_slice_and_outside hlenCat hlen1
          (by simpa only [x1, hT0, Function.iterate_zero_apply, tourTape_eq_proj] using hslice1)
          hout1
        refine ⟨in1, cat1Pos, st19.query, st19.tour, hin1, hcat1, ?_,
          by simpa only [hcat1_eq] using
              hr_to_19.trans (KMPSReaches.kmpsSingle hstep19 hB1 hcat1 hcat1),
          hB1.with_head_mode ((by decide : 27 ≤ 64).trans h64)⟩
        dsimp only [st19, st11, entry, ptmTreeMatrix, Matrix.of_apply]
        simp only [huLt, ↓reduceIte]
        rw [show rankVertex (ptmForest M eS w p.s p.c) σ st.query.u = some x1.1 from hrv]
        by_cases hvLt : st.query.v < p.kThr <;> simp [hvLt, ptmStepHitsRank, hxn]
      · obtain ⟨wCode, hwEq⟩ :
            ∃ wCode : Fin (ptmWCard k (Fintype.card State) w.length p.s p.c), x1.1.1 = some wCode :=
          Option.ne_none_iff_exists'.mp hxn
        let W := ptmWCard k (Fintype.card State) w.length p.s p.c
        obtain ⟨htn1, htsi1, htr1, hts1, htc1, _, _⟩ := hB1.tour_le
        by_cases hvK : st.query.v = p.kThr
        · let accVal := if wState (Fintype.card State) wCode.val = 0 ∧
              wOut (Fintype.card State) wCode.val = 1 then 1 else 0
          let st9 : KMPSState :=
            { st19 with
              head := { st19.head with mode := 9 },
              query := { st19.query with val := accVal },
              tour := { st19.tour with fwd := false, goal := T, steps := 0, loopRet := 27 } }
          have hstep19 : (kmpsStepMachine M eS dM pM).macroStep w (kmpsCfg w st19 hin1 cat1) =
              kmpsCfg w st9 hin1 cat1 := by
            simp [CatalyticStepMachine.macroStep, kmpsStepMachine, kmpsStep, kmpsStepQuery,
              kmpsCfg, st19, st9, st11, stA, hp, p, hcntEq, hwEq, valOf, hvK, accVal,
              moveInputPos_stay, StepDir.toInt]
          have hB9 : st9.Bounded B :=
            ((hB1.with_head_mode ((by decide : 9 ≤ 64).trans h64)).with_query hquB hqvB
              (by dsimp only [accVal]; split_ifs <;> omega) hqsnB hqssB hqscB).with_tour
              htn1 htsi1 htr1 (Nat.zero_le _) htc1 hts1 ((by decide : 27 ≤ 64).trans h64)
          have hnode9 : st9.tour.node ≤ st9.params.wCard := by
            dsimp only [st9, st19, st11, stA]
            rw [show st.params.wCard = W by rw [hp]; rfl]; exact valOf_le x1.1.1
          obtain ⟨cat2, in2, cat2Pos, scanI2, ret2, scanU2, hin2, hlen2, hcat2, hslice2, hout2,
            hreach9, hB2⟩ :=
            reaches_tourWalkN M eS dM pM hcTot st9 cat1 hlen1 hp rfl hnode9 (Nat.zero_le _) hoff
              hB9 hin1 hin1 hcat1 hcat1
          have hback : F.tourPrev^[T] x1 = ((none, σ), true) := F.tourPrev_iterate_tourNext T _
          have hst9x : ((nodeOf W st9.tour.node
              (by rw [show W = st9.params.wCard by rw [hp]; rfl]; exact hnode9),
              catSlice cat1 st9.comp.actOff p.c), st9.tour.dir) = x1 := by
            dsimp only [st9, st19, st11, stA]
            rw [nodeOf_valOf, hslice1, tourTape_eq_proj]
          dsimp only [p, W, F, σ] at hst9x hback
          have hcat2_eq : cat2 = cat := list_eq_of_slice_and_outside hlenCat hlen2
            (by simp only [st9, st19, st11, stA, Nat.sub_zero, Bool.false_eq_true, ↓reduceIte,
                  hst9x, hback] at hslice2 ⊢; exact hslice2)
            (fun j hj hout => (hout2 j hj hout).trans (hout1 j hj hout))
          refine ⟨in2, cat2Pos, st9.query, _, hin2, hcat2, ?_,
            by simpa only [hcat2_eq] using
              (hr_to_19.trans (KMPSReaches.kmpsSingle hstep19 hB1 hcat1 hcat1)).trans hreach9, hB2⟩
          dsimp only [st9, entry, ptmTreeMatrix, Matrix.of_apply]
          simp only [huLt, ↓reduceIte]
          rw [show rankVertex (ptmForest M eS w p.s p.c) σ st.query.u = some x1.1 from hrv]
          simp [hvK, hwEq, accVal]
        · have hvLt : st.query.v < p.kThr := by rw [hp] at hv; dsimp only [p] at hvK ⊢; omega
          let st20 : KMPSState :=
            { st19 with
              head := { st19.head with mode := 20 },
              query := { st19.query with
                savedNode := wCode.val + 1, savedSteps := T, coin := false } }
          have hstep19 : (kmpsStepMachine M eS dM pM).macroStep w (kmpsCfg w st19 hin1 cat1) =
              kmpsCfg w st20 hin1 cat1 := by
            simp [CatalyticStepMachine.macroStep, kmpsStepMachine, kmpsStep, kmpsStepQuery,
              kmpsCfg, st19, st20, st11, stA, hp, p, hcntEq, hwEq, valOf, hvK,
              moveInputPos_stay, StepDir.toInt]
          have hB20 : st20.Bounded B :=
            (hB1.with_head_mode ((by decide : 20 ≤ 64).trans h64)).with_query hquB hqvB
              (Nat.zero_le _)
              (by simpa only [st19, tourCode_eq_proj, hwEq, valOf] using htn1) hts1 hqscB
          obtain ⟨in2, cat2Pos, q2, tr2, hin2, hcat2, hqu2, hqv2, hqval2, hqsn2, hqss2,
            hreachC0, hBC0⟩ :=
            reaches_queryCoin M eS dM pM hcTot st20 cat1 hlen1 hp rfl (Nat.succ_pos _)
              (by rw [show st20.params.wCard = W by rw [hp]; rfl]; exact wCode.isLt) (Nat.zero_le _)
              hoff hB20 hin1 hin1 hcat1 hcat1
          let st20b : KMPSState :=
            { st20 with
              head := { st20.head with
                mode := 20, inPos := in2, tgtIn := in2, catPos := cat2Pos, tgtCat := cat2Pos },
              query := { q2 with coin := true }, tour := tr2 }
          have hval2_le : q2.val ≤ 1 := by
            rw [hqval2]; dsimp only [st20, st19, st11]; rw [Nat.zero_add]
            have hle1 : ∀ b : Bool, b.toNat ≤ 1 := fun b => by cases b <;> decide
            exact hle1 _
          obtain ⟨in3, cat3Pos, q3, tr3, hin3, hcat3, _, _, hqval3, _, _, hreachC1, hBC1⟩ :=
            reaches_queryCoin M eS dM pM hcTot st20b cat1 hlen1 hp rfl
              (by dsimp only [st20b]; rw [hqsn2]; exact Nat.succ_pos _)
              (by dsimp only [st20b]; rw [hqsn2, show st20.params.wCard = W by rw [hp]; rfl]
                  exact wCode.isLt)
              hval2_le hoff
              (by simpa only [st20, Bool.not_false, ↓reduceIte] using hBC0)
              hin2 hin2 hcat2 hcat2
          let st9 : KMPSState :=
            { st20b with
              head := { st20b.head with
                mode := 9, inPos := in3, tgtIn := in3, catPos := cat3Pos, tgtCat := cat3Pos },
              query := q3,
              tour := { tr3 with
                fwd := false, node := wCode.val + 1, dir := true,
                goal := T, steps := 0, loopRet := 27 } }
          have hB9 : st9.Bounded B := by
            simpa only [st20b, hqsn2, hqss2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] using
              hBC1
          obtain ⟨cat2, in4, cat4Pos, scanI4, ret4, scanU4, hin4, hlen4, hcat4, hslice4, hout4,
            hreach9, hB4⟩ :=
            reaches_tourWalkN M eS dM pM hcTot st9 cat1 hlen1 hp rfl
              (by rw [show st9.params.wCard = W by rw [hp]; rfl]; exact wCode.isLt)
              (Nat.zero_le _) hoff hB9 hin3 hin3 hcat3 hcat3
          have hback : F.tourPrev^[T] x1 = ((none, σ), true) := F.tourPrev_iterate_tourNext T _
          have hx1_eq : ((nodeOf W (wCode.val + 1) wCode.isLt,
              catSlice cat1 st.comp.actOff p.c), true) = x1 :=
            Prod.ext (Prod.ext (by rw [hwEq]; simp [nodeOf]) hslice1) hd1.symm
          dsimp only [p, W, F, σ] at hx1_eq hback
          have hcat2_eq : cat2 = cat := list_eq_of_slice_and_outside hlenCat hlen4
            (by simp only [st9, st20b, st20, st19, st11, stA, Nat.sub_zero, Bool.false_eq_true,
                  ↓reduceIte, hx1_eq, hback] at hslice4 ⊢; exact hslice4)
            (fun j hj hout => (hout4 j hj hout).trans (hout1 j hj hout))
          have hq3_eq : q3.val = entry := by
            have hx1v : (some wCode, catSlice cat1 st.comp.actOff p.c) = x1.1 :=
              Prod.ext hwEq.symm hslice1
            have hsn2 : q2.savedNode = wCode.val + 1 := hqsn2
            have hfinEq : (⟨q2.savedNode - 1, by rw [hsn2]; exact wCode.isLt⟩ : Fin W) =
                wCode := Fin.ext (by dsimp only; omega)
            rw [hqval3]; dsimp only [st20b]; rw [hqv2, hqval2]
            dsimp only [st20, st19, st11, stA]
            rw [Nat.zero_add]
            dsimp only [entry, ptmTreeMatrix, Matrix.of_apply]
            simp only [huLt, ↓reduceIte]
            rw [show rankVertex (ptmForest M eS w p.s p.c) σ st.query.u = some x1.1 from hrv]
            simp only [hvLt, ↓reduceIte]
            have hfinEq0 :
                (⟨wCode.val + 1 - 1, by simp only [add_tsub_cancel_right]; exact wCode.isLt⟩ :
                  Fin W) = wCode :=
              Fin.ext (by simp)
            dsimp only [p, W] at hfinEq hfinEq0 hx1v
            rw [hfinEq, hfinEq0, hx1v]
          have hrC0' : KMPSReaches M eS dM pM w B cTot (kmpsCfg w st20 hin1 cat1)
              (kmpsCfg w st20b hin2 cat1) := by
            simpa only [st20, Bool.not_false, ↓reduceIte] using hreachC0
          have hrC1' : KMPSReaches M eS dM pM w B cTot (kmpsCfg w st20b hin2 cat1)
              (kmpsCfg w st9 hin3 cat1) := by
            simpa only [st20b, hqsn2, hqss2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] using
              hreachC1
          refine ⟨in4, cat4Pos, q3, _, hin4, hcat4, hq3_eq, ?_, hB4⟩
          simpa only [hcat2_eq] using
            (((hr_to_19.trans (KMPSReaches.kmpsSingle hstep19 hB1 hcat1 hcat1)).trans hrC0').trans
              hrC1').trans hreach9
    · have huGe : (F.treeFinset σ).card ≤ st.query.u := by omega
      obtain ⟨hx1_eq, hcat1_eq⟩ := hgeSpec huGe
      have hrv : rankVertex F σ st.query.u = none := by unfold rankVertex; simp [huIn]
      let stOut : KMPSState := { st19 with head := { st19.head with mode := 27 } }
      have hstep19 : (kmpsStepMachine M eS dM pM).macroStep w (kmpsCfg w st19 hin1 cat1) =
          kmpsCfg w stOut hin1 cat1 := by
        by_cases hne : cnt1 ≠ st.query.u
        · simp [CatalyticStepMachine.macroStep, kmpsStepMachine, kmpsStep, kmpsStepQuery, kmpsCfg,
            st19, stOut, st11, stA, hne, moveInputPos_stay, StepDir.toInt]
        · simp only [not_ne_iff] at hne
          simp [CatalyticStepMachine.macroStep, kmpsStepMachine, kmpsStep, kmpsStepQuery, kmpsCfg,
            st19, stOut, st11, stA, hne, hx1_eq, valOf, moveInputPos_stay, StepDir.toInt]
      refine ⟨in1, cat1Pos, st19.query, st19.tour, hin1, hcat1, ?_,
        by simpa only [hcat1_eq] using
            hr_to_19.trans (KMPSReaches.kmpsSingle hstep19 hB1 hcat1 hcat1),
        hB1.with_head_mode ((by decide : 27 ≤ 64).trans h64)⟩
      dsimp only [st19, st11, entry, ptmTreeMatrix, Matrix.of_apply]
      simp only [huLt, ↓reduceIte]
      rw [show rankVertex (ptmForest M eS w p.s p.c) σ st.query.u = none from hrv]

end Cslib.Complexity.CatalyticStep
