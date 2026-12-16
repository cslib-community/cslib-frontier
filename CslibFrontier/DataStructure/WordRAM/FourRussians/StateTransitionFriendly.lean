/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module

-- upstream: candidate

public import CslibFrontier.DataStructure.WordRAM.FourRussians.StateTransitionResizableRand
import CslibFrontier.Tactic.Fits

/-!
# Friendly Space / `L = w` Specializations (`StateTransitionFriendly`)

Specializes deterministic and randomized resizable Four-Russians elimination
(`CslibFrontier/DataStructure/WordRAM/FourRussians/StateTransitionResizable.lean` and
`CslibFrontier/DataStructure/WordRAM/FourRussians/StateTransitionResizableRand.lean`) to log-width
friendly regimes (`L ≤ logWidth Cw M`) and full-word (`L = w`) `FullWordFriendly` operations.

## Main results

* `elimFriendly_space_resizableStateTransition`,
  `elimFriendly_space_resizableStateTransition_reloc_zero`,
  `elimFriendly_space_resizableRandStateTransition`,
  `elimFriendly_space_resizableRandStateTransition_reloc_zero`:
  log-width friendly elimination for deterministic and randomized resizable implementations.
* `elimFriendly_fullWord_resizableStateTransition`,
  `elimFriendly_fullWord_resizableStateTransition_reloc_zero`,
  `elimFriendly_fullWord_resizableRandStateTransition`,
  `elimFriendly_fullWord_resizableRandStateTransition_reloc_zero`:
  full-word (`L = w`) friendly elimination for deterministic and randomized resizable
  implementations.

## Implementation notes

* `wrapRSubroutineFullWord`, `wrapRSubroutineFullWordReloc`,
  `wrapRSubroutineFullWord_initParams_ne_baseReg`, `exists_fw_ctx`, `fw_lift_par`,
  `fw_initPrefix_demonicExec`, and `space_logWidth_bounds` expose the shared full-word (`L = w`)
  wrapper and initialization-prefix plumbing for downstream resizable elimination modules.
-/

public section

namespace Cslib.DataStructure.WordRAM.FourRussians

open Cslib.WordRAM Cslib.WordRAM.FourRussians Cslib.WordRAM.Resizable
open Cslib.DataStructure Cslib.DataStructure.WordRAM
open scoped ENNReal

universe u v z

section Friendly

/-- Factor `bound_of_logWidth` for `(extra L, build L)` in the friendly `L ≤ logWidth Cw M`
specializations. -/
theorem space_logWidth_bounds {Cw C₀ : ℕ} {extra build : ℕ → ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hbd : ∀ L : ℕ, ((extra L : ℕ) : ℝ) ≤ (C₀ : ℝ) * (1 + 2 ^ (min δ 1 / (max Cw 1 : ℕ) * L)) ∧
      ((build L : ℕ) : ℝ) ≤ (C₀ : ℝ) * (1 + 2 ^ (min δ 1 / (max Cw 1 : ℕ) * L)))
    {L M : ℕ} (hL : L ≤ logWidth Cw M) :
    ((extra L : ℕ) : ℝ) ≤ ((3 * C₀ : ℕ) : ℝ) * (max M 1 : ℝ) ^ δ ∧
    ((build L : ℕ) : ℝ) ≤ ((3 * C₀ : ℕ) : ℝ) * (max M 1 : ℝ) ^ δ :=
  let ⟨hex, hbd'⟩ := hbd L
  ⟨bound_of_logWidth hδ hL hex, bound_of_logWidth hδ hL hbd'⟩

/-- Friendly log-width deterministic Resizable Four-Russians elimination (`Lc = 0`, `Lf = L`),
scoping `L ≤ logWidth Cw M` to the `(extra L, build L)` bounds (`0` outer `Fits` guard). -/
theorem elimFriendly_space_resizableStateTransition (F : MixedOpFamily) {r_ds k_init : ℕ}
    (P : Resizable.SubroutineCode (F.toBasis .standard none none) r_ds k_init)
    (Cw : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (rAux aMax wMin K C_bd K_init : ℕ) (tabW extra build : ℕ → ℕ)
      (P' : Resizable.SubroutineCode .standard (r_ds + rAux) (k_init + 3)),
      (∀ j, P'.initParams j ≠ P'.baseReg) ∧
      (∀ i, P'.initParams (Fin.castAdd 3 i) = Fin.castAdd rAux (P.initParams i)) ∧
      P'.input = Fin.addCases P.input (fun _ => false) ∧ (¬P.initCode.ReadsWidth →
      ¬P'.initCode.ReadsWidth) ∧ (¬P.code.ReadsWidth → ¬P'.code.ReadsWidth) ∧
      (∀ L, tabW L ≤ extra L) ∧ (∀ {L M : ℕ}, L ≤ logWidth Cw M → ((extra L : ℕ) : ℝ) ≤
        (C_bd : ℝ) * (max M 1 : ℝ) ^ δ ∧ ((build L : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ δ) ∧
      ∀ {D : StateTransitionSpec.{u, v, z}} {w base L : ℕ} {params : Fin k_init → ℕ} {s₀ : D.State}
        (C : Resizable.StateTransitionImpl (capRSubroutine 0 L P) D w (base + tabW L) params s₀),
        max (aMax * L) wMin ≤ w → ResizableDetInitAbove (base + tabW L) C →
        ResizableDetStepAbove (base + tabW L) C →
        ∃ C' : Resizable.StateTransitionImpl P' D w base (Fin.append params ![0, L, w]) s₀,
          (∀ s, C'.spaceBound s = C.spaceBound s + extra L) ∧
          (∀ s o, C'.peakSpaceBound s o = tabW L + C.peakSpaceBound s o) ∧
          (∀ s x, C'.rep s x → x.frontier ≤ base + tabW L + C.spaceBound s) ∧
          C'.initTime ≤ K * C.initTime + build L + K_init * extra L ∧
          C'.initPotential = K * C.initPotential ∧ (∀ s o, C'.charge s o = K * C.charge s o) ∧
          C'.argMatch = (fun o regs => C.argMatch o (regs ∘ Fin.castAdd rAux)) ∧
          C'.decode = (fun o regs => C.decode o (regs ∘ Fin.castAdd rAux)) ∧
          ∀ z, C'.potential z = K * C.potential (z.comap (Fin.castAdd rAux)) :=
  let ⟨rAux, aMax, _, wMin, K, C₀, K_init, tabW, extra, build, P', hpf, hpi, hpin, hnw1, hnw2,
    hbd, helim⟩ := elimMixed_resizableStateTransition F P
      (ε := min δ 1 / (max Cw 1 : ℕ)) (div_pos (lt_min hδ zero_lt_one) (by positivity))
  ⟨rAux, aMax, wMin, K, 3 * C₀, K_init, tabW 0, extra 0, build 0, P', hpf, hpi, hpin, hnw1, hnw2,
    fun L => (hbd 0 L).1, space_logWidth_bounds hδ fun L => by
      simpa only [Nat.mul_zero, pow_zero] using (hbd 0 L).2, helim⟩

/-- Zero-base relocated friendly log-width deterministic Resizable elimination (`0` caller
confinement, `0` outer `Fits` guard). -/
theorem elimFriendly_space_resizableStateTransition_reloc_zero (F : MixedOpFamily) {r_ds k_init : ℕ}
    (P : Resizable.SubroutineCode (F.toBasis .standard none none) r_ds k_init)
    (Cw : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (rAux aMax wMin K C_bd K_init : ℕ) (tabW extra build : ℕ → ℕ)
      (P' : Resizable.SubroutineCode .standard (r_ds + rAux) (k_init + 3)),
      (∀ j, P'.initParams j ≠ P'.baseReg) ∧
      (∀ i, P'.initParams (Fin.castAdd 3 i) = Fin.castAdd rAux (P.initParams i)) ∧
      P'.input = Fin.addCases P.input (fun _ => false) ∧
      (¬P.initCode.ReadsWidth → ¬P'.initCode.ReadsWidth) ∧
      (¬P.code.ReadsWidth → ¬P'.code.ReadsWidth) ∧ (∀ L, tabW L ≤ extra L) ∧
      (∀ {L M : ℕ}, L ≤ logWidth Cw M →
        ((extra L : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ δ ∧
        ((build L : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ δ) ∧
      ∀ {D : StateTransitionSpec.{u, v, z}} {w L : ℕ} {params : Fin k_init → ℕ}
        {s₀ : D.State} (C : Resizable.StateTransitionImpl (capRSubroutine 0 L P) D w 0
          params s₀), max (aMax * L) wMin ≤ w →
        ∃ C' : Resizable.StateTransitionImpl P' D w 0 (Fin.append params ![0, L, w]) s₀,
          (∀ s, C'.spaceBound s = C.spaceBound s + extra L) ∧
          (∀ s o, C'.peakSpaceBound s o = tabW L + C.peakSpaceBound s o) ∧
          (∀ s x, C'.rep s x → x.frontier ≤ tabW L + C.spaceBound s) ∧
          C'.initTime ≤ K * C.initTime + build L + K_init * extra L ∧
          C'.initPotential = K * C.initPotential ∧ (∀ s o, C'.charge s o = K * C.charge s o) ∧
          C'.argMatch = (fun o regs => C.argMatch o (regs ∘ Fin.castAdd rAux)) ∧
          C'.decode = (fun o regs => C.decode o (regs ∘ Fin.castAdd rAux)) ∧
          ∀ z, C'.potential z = K * C.potential
            ⟨z.regs ∘ Fin.castAdd rAux, fun a => z.mem (a + tabW L), z.frontier - tabW L⟩ :=
  let ⟨rAux, aMax, _, wMin, K, C₀, K_init, tabW, extra, build, P', hpf, hpi, hpin, hnw1, hnw2,
    hbd, helim⟩ := elimMixed_resizableStateTransition_reloc_zero F P
      (ε := min δ 1 / (max Cw 1 : ℕ)) (div_pos (lt_min hδ zero_lt_one) (by positivity))
  ⟨rAux, aMax, wMin, K, 3 * C₀, K_init, tabW 0, extra 0, build 0, P', hpf, hpi, hpin, hnw1, hnw2,
    fun L => (hbd 0 L).1, space_logWidth_bounds hδ fun L => by
      simpa only [Nat.mul_zero, pow_zero] using (hbd 0 L).2, helim⟩

/-- Friendly log-width randomized Resizable Four-Russians elimination (`Lc = 0`, `Lf = L`),
scoping `L ≤ logWidth Cw M` to the `(extra L, build L)` bounds (`0` outer `Fits` guard). -/
theorem elimFriendly_space_resizableRandStateTransition (F : MixedOpFamily) {r_ds k_init : ℕ}
    (P : Resizable.SubroutineCode (F.toBasis .standard none none) r_ds k_init) (Cw : ℕ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (rAux aMax wMin K C_bd K_init : ℕ) (tabW extra build : ℕ → ℕ)
      (P' : Resizable.SubroutineCode .standard (r_ds + rAux) (k_init + 3)),
      (∀ j, P'.initParams j ≠ P'.baseReg) ∧
      (∀ i, P'.initParams (Fin.castAdd 3 i) = Fin.castAdd rAux (P.initParams i)) ∧
      P'.input = Fin.addCases P.input (fun _ => false) ∧
      (¬P.initCode.ReadsWidth → ¬P'.initCode.ReadsWidth) ∧
      (¬P.code.ReadsWidth → ¬P'.code.ReadsWidth) ∧ (∀ L, tabW L ≤ extra L) ∧
      (∀ {L M : ℕ}, L ≤ logWidth Cw M →
        ((extra L : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ δ ∧
        ((build L : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ δ) ∧
      ∀ {D : StateTransitionSpec.{u, v, z}} {w base L : ℕ} {params : Fin k_init → ℕ}
        {s₀ : D.State} (C : Resizable.Randomized.StateTransitionImpl (capRSubroutine 0 L P) D w
          (base + tabW L) params s₀), max (aMax * L) wMin ≤ w →
        ResizableRandInitAbove (base + tabW L) C → ResizableRandStepAbove (base + tabW L) C →
        ∃ C' : Resizable.Randomized.StateTransitionImpl P' D w base
            (Fin.append params ![0, L, w]) s₀,
          C'.Seed = C.Seed ∧ HEq C'.seedLaw C.seedLaw ∧ C'.seedSlack = C.seedSlack ∧
          C'.singleState = C.singleState ∧ (∀ s, C'.spaceBound s = C.spaceBound s + extra L) ∧
          (∀ s o, C'.peakSpaceBound s o = tabW L + C.peakSpaceBound s o) ∧
          (∀ θ s x, C'.rep θ s x → x.frontier ≤ base + tabW L + C.spaceBound s) ∧
          C'.initTime ≤ (K : ℝ≥0∞) * C.initTime + build L + K_init * extra L ∧
          C'.initPotential = K * C.initPotential ∧ (∀ s o, C'.charge s o = K * C.charge s o) ∧
          C'.argMatch = (fun o regs => C.argMatch o (regs ∘ Fin.castAdd rAux)) ∧
          C'.decode = (fun o regs => C.decode o (regs ∘ Fin.castAdd rAux)) ∧
          HEq C'.potential (fun θ (z : RData (r_ds + rAux)) =>
            K * C.potential θ (z.comap (Fin.castAdd rAux))) :=
  let ⟨rAux, aMax, _, wMin, K, C₀, K_init, tabW, extra, build, P', hpf, hpi, hpin, hnw1, hnw2,
    hbd, helim⟩ := elimMixed_resizableRandStateTransition F P
      (ε := min δ 1 / (max Cw 1 : ℕ)) (div_pos (lt_min hδ zero_lt_one) (by positivity))
  ⟨rAux, aMax, wMin, K, 3 * C₀, K_init, tabW 0, extra 0, build 0, P', hpf, hpi, hpin, hnw1, hnw2,
    fun L => (hbd 0 L).1, space_logWidth_bounds hδ fun L => by
      simpa only [Nat.mul_zero, pow_zero] using (hbd 0 L).2, helim⟩

/-- Zero-base relocated friendly log-width randomized Resizable elimination (`0` caller
confinement, `0` outer `Fits` guard). -/
theorem elimFriendly_space_resizableRandStateTransition_reloc_zero (F : MixedOpFamily)
    {r_ds k_init : ℕ} (P : Resizable.SubroutineCode (F.toBasis .standard none none) r_ds k_init)
    (Cw : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (rAux aMax wMin K C_bd K_init : ℕ) (tabW extra build : ℕ → ℕ)
      (P' : Resizable.SubroutineCode .standard (r_ds + rAux) (k_init + 3)),
      (∀ j, P'.initParams j ≠ P'.baseReg) ∧
      (∀ i, P'.initParams (Fin.castAdd 3 i) = Fin.castAdd rAux (P.initParams i)) ∧
      P'.input = Fin.addCases P.input (fun _ => false) ∧
      (¬P.initCode.ReadsWidth → ¬P'.initCode.ReadsWidth) ∧
      (¬P.code.ReadsWidth → ¬P'.code.ReadsWidth) ∧ (∀ L, tabW L ≤ extra L) ∧
      (∀ {L M : ℕ}, L ≤ logWidth Cw M →
        ((extra L : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ δ ∧
        ((build L : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ δ) ∧
      ∀ {D : StateTransitionSpec.{u, v, z}} {w L : ℕ} {params : Fin k_init → ℕ}
        {s₀ : D.State} (C : Resizable.Randomized.StateTransitionImpl (capRSubroutine 0 L P) D w
          0 params s₀), max (aMax * L) wMin ≤ w →
        ∃ C' : Resizable.Randomized.StateTransitionImpl P' D w 0
            (Fin.append params ![0, L, w]) s₀,
          C'.Seed = C.Seed ∧ HEq C'.seedLaw C.seedLaw ∧ C'.seedSlack = C.seedSlack ∧
          C'.singleState = C.singleState ∧ (∀ s, C'.spaceBound s = C.spaceBound s + extra L) ∧
          (∀ s o, C'.peakSpaceBound s o = tabW L + C.peakSpaceBound s o) ∧
          (∀ θ s x, C'.rep θ s x → x.frontier ≤ tabW L + C.spaceBound s) ∧
          C'.initTime ≤ (K : ℝ≥0∞) * C.initTime + build L + K_init * extra L ∧
          C'.initPotential = K * C.initPotential ∧ (∀ s o, C'.charge s o = K * C.charge s o) ∧
          C'.argMatch = (fun o regs => C.argMatch o (regs ∘ Fin.castAdd rAux)) ∧
          C'.decode = (fun o regs => C.decode o (regs ∘ Fin.castAdd rAux)) ∧
          HEq C'.potential (fun θ (z : RData (r_ds + rAux)) =>
            K * C.potential θ ⟨z.regs ∘ Fin.castAdd rAux, fun a => z.mem (a + tabW L),
              z.frontier - tabW L⟩) :=
  let ⟨rAux, aMax, _, wMin, K, C₀, K_init, tabW, extra, build, P', hpf, hpi, hpin, hnw1, hnw2,
    hbd, helim⟩ := elimMixed_resizableRandStateTransition_reloc_zero F P
      (ε := min δ 1 / (max Cw 1 : ℕ)) (div_pos (lt_min hδ zero_lt_one) (by positivity))
  ⟨rAux, aMax, wMin, K, 3 * C₀, K_init, tabW 0, extra 0, build 0, P', hpf, hpi, hpin, hnw1, hnw2,
    fun L => (hbd 0 L).1, space_logWidth_bounds hδ fun L => by
      simpa only [Nat.mul_zero, pow_zero] using (hbd 0 L).2, helim⟩

/-- Full-word (`Lc = 0`, `Lf = w`) wrapped unshifted `SubroutineCode` prepending
`initFullWordParamsCode` and `wrapRInitPrefixBody`. -/
@[expose] def wrapRSubroutineFullWord {F : MixedOpFamily} {qTab nScr r_ds k_init : ℕ}
    (B : BankSpec qTab) (mScr : ℕ) (hmB : B.buildScr ≤ mScr) (hmS : nScr ≤ mScr)
    (emitOp : ∀ {r' : ℕ}, (Fin (4 * qTab + 1) → Fin r') → Fin (F.qCompat + F.qFriendly) →
      Fin r' → Fin r' → Fin r' → (Fin nScr → Fin r') → Code .standard r')
    (P : Resizable.SubroutineCode (F.toBasis .standard none none) r_ds k_init) :
    Resizable.SubroutineCode .standard (r_ds + subAuxCount qTab mScr) k_init where
  baseReg := subBaseReg r_ds qTab mScr
  initParams := ⟨fun j => Fin.castAdd _ (P.initParams j), fun _ _ h =>
    P.initParams.injective (Fin.ext (by
      simpa only [Fin.val_castAdd] using congrArg (Fin.val (n := r_ds + subAuxCount qTab mScr)) h))⟩
  input := Fin.addCases P.input (fun _ => false)
  input_baseReg_false := by
    rw [show subBaseReg r_ds qTab mScr = Fin.natAdd r_ds ⟨2, by
      dsimp only [subAuxCount]
      omega⟩ from Fin.ext rfl, Fin.addCases_right]
  initCode := .seq (.seq (RCode.ofCode (initFullWordParamsCode r_ds qTab mScr))
      (wrapRInitPrefixBody r_ds B mScr hmB))
    (compileMixedRCode hmS emitOp P.initCode)
  code := compileMixedRCode hmS emitOp P.code

/-- Zero-base relocated full-word (`Lc = 0`, `Lf = w`) wrapped `SubroutineCode` lowering mixed
operations via `compileMixedRCodeReloc`. -/
@[expose] def wrapRSubroutineFullWordReloc {F : MixedOpFamily} {qTab nScr r_ds k_init : ℕ}
    (B : BankSpec qTab) (mScr : ℕ) (hmB : B.buildScr ≤ mScr) (hm1 : 1 ≤ mScr)
    (hmS : nScr ≤ mScr)
    (emitOp : ∀ {r' : ℕ}, (Fin (4 * qTab + 1) → Fin r') → Fin (F.qCompat + F.qFriendly) →
      Fin r' → Fin r' → Fin r' → (Fin nScr → Fin r') → Code .standard r')
    (P : Resizable.SubroutineCode (F.toBasis .standard none none) r_ds k_init) :
    Resizable.SubroutineCode .standard (r_ds + subAuxCount qTab mScr) k_init :=
  { wrapRSubroutineFullWord B mScr hmB hmS emitOp P with
    initCode := .seq (.seq (RCode.ofCode (initFullWordParamsCode r_ds qTab mScr))
        (wrapRInitPrefixBody r_ds B mScr hmB))
      (compileMixedRCodeReloc hmS hm1 emitOp P.initCode)
    code := compileMixedRCodeReloc hmS hm1 emitOp P.code }

/-- Full-word wrapped initialization parameter registers are disjoint from `baseReg`. -/
theorem wrapRSubroutineFullWord_initParams_ne_baseReg {F : MixedOpFamily}
    {qTab nScr r_ds k_init : ℕ} (B : BankSpec qTab) (mScr : ℕ) (hmB : B.buildScr ≤ mScr)
    (hmS : nScr ≤ mScr) (emitOp : ∀ {r' : ℕ}, (Fin (4 * qTab + 1) → Fin r') →
      Fin (F.qCompat + F.qFriendly) → Fin r' → Fin r' → Fin r' → (Fin nScr → Fin r') →
      Code .standard r') (P : Resizable.SubroutineCode (F.toBasis .standard none none) r_ds
      k_init) (j : Fin k_init) :
    (wrapRSubroutineFullWord B mScr hmB hmS emitOp P).initParams j ≠
      (wrapRSubroutineFullWord B mScr hmB hmS emitOp P).baseReg :=
  Fin.ne_of_val_ne (by
    dsimp only [wrapRSubroutineFullWord, subBaseReg]
    change (Fin.castAdd (subAuxCount qTab mScr) (P.initParams j)).val ≠ _
    rw [Fin.val_castAdd]
    omega)

/-- Full-word (`L = w`) lowering witness and `logWidth` overhead bounds from `FullWordFriendly`. -/
theorem exists_fw_ctx (F : MixedOpFamily)
    (hfull : ∀ j, FullWordFriendly (F.friendly j)) (Cw : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (qTab nScr K₀ w₀ : ℕ) (L : MixedSubLower F qTab nScr K₀ 1 w₀)
      (mScr C_bd wMin : ℕ) (_ : L.B.buildScr ≤ mScr) (_ : 1 ≤ mScr) (_ : nScr ≤ mScr),
      (∀ w, L.B.tableWords 0 w ≤ max 1 (L.B.extraWords 0 w)) ∧
      (∀ {w M : ℕ}, w ≤ logWidth Cw M →
        ((max 1 (L.B.extraWords 0 w) : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ δ ∧
        ((L.B.buildTime 0 w + bankSpanTime qTab + mScr + 19 : ℕ) : ℝ) ≤
          (C_bd : ℝ) * (max M 1 : ℝ) ^ δ) ∧
      ∀ {w : ℕ}, max (1 * w) wMin ≤ w →
        max (1 * w) w₀ ≤ w ∧ L.B.w₀ ≤ w ∧ ∀ t, (L.B.prog t).length ≤ 2 ^ w := by
  obtain ⟨qTab, nScr, K₀, w₀, L, mScr, C_bd, wMin, hmB, hm1, hmS, hc1, htab, hbd, hpar⟩ :=
    exists_fw_lower F hfull Cw hδ 19
  refine ⟨qTab, nScr, K₀, w₀, L, mScr, C_bd, wMin, hmB, hm1, hmS,
    fun w => (htab w).trans (le_max_right 1 _), fun {w M} hw_log => ⟨?_, (hbd hw_log).2⟩,
    fun hwm => ?_⟩
  · rw [Nat.cast_max, Nat.cast_one]
    exact max_le (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hc1)
      (Real.one_le_rpow (le_max_right _ _) hδ.le)) (hbd hw_log).1
  · obtain ⟨hw0, hw0B, hprog⟩ := hpar ((le_max_right _ _).trans hwm)
    exact ⟨max_le ((le_max_left _ _).trans hwm) hw0, hw0B, hprog⟩

/-- Augment `exists_fw_ctx`'s word-width consequences with `Fits w w`. -/
theorem fw_lift_par {F : MixedOpFamily} {qTab nScr K₀ w₀ wMin w : ℕ}
    {L : MixedSubLower F qTab nScr K₀ 1 w₀}
    (hpar : max (1 * w) wMin ≤ w →
      max (1 * w) w₀ ≤ w ∧ L.B.w₀ ≤ w ∧ ∀ t, (L.B.prog t).length ≤ 2 ^ w) :
    max (1 * w) wMin ≤ w →
      max (1 * w) w₀ ≤ w ∧ L.B.w₀ ≤ w ∧ (∀ t, (L.B.prog t).length ≤ 2 ^ w) ∧ Fits w w :=
  fun h => ⟨(hpar h).1, (hpar h).2.1, (hpar h).2.2, Nat.lt_two_pow_self⟩

/-- Execute the full-word parameter setup (`initFullWordParamsCode`) followed by
`wrapRInitPrefixBody`, establishing table representation and auxiliary registers. -/
theorem fw_initPrefix_demonicExec {F : MixedOpFamily} {qTab nScr K₀ w₀ r_ds mScr wMin
    w base L_peak : ℕ} (L : MixedSubLower F qTab nScr K₀ 1 w₀) (hmB : L.B.buildScr ≤ mScr)
    (hpar : max (1 * w) wMin ≤ w →
      max (1 * w) w₀ ≤ w ∧ L.B.w₀ ≤ w ∧ ∀ t, (L.B.prog t).length ≤ 2 ^ w)
    (haw' : max (1 * w) wMin ≤ w) {x₀ : RData (r_ds + subAuxCount qTab mScr)}
    (hL_pk : base + max 1 (L.B.extraWords 0 w) ≤ L_peak)
    (hfit_ex1 : Fits w (base + max 1 (L.B.extraWords 0 w))) (hx₀ : x₀.Bounded w)
    (hFr : x₀.frontier = base) :
    max (1 * w) w₀ ≤ w ∧ (L.B.bank base w 0 w).Ok w ∧ Fits w w ∧
      Fits w (base + L.B.tableWords 0 w) ∧
      ∃ x_mid, RDemonicExec (B := .standard) w L_peak
          (.seq (RCode.ofCode (initFullWordParamsCode r_ds qTab mScr))
            (wrapRInitPrefixBody r_ds L.B mScr hmB)) x₀
          (L.B.buildTime 0 w + bankSpanTime qTab + mScr + 19 + 9 * max 1 (L.B.extraWords 0 w))
          (· = x_mid) ∧
        x_mid.Bounded w ∧ x_mid.frontier = base + L.B.tableWords 0 w ∧
        (L.B.bank base w 0 w).Rep x_mid.mem ∧ (∀ a < base, x_mid.mem a = x₀.mem a) ∧
        (∀ j, x_mid.regs (Fin.natAdd r_ds j) =
          subAuxRegs L.B mScr base (L.B.tableWords 0 w) w 0 w j) ∧
        ∀ i : Fin r_ds,
          x_mid.regs (Fin.castAdd (subAuxCount qTab mScr) i) =
            x₀.regs (Fin.castAdd (subAuxCount qTab mScr) i) := by
  obtain ⟨haw, hw0, hprog⟩ := hpar haw'
  obtain ⟨_, hok, hflf, hfsp⟩ := mixed_resiz_bank_ok L (fw_lift_par hpar) haw' hfit_ex1
  obtain ⟨y, hy, hm, hlc, hlf, hw, hp⟩ := initFullWordParamsCode_execWithin
    (r_ds := r_ds) (qTab := qTab) (mScr := mScr) (w := w) x₀.toData
  let x0 : RData (r_ds + subAuxCount qTab mScr) := ⟨y.regs, y.mem, x₀.frontier⟩
  have hx0_bd : x0.Bounded w := ⟨⟨(hy.bounded hx₀.1).1, fun a => by
      change Fits w (y.mem a)
      rw [hm]
      exact hx₀.mem_fits a⟩,
    hx₀.frontier_fits, fun _ ha => by
      change y.mem _ = 0
      rw [hm]
      exact hx₀.zero_above ha⟩
  have h0i (i : Fin r_ds) : x0.regs (Fin.castAdd _ i) = x₀.regs (Fin.castAdd _ i) :=
    hp _
      (Fin.ne_of_val_ne (by
        simp only [subLcReg, Fin.val_castAdd]
        omega))
      (Fin.ne_of_val_ne (by
        simp only [subLfReg, Fin.val_castAdd]
        omega))
      (Fin.ne_of_val_ne (by
        simp only [subWReg, Fin.val_castAdd]
        omega))
  obtain ⟨x_mid, e_pref, hxm_bd, hxm_fr, hxm_rep, hxm_mem, hxm_aux, hxm_left⟩ :=
    wrapRInitPrefixBody_demonicExec L.B hmB hw0 hprog hL_pk hfit_ex1 hx0_bd hFr hlc hlf hw
  have e0 : RDemonicExec (B := .standard) w L_peak
      (RCode.ofCode (initFullWordParamsCode r_ds qTab mScr)) x₀ 3 (· = x0) :=
    RDemonicExec.of_execBounded (by omega) (Nat.zero_le _)
      (ExecBounded.of_execWithin_regOnly ⟨trivial, trivial, trivial⟩ hy)
  refine ⟨haw, hok, hflf, hfsp, x_mid, (e0.seq fun _ h => h ▸ e_pref).mono (by
      have := le_max_right 1 (L.B.extraWords 0 w)
      omega) fun _ h => h, hxm_bd, hxm_fr, hxm_rep,
    fun a ha => (hxm_mem a ha).trans (congrFun hm a), hxm_aux,
    fun i => (hxm_left i).trans (h0i i)⟩

private theorem fw_unshiftedDet_init_exec {F : MixedOpFamily} {qTab nScr K₀ w₀ r_ds k_init : ℕ}
    (L : MixedSubLower F qTab nScr K₀ 1 w₀) (mScr : ℕ) (hmB : L.B.buildScr ≤ mScr)
    (hmS : nScr ≤ mScr) {P : Resizable.SubroutineCode (F.toBasis .standard none none) r_ds k_init}
    {D : StateTransitionSpec.{u, v, z}} {wMin w base : ℕ} {params : Fin k_init → ℕ}
    {s₀ : D.State} (C : Resizable.StateTransitionImpl (capRSubroutine 0 w P) D w
      (base + L.B.tableWords 0 w) params s₀)
    (hpar : max (1 * w) wMin ≤ w →
      max (1 * w) w₀ ≤ w ∧ L.B.w₀ ≤ w ∧ ∀ t, (L.B.prog t).length ≤ 2 ^ w)
    (haw' : max (1 * w) wMin ≤ w) (hinit : ResizableDetInitAbove (base + L.B.tableWords 0 w) C)
    {x₀ : RData (r_ds + subAuxCount qTab mScr)} (hx₀ : x₀.Bounded w) (hfr₀ : x₀.frontier = base)
    (hpar₀ : ∀ j, x₀.regs ((wrapRSubroutineFullWord L.B mScr hmB hmS L.emitOp P).initParams j) =
      params j)
    (hfit₀ : Fits w (base + (C.spaceBound s₀ + max 1 (L.B.extraWords 0 w)))) :
    let tabW := L.B.tableWords 0 w
    let extra := max 1 (L.B.extraWords 0 w)
    let K := max 1 (K₀ + nScr)
    ∃ y, RDemonicExec w (base + (C.spaceBound s₀ + extra))
        (wrapRSubroutineFullWord L.B mScr hmB hmS L.emitOp P).initCode x₀
        (K * C.initTime + (L.B.buildTime 0 w + bankSpanTime qTab + mScr + 19) + 9 * extra)
        (· = y) ∧
      (y.Bounded w ∧ base + tabW ≤ y.frontier ∧ (L.B.bank base w 0 w).Rep y.mem ∧
        (∀ j, y.regs (Fin.natAdd r_ds j) = subAuxRegs L.B mScr base tabW w 0 w j) ∧
        C.rep s₀ (y.comap (Fin.castAdd (subAuxCount qTab mScr)))) ∧
      K * C.potential (y.comap (Fin.castAdd (subAuxCount qTab mScr))) ≤ K * C.initPotential ∧
      ∀ addr < base, y.mem addr = x₀.mem addr := by
  let extra := max 1 (L.B.extraWords 0 w)
  let K := max 1 (K₀ + nScr)
  let aux := subAuxRegs L.B mScr base (L.B.tableWords 0 w) w 0 w
  have htab : L.B.tableWords 0 w ≤ extra := (Nat.le_add_right _ _).trans (le_max_right 1 _)
  obtain ⟨haw, hok, hflf, hfsp, x_mid, e_pref, hxm_bd, hxm_fr, hxm_rep, hxm_mem, hxm_aux,
    hxm_left⟩ := fw_initPrefix_demonicExec L hmB hpar haw' (L_peak := base +
      (C.spaceBound s₀ + extra)) (by omega) (by fits) hx₀ hfr₀
  obtain ⟨y, ey, hy_rep, hy_pot⟩ := hinit (hxm_bd.comap _) hxm_fr
    (fun j => (hxm_left (P.initParams j)).trans (hpar₀ j)) (by fits)
  have ey' := compileMixedRCode_demonicExecAbove (x := x_mid.comap (Fin.castAdd _)) L hmS
    haw hok (fits_zero w) hflf hfsp hxm_rep (hxm_bd.comap _)
    (by simpa only [capRSubroutine, add_assoc] using ey)
  have ey_mid : RDemonicExec w (base + (C.spaceBound s₀ + extra))
      (compileMixedRCode hmS L.emitOp P.initCode) x_mid (K * C.initTime)
      (· = embedRData aux y) := by
    rw [embedRData_eq_of aux hxm_aux]
    exact (ey'.mono le_rfl fun _ ⟨_, hu1, hu2, _⟩ => hu1.trans (congrArg _ hu2)).mono_peak
      (by simpa only [add_assoc] using (by omega :
        base + L.B.tableWords 0 w + C.spaceBound s₀ ≤ base + (C.spaceBound s₀ + extra)))
  obtain ⟨_, ⟨_, _, hy1_eq, hrz, _⟩, _⟩ := ey'.exists_post_frontier_le
  exact ⟨embedRData aux y, (e_pref.seq_eq ey_mid).mono (by
      dsimp only [K, extra]
      omega) fun _ h => h,
    unshifted_rep_of_embed hok (fits_zero w) hflf hfsp (C.bounded hy_rep) (C.frontier_le hy_rep).1
      (hy1_eq ▸ hrz) hy_rep,
    by simpa only [comap_embedRData] using Nat.mul_le_mul_left K hy_pot,
    fun a ha => (rdemonicExecAbove_mem_agree ey a (by omega)).trans (hxm_mem a ha)⟩

private theorem fw_relocZeroDet_init_exec {F : MixedOpFamily} {qTab nScr K₀ w₀ r_ds k_init : ℕ}
    (L : MixedSubLower F qTab nScr K₀ 1 w₀) (mScr : ℕ) (hmB : L.B.buildScr ≤ mScr)
    (hm1 : 1 ≤ mScr) (hmS : nScr ≤ mScr)
    {P : Resizable.SubroutineCode (F.toBasis .standard none none) r_ds k_init}
    {D : StateTransitionSpec.{u, v, z}} {wMin w : ℕ} {params : Fin k_init → ℕ} {s₀ : D.State}
    (C : Resizable.StateTransitionImpl (capRSubroutine 0 w P) D w 0 params s₀)
    (hpar : max (1 * w) wMin ≤ w →
      max (1 * w) w₀ ≤ w ∧ L.B.w₀ ≤ w ∧ ∀ t, (L.B.prog t).length ≤ 2 ^ w)
    (haw' : max (1 * w) wMin ≤ w) {x₀ : RData (r_ds + subAuxCount qTab mScr)}
    (hx₀ : x₀.Bounded w) (hfr₀ : x₀.frontier = 0)
    (hpar₀ : ∀ j, x₀.regs ((wrapRSubroutineFullWordReloc L.B mScr hmB hm1 hmS
      L.emitOp P).initParams j) = params j)
    (hfit₀ : Fits w (0 + (C.spaceBound s₀ + max 1 (L.B.extraWords 0 w)))) :
    let tabW := L.B.tableWords 0 w
    let extra := max 1 (L.B.extraWords 0 w)
    let K := max 3 (K₀ + nScr)
    ∃ y, RDemonicExec w (0 + (C.spaceBound s₀ + extra))
        (wrapRSubroutineFullWordReloc L.B mScr hmB hm1 hmS L.emitOp P).initCode x₀
        (K * C.initTime + (L.B.buildTime 0 w + bankSpanTime qTab + mScr + 19) + 9 * extra)
        (· = y) ∧
      (y.Bounded w ∧ 0 + tabW ≤ y.frontier ∧ (L.B.bank 0 w 0 w).Rep y.mem ∧
        (∀ j, y.regs (Fin.natAdd r_ds j) = subAuxRegs L.B mScr 0 tabW w 0 w j) ∧
        C.rep s₀ (unrelocRData r_ds tabW y)) ∧
      K * C.potential (unrelocRData r_ds tabW y) ≤ K * C.initPotential ∧
      ∀ addr < 0, y.mem addr = x₀.mem addr := by
  let extra := max 1 (L.B.extraWords 0 w)
  let tabW := L.B.tableWords 0 w
  let K := max 3 (K₀ + nScr)
  have htab : tabW ≤ extra := (Nat.le_add_right _ _).trans (le_max_right 1 _)
  obtain ⟨haw, hok, hflf, _, x_mid, e_pref, hxm_bd, hxm_fr, hxm_rep, _, hxm_aux, hxm_left⟩ :=
    fw_initPrefix_demonicExec L hmB hpar haw' (base := 0) (L_peak := 0 + (C.spaceBound s₀ + extra))
      (by omega) (by fits) hx₀ hfr₀
  obtain ⟨y, ey, hy_rep, hy_pot, _⟩ := C.init_exec (unrelocRData_bounded hxm_bd)
    (Nat.sub_eq_zero_of_le (by omega : x_mid.frontier ≤ tabW))
    (fun j => (hxm_left (P.initParams j)).trans (hpar₀ j)) (by fits)
  have htb : ∀ a < tabW, Fits w (x_mid.mem a) := fun a _ => hxm_bd.mem_fits a
  have hfit_pk : Fits w (C.spaceBound s₀ + tabW) := by fits
  have ey' := compileMixedRCodeReloc_demonicExec (L_peak := C.spaceBound s₀) L hmS hm1 haw
    hok (fits_zero w) hflf hxm_rep htb le_rfl hfit_pk (unrelocRData_bounded hxm_bd)
    (by simpa only [capRSubroutine, zero_add] using ey)
  have ey_mid : RDemonicExec w (0 + (C.spaceBound s₀ + extra))
      (compileMixedRCodeReloc hmS hm1 L.emitOp P.initCode) x_mid (K * C.initTime)
      (· = relocEmbRMixed L.B r_ds mScr tabW w 0 w x_mid.mem y) := by
    have h0 := (ey'.mono le_rfl fun _ ⟨_, hu1, hu2, _⟩ => hu1.trans (congrArg _ hu2)).mono_peak
      (by omega : C.spaceBound s₀ + tabW ≤ 0 + (C.spaceBound s₀ + extra))
    rwa [relocEmbRMixed_unreloc L.B (by omega : tabW ≤ x_mid.frontier) hxm_aux] at h0
  exact ⟨relocEmbRMixed L.B r_ds mScr tabW w 0 w x_mid.mem y,
    (e_pref.seq_eq ey_mid).mono (by
      dsimp only [K, extra]
      omega) fun _ h => h,
    reloc_rep_of_emb (mScr := mScr) (bd := C.spaceBound s₀) hok (fits_zero w) hflf hxm_rep htb
      (C.bounded hy_rep) (And.left (And.right (C.frontier_le hy_rep))) hfit_pk hy_rep,
    by simpa only [tabW, unrelocRData_relocEmbRMixed] using Nat.mul_le_mul_left K hy_pot,
    fun _ hlt => absurd hlt (Nat.not_lt_zero _)⟩

private theorem fw_unshiftedRand_init_exec {F : MixedOpFamily} {qTab nScr K₀ w₀ r_ds k_init : ℕ}
    (L : MixedSubLower F qTab nScr K₀ 1 w₀) (mScr : ℕ) (hmB : L.B.buildScr ≤ mScr)
    (hmS : nScr ≤ mScr) {P : Resizable.SubroutineCode (F.toBasis .standard none none) r_ds k_init}
    {D : StateTransitionSpec.{u, v, z}} {wMin w base : ℕ} {params : Fin k_init → ℕ}
    {s₀ : D.State} (C : Resizable.Randomized.StateTransitionImpl (capRSubroutine 0 w P) D w
      (base + L.B.tableWords 0 w) params s₀)
    (hpar : max (1 * w) wMin ≤ w →
      max (1 * w) w₀ ≤ w ∧ L.B.w₀ ≤ w ∧ ∀ t, (L.B.prog t).length ≤ 2 ^ w)
    (haw' : max (1 * w) wMin ≤ w) (hinit : ResizableRandInitAbove (base + L.B.tableWords 0 w) C)
    {x₀ : RData (r_ds + subAuxCount qTab mScr)} (hx₀ : x₀.Bounded w) (hfr₀ : x₀.frontier = base)
    (hpar₀ : ∀ j, x₀.regs ((wrapRSubroutineFullWord L.B mScr hmB hmS L.emitOp P).initParams j) =
      params j)
    (hfit₀ : Fits w (base + (C.spaceBound s₀ + max 1 (L.B.extraWords 0 w)))) :
    let aux := subAuxRegs L.B mScr base (L.B.tableWords 0 w) w 0 w
    let K := max 1 (K₀ + nScr)
    let extra := max 1 (L.B.extraWords 0 w)
    ∃ ν₀ : PMF (C.Seed × RData (r_ds + subAuxCount qTab mScr)),
      ExecRCodeDist w (wrapRSubroutineFullWord L.B mScr hmB hmS L.emitOp P).initCode x₀
        (ν₀.map Prod.snd) ((K : ℝ≥0∞) * C.initTime + (L.B.buildTime 0 w + bankSpanTime qTab +
          mScr + 19) + 9 * extra) (base + (C.spaceBound s₀ + extra)) ∧
      (∀ θ, (ν₀.map Prod.fst) θ ≤ C.seedSlack * C.seedLaw s₀ θ) ∧
      ∀ p ∈ ν₀.support, (p.2.Bounded w ∧ base + L.B.tableWords 0 w ≤ p.2.frontier ∧
        (L.B.bank base w 0 w).Rep p.2.mem ∧ (∀ j, p.2.regs (Fin.natAdd r_ds j) = aux j) ∧
        C.rep p.1 s₀ (p.2.comap (Fin.castAdd (subAuxCount qTab mScr)))) ∧
        K * C.potential p.1 (p.2.comap (Fin.castAdd (subAuxCount qTab mScr))) ≤
          K * C.initPotential ∧ ∀ addr < base, p.2.mem addr = x₀.mem addr := by
  intro aux K extra
  have htab : L.B.tableWords 0 w ≤ extra := (Nat.le_add_right _ _).trans (le_max_right 1 _)
  obtain ⟨haw, hok, hflf, hfsp, x_mid, e_pref, hxm_bd, hxm_fr, hxm_rep, hxm_mem, hxm_aux,
    hxm_left⟩ := fw_initPrefix_demonicExec L hmB hpar haw'
      (L_peak := base + (C.spaceBound s₀ + extra)) (by omega) (by fits) hx₀ hfr₀
  obtain ⟨ν₀, hdist, hseed, hp₀⟩ := hinit (hxm_bd.comap _) hxm_fr
    (fun j => (hxm_left (P.initParams j)).trans (hpar₀ j)) (by fits)
  obtain ⟨hc_dist, hsupp⟩ := compileMixedRCode_execRCodeDistAbove
    (x := x_mid.comap (Fin.castAdd _)) L hmS haw hok (fits_zero w) hflf hfsp hxm_rep
    (hxm_bd.comap _) (by simpa only [capRSubroutine, add_assoc] using hdist)
  have hc_mid : ExecRCodeDist w (compileMixedRCode hmS L.emitOp P.initCode) x_mid
      (PMF.map (embedRData aux) (PMF.map Prod.snd ν₀)) (↑K * C.initTime)
      (base + (C.spaceBound s₀ + extra)) := by
    rw [embedRData_eq_of aux hxm_aux]
    exact hc_dist.mono_peak (by simpa only [add_assoc] using (by omega :
      base + L.B.tableWords 0 w + C.spaceBound s₀ ≤ base + (C.spaceBound s₀ + extra)))
  refine ⟨ν₀.map (Prod.map id (embedRData aux)),
      (((ExecRCodeDist.of_demonicExec e_pref).mono_peak le_rfl).seq_pure hc_mid).congr_dist
      (by simp only [PMF.map_comp, Function.comp_def, Prod.map_snd]) (le_of_eq (by
        rw [add_comm]
        simp only [K, extra, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_assoc])),
    by simpa only [PMF.map_comp, Function.comp_def, Prod.map_fst, id_eq] using hseed, fun p hm =>
      let ⟨q, hqm, hq_eq⟩ := (PMF.mem_support_map_iff _ _ _).mp hm
      let ⟨hq_rep, hq_pot⟩ := hp₀ q hqm
      let hq_inv := hsupp q.2 ((PMF.mem_support_map_iff _ _ _).mpr ⟨q, hqm, rfl⟩)
      hq_eq ▸ ⟨unshifted_rep_of_embed hok (fits_zero w) hflf hfsp hq_inv.2
          (C.frontier_le hq_rep).1 hq_inv.1 hq_rep,
        by simpa only [comap_embedRData, Prod.map_fst, Prod.map_snd, id_eq] using
          Nat.mul_le_mul_left K hq_pot,
        fun a ha => (hdist.mem_agree q.2 ((PMF.mem_support_map_iff _ _ _).mpr ⟨q, hqm, rfl⟩) a
          (by omega)).trans (hxm_mem a ha)⟩⟩

private theorem fw_relocZeroRand_init_exec {F : MixedOpFamily} {qTab nScr K₀ w₀ r_ds k_init : ℕ}
    (L : MixedSubLower F qTab nScr K₀ 1 w₀) (mScr : ℕ) (hmB : L.B.buildScr ≤ mScr)
    (hm1 : 1 ≤ mScr) (hmS : nScr ≤ mScr) {P : Resizable.SubroutineCode (F.toBasis .standard
      none none) r_ds k_init} {D : StateTransitionSpec.{u, v, z}} {wMin w : ℕ}
    {params : Fin k_init → ℕ} {s₀ : D.State} (C : Resizable.Randomized.StateTransitionImpl
      (capRSubroutine 0 w P) D w 0 params s₀)
    (hpar : max (1 * w) wMin ≤ w →
      max (1 * w) w₀ ≤ w ∧ L.B.w₀ ≤ w ∧ ∀ t, (L.B.prog t).length ≤ 2 ^ w)
    (haw' : max (1 * w) wMin ≤ w) {x₀ : RData (r_ds + subAuxCount qTab mScr)}
    (hx₀ : x₀.Bounded w) (hfr₀ : x₀.frontier = 0)
    (hpar₀ : ∀ j, x₀.regs ((wrapRSubroutineFullWordReloc L.B mScr hmB hm1 hmS
      L.emitOp P).initParams j) = params j)
    (hfit₀ : Fits w (0 + (C.spaceBound s₀ + max 1 (L.B.extraWords 0 w)))) :
    let extra := max 1 (L.B.extraWords 0 w)
    let K := max 3 (K₀ + nScr)
    ∃ ν₀ : PMF (C.Seed × RData (r_ds + subAuxCount qTab mScr)),
      ExecRCodeDist w (wrapRSubroutineFullWordReloc L.B mScr hmB hm1 hmS L.emitOp P).initCode x₀
        (ν₀.map Prod.snd) ((K : ℝ≥0∞) * C.initTime + (L.B.buildTime 0 w + bankSpanTime qTab +
          mScr + 19) + 9 * extra) (0 + (C.spaceBound s₀ + extra)) ∧
      (∀ θ, (ν₀.map Prod.fst) θ ≤ C.seedSlack * C.seedLaw s₀ θ) ∧
      ∀ p ∈ ν₀.support, (p.2.Bounded w ∧ 0 + L.B.tableWords 0 w ≤ p.2.frontier ∧
        (L.B.bank 0 w 0 w).Rep p.2.mem ∧ (∀ j, p.2.regs (Fin.natAdd r_ds j) =
          subAuxRegs L.B mScr 0 (L.B.tableWords 0 w) w 0 w j) ∧
        C.rep p.1 s₀ (unrelocRData r_ds (L.B.tableWords 0 w) p.2)) ∧
        K * C.potential p.1 (unrelocRData r_ds (L.B.tableWords 0 w) p.2) ≤ K * C.initPotential ∧
        ∀ addr < 0, p.2.mem addr = x₀.mem addr := by
  intro extra K
  let tabW := L.B.tableWords 0 w
  have htab : tabW ≤ extra := (Nat.le_add_right _ _).trans (le_max_right 1 _)
  obtain ⟨haw, hok, hflf, _, x_mid, e_pref, hxm_bd, _, hxm_rep, _, hxm_aux, hxm_left⟩ :=
    fw_initPrefix_demonicExec L hmB hpar haw' (base := 0) (L_peak := 0 + (C.spaceBound s₀ + extra))
      (by omega) (by fits) hx₀ hfr₀
  obtain ⟨ν₀, hdist, hseed, hp₀⟩ := C.init_exec (unrelocRData_bounded hxm_bd)
    (Nat.sub_eq_zero_of_le (by omega : x_mid.frontier ≤ tabW))
    (fun j => (hxm_left (P.initParams j)).trans (hpar₀ j)) (by fits)
  obtain ⟨hc_dist, _⟩ := compileMixedRCodeReloc_execRCodeDist (L_peak := C.spaceBound s₀)
    L hmS hm1 haw hok (fits_zero w) hflf hxm_rep (fun a _ => hxm_bd.mem_fits a) le_rfl (by fits)
    (unrelocRData_bounded hxm_bd) (by simpa only [capRSubroutine, zero_add] using hdist)
  have hc_mid : ExecRCodeDist w (compileMixedRCodeReloc hmS hm1 L.emitOp P.initCode) x_mid
      (PMF.map (relocEmbRMixed L.B r_ds mScr tabW w 0 w x_mid.mem) (PMF.map Prod.snd ν₀))
      (↑K * C.initTime) (0 + (C.spaceBound s₀ + extra)) := by
    have h0 := hc_dist.mono_peak (by omega : C.spaceBound s₀ + tabW ≤ 0 + (C.spaceBound s₀ + extra))
    rwa [relocEmbRMixed_unreloc L.B (by omega : tabW ≤ x_mid.frontier) hxm_aux] at h0
  refine ⟨ν₀.map (Prod.map id (relocEmbRMixed L.B r_ds mScr tabW w 0 w x_mid.mem)),
    (((ExecRCodeDist.of_demonicExec e_pref).mono_peak le_rfl).seq_pure hc_mid).congr_dist
      (by simp only [PMF.map_comp, Function.comp_def, Prod.map_snd]) (le_of_eq (by
        rw [add_comm]
        simp only [K, extra, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_assoc])),
    by simpa only [PMF.map_comp, Function.comp_def, Prod.map_fst, id_eq] using hseed, fun p hm =>
      let ⟨q, hqm, hq_eq⟩ := (PMF.mem_support_map_iff _ _ _).mp hm
      let ⟨hq_rep, hq_pot, _⟩ := hp₀ q hqm
      hq_eq ▸ ⟨reloc_rep_of_emb (mScr := mScr) (bd := C.spaceBound s₀) hok (fits_zero w) hflf
          hxm_rep (fun a _ => hxm_bd.mem_fits a) (C.bounded hq_rep) (C.frontier_le hq_rep).2.1
          (by fits) hq_rep,
        by simpa only [Prod.map_fst, Prod.map_snd, id_eq, tabW, unrelocRData_relocEmbRMixed] using
          Nat.mul_le_mul_left K hq_pot, fun _ hlt => absurd hlt (Nat.not_lt_zero _)⟩⟩

/-- Full-word `L = w` deterministic Resizable Four-Russians elimination under `FullWordFriendly`,
preserving unchanged initialization parameters `params : Fin k_init → ℕ` (`¬P.code.ReadsWidth →
¬P'.code.ReadsWidth`). Scopes `w ≤ logWidth Cw M` to the `(extra w, build w)` bounds. -/
theorem elimFriendly_fullWord_resizableStateTransition (F : MixedOpFamily)
    (hfull : ∀ j, FullWordFriendly (F.friendly j)) {r_ds k_init : ℕ}
    (P : Resizable.SubroutineCode (F.toBasis .standard none none) r_ds k_init) (Cw : ℕ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (rAux wMin K C_bd K_init : ℕ) (tabW extra build : ℕ → ℕ)
      (P' : Resizable.SubroutineCode .standard (r_ds + rAux) k_init),
      (∀ j, P'.initParams j ≠ P'.baseReg) ∧
      (∀ i, P'.initParams i = Fin.castAdd rAux (P.initParams i)) ∧
      P'.input = Fin.addCases P.input (fun _ => false) ∧
      (¬P.code.ReadsWidth → ¬P'.code.ReadsWidth) ∧ (∀ w, tabW w ≤ extra w) ∧
      (∀ {w M : ℕ}, w ≤ logWidth Cw M →
        ((extra w : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ δ ∧
        ((build w : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ δ) ∧
      ∀ {D : StateTransitionSpec.{u, v, z}} {w base : ℕ} {params : Fin k_init → ℕ}
        {s₀ : D.State} (C : Resizable.StateTransitionImpl (capRSubroutine 0 w P) D w
          (base + tabW w) params s₀), wMin ≤ w →
        ResizableDetInitAbove (base + tabW w) C → ResizableDetStepAbove (base + tabW w) C →
        ∃ C' : Resizable.StateTransitionImpl P' D w base params s₀,
          (∀ s, C'.spaceBound s = C.spaceBound s + extra w) ∧
          (∀ s o, C'.peakSpaceBound s o = tabW w + C.peakSpaceBound s o) ∧
          (∀ s x, C'.rep s x → x.frontier ≤ base + tabW w + C.spaceBound s) ∧
          C'.initTime ≤ K * C.initTime + build w + K_init * extra w ∧
          C'.initPotential = K * C.initPotential ∧ (∀ s o, C'.charge s o = K * C.charge s o) ∧
          C'.argMatch = (fun o regs => C.argMatch o (regs ∘ Fin.castAdd rAux)) ∧
          C'.decode = (fun o regs => C.decode o (regs ∘ Fin.castAdd rAux)) ∧
          ∀ z, C'.potential z = K * C.potential (z.comap (Fin.castAdd rAux)) := by
  obtain ⟨qTab, nScr, K₀, w₀, L, mScr, C_bd, wMin, hmB, _, hmS, htab, hbd_log, hpar⟩ :=
    exists_fw_ctx F hfull Cw hδ
  let P' := wrapRSubroutineFullWord L.B mScr hmB hmS L.emitOp P
  refine ⟨subAuxCount qTab mScr, wMin, max 1 (K₀ + nScr), C_bd, 9, L.B.tableWords 0,
    fun w => max 1 (L.B.extraWords 0 w),
    fun w => L.B.buildTime 0 w + bankSpanTime qTab + mScr + 19, P',
    wrapRSubroutineFullWord_initParams_ne_baseReg L.B mScr hmB hmS L.emitOp P,
    fun _ => rfl, rfl, fun h => compileMixedRCode_not_readsWidth hmS L.hnw h, htab, hbd_log,
    fun {D w base params s₀} C hwm hinit hstep => ?_⟩
  let extra := max 1 (L.B.extraWords 0 w)
  let K := max 1 (K₀ + nScr)
  have haw' : max (1 * w) wMin ≤ w := max_le (Nat.one_mul w).le hwm
  refine ⟨liftedDetImpl (base' := base) (K := K) (initTime' := K * C.initTime +
      (L.B.buildTime 0 w + bankSpanTime qTab + mScr + 19) + 9 * extra)
      L.B P P' rfl rfl C.spaceBound C.peakSpaceBound C.initPotential C.charge C.rep
      C.potential C.encode C.argMatch C.decode (RData.comap (Fin.castAdd _)) (htab w)
      (fun h => by simpa only [RData.comap_frontier] using And.left (And.right (C.frontier_le h)))
      (fun hr hf hm hb hc => C.rep_supported hr hf (fun a _ ha2 => hm a (by omega) ha2)
        (hb.comap _) hc)
      (fun hr hf hm hc => C.potential_supported hr hf (fun a _ ha2 => hm a (by omega) ha2) hc)
      C.arguments_fit C.encode_matches (fun _ => rfl)
      (fw_unshiftedDet_init_exec L mScr hmB hmS C hpar haw' hinit)
      (unshiftedDet_step_exec L mScr hmS rfl C (fw_lift_par hpar) haw' hstep),
    fun _ => rfl, fun _ _ => rfl, fun _ _ h => by
      obtain ⟨_, _, _, _, hrep, _⟩ := h
      simpa only [RData.comap_frontier] using And.left (And.right (C.frontier_le hrep)),
    le_rfl, rfl, fun _ _ => rfl, rfl, rfl, fun _ => rfl⟩

/-- Zero-base relocated full-word `L = w` deterministic Resizable Four-Russians elimination (`0`
caller confinement, unchanged `params : Fin k_init → ℕ`). -/
theorem elimFriendly_fullWord_resizableStateTransition_reloc_zero (F : MixedOpFamily)
    (hfull : ∀ j, FullWordFriendly (F.friendly j)) {r_ds k_init : ℕ}
    (P : Resizable.SubroutineCode (F.toBasis .standard none none) r_ds k_init) (Cw : ℕ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (rAux wMin K C_bd K_init : ℕ) (tabW extra build : ℕ → ℕ)
      (P' : Resizable.SubroutineCode .standard (r_ds + rAux) k_init),
      (∀ j, P'.initParams j ≠ P'.baseReg) ∧
      (∀ i, P'.initParams i = Fin.castAdd rAux (P.initParams i)) ∧
      P'.input = Fin.addCases P.input (fun _ => false) ∧
      (¬P.code.ReadsWidth → ¬P'.code.ReadsWidth) ∧ (∀ w, tabW w ≤ extra w) ∧
      (∀ {w M : ℕ}, w ≤ logWidth Cw M →
        ((extra w : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ δ ∧
        ((build w : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ δ) ∧
      ∀ {D : StateTransitionSpec.{u, v, z}} {w : ℕ} {params : Fin k_init → ℕ}
        {s₀ : D.State} (C : Resizable.StateTransitionImpl (capRSubroutine 0 w P) D w 0
          params s₀), wMin ≤ w →
        ∃ C' : Resizable.StateTransitionImpl P' D w 0 params s₀,
          (∀ s, C'.spaceBound s = C.spaceBound s + extra w) ∧
          (∀ s o, C'.peakSpaceBound s o = tabW w + C.peakSpaceBound s o) ∧
          (∀ s x, C'.rep s x → x.frontier ≤ tabW w + C.spaceBound s) ∧
          C'.initTime ≤ K * C.initTime + build w + K_init * extra w ∧
          C'.initPotential = K * C.initPotential ∧ (∀ s o, C'.charge s o = K * C.charge s o) ∧
          C'.argMatch = (fun o regs => C.argMatch o (regs ∘ Fin.castAdd rAux)) ∧
          C'.decode = (fun o regs => C.decode o (regs ∘ Fin.castAdd rAux)) ∧
          ∀ z, C'.potential z = K * C.potential
            ⟨z.regs ∘ Fin.castAdd rAux, fun a => z.mem (a + tabW w), z.frontier - tabW w⟩ := by
  obtain ⟨qTab, nScr, K₀, w₀, L, mScr, C_bd, wMin, hmB, hm1, hmS, htab, hbd_log, hpar⟩ :=
    exists_fw_ctx F hfull Cw hδ
  let P' := wrapRSubroutineFullWordReloc L.B mScr hmB hm1 hmS L.emitOp P
  refine ⟨subAuxCount qTab mScr, wMin, max 3 (K₀ + nScr), C_bd, 9, L.B.tableWords 0,
    fun w => max 1 (L.B.extraWords 0 w),
    fun w => L.B.buildTime 0 w + bankSpanTime qTab + mScr + 19, P',
    wrapRSubroutineFullWord_initParams_ne_baseReg L.B mScr hmB hmS L.emitOp P,
    fun _ => rfl, rfl, fun h => compileMixedRCodeReloc_not_readsWidth hmS hm1 L.hnw h, htab,
    hbd_log, fun {D w params s₀} C hwm => ?_⟩
  let extra := max 1 (L.B.extraWords 0 w)
  let tabW := L.B.tableWords 0 w
  let K := max 3 (K₀ + nScr)
  have hfr_le {s : D.State} {x : RData (r_ds + subAuxCount qTab mScr)}
      (h : C.rep s (unrelocRData r_ds tabW x)) : x.frontier ≤ tabW + C.spaceBound s :=
    Nat.sub_le_iff_le_add'.mp (by simpa only [unrelocRData, zero_add] using (C.frontier_le h).2.1)
  refine ⟨liftedDetImpl (base' := 0) (K := K) (initTime' := K * C.initTime + (L.B.buildTime 0 w +
      bankSpanTime qTab + mScr + 19) + 9 * extra) L.B P P' rfl rfl C.spaceBound C.peakSpaceBound
      C.initPotential C.charge C.rep C.potential C.encode C.argMatch C.decode (unrelocRData r_ds
      tabW) (htab w) (fun h => by simpa only [zero_add] using hfr_le h)
      (fun hr hf hm hb hc => C.rep_supported hr (congrArg (· - tabW) hf) (unreloc_mem_agree hm)
        (unrelocRData_bounded hb) hc) (fun hr hf hm hc => C.potential_supported hr (congrArg
        (· - tabW) hf) (unreloc_mem_agree hm) hc) C.arguments_fit C.encode_matches (fun _ => rfl)
      (fw_relocZeroDet_init_exec L mScr hmB hm1 hmS C hpar (max_le (Nat.one_mul w).le hwm))
      (relocZeroDet_step_exec L mScr hm1 hmS rfl C (fw_lift_par hpar)
        (max_le (Nat.one_mul w).le hwm)),
    fun _ => rfl, fun _ _ => rfl, fun _ _ h => by
      obtain ⟨_, _, _, _, hrep, _⟩ := h
      exact hfr_le hrep,
    le_rfl, rfl, fun _ _ => rfl, rfl, rfl, fun _ => rfl⟩

/-- Full-word `L = w` randomized Resizable Four-Russians elimination under `FullWordFriendly`,
preserving `Seed`, `seedLaw`, `seedSlack`, `singleState`, and unchanged `params`. -/
theorem elimFriendly_fullWord_resizableRandStateTransition (F : MixedOpFamily)
    (hfull : ∀ j, FullWordFriendly (F.friendly j)) {r_ds k_init : ℕ}
    (P : Resizable.SubroutineCode (F.toBasis .standard none none) r_ds k_init) (Cw : ℕ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (rAux wMin K C_bd K_init : ℕ) (tabW extra build : ℕ → ℕ)
      (P' : Resizable.SubroutineCode .standard (r_ds + rAux) k_init),
      (∀ j, P'.initParams j ≠ P'.baseReg) ∧
      (∀ i, P'.initParams i = Fin.castAdd rAux (P.initParams i)) ∧
      P'.input = Fin.addCases P.input (fun _ => false) ∧
      (¬P.code.ReadsWidth → ¬P'.code.ReadsWidth) ∧ (∀ w, tabW w ≤ extra w) ∧
      (∀ {w M : ℕ}, w ≤ logWidth Cw M →
        ((extra w : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ δ ∧
        ((build w : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ δ) ∧
      ∀ {D : StateTransitionSpec.{u, v, z}} {w base : ℕ} {params : Fin k_init → ℕ}
        {s₀ : D.State} (C : Resizable.Randomized.StateTransitionImpl (capRSubroutine 0 w P) D w
          (base + tabW w) params s₀), wMin ≤ w → ResizableRandInitAbove (base + tabW w) C →
        ResizableRandStepAbove (base + tabW w) C →
        ∃ C' : Resizable.Randomized.StateTransitionImpl P' D w base params s₀,
          C'.Seed = C.Seed ∧ HEq C'.seedLaw C.seedLaw ∧ C'.seedSlack = C.seedSlack ∧
          C'.singleState = C.singleState ∧ (∀ s, C'.spaceBound s = C.spaceBound s + extra w) ∧
          (∀ s o, C'.peakSpaceBound s o = tabW w + C.peakSpaceBound s o) ∧
          (∀ θ s x, C'.rep θ s x → x.frontier ≤ base + tabW w + C.spaceBound s) ∧
          C'.initTime ≤ (K : ℝ≥0∞) * C.initTime + build w + K_init * extra w ∧
          C'.initPotential = K * C.initPotential ∧ (∀ s o, C'.charge s o = K * C.charge s o) ∧
          C'.argMatch = (fun o regs => C.argMatch o (regs ∘ Fin.castAdd rAux)) ∧
          C'.decode = (fun o regs => C.decode o (regs ∘ Fin.castAdd rAux)) ∧
          HEq C'.potential (fun θ (z : RData (r_ds + rAux)) =>
            K * C.potential θ (z.comap (Fin.castAdd rAux))) := by
  obtain ⟨qTab, nScr, K₀, w₀, L, mScr, C_bd, wMin, hmB, _, hmS, htab, hbd_log, hpar⟩ :=
    exists_fw_ctx F hfull Cw hδ
  let P' := wrapRSubroutineFullWord L.B mScr hmB hmS L.emitOp P
  refine ⟨subAuxCount qTab mScr, wMin, max 1 (K₀ + nScr), C_bd, 9, L.B.tableWords 0,
    fun w => max 1 (L.B.extraWords 0 w), fun w => L.B.buildTime 0 w + bankSpanTime qTab + mScr + 19,
    P', wrapRSubroutineFullWord_initParams_ne_baseReg L.B mScr hmB hmS L.emitOp P,
    fun _ => rfl, rfl, fun h => compileMixedRCode_not_readsWidth hmS L.hnw h, htab, hbd_log,
    fun {D w base params s₀} C hwm hinit hstep => ?_⟩
  let aux := subAuxRegs L.B mScr base (L.B.tableWords 0 w) w 0 w
  let K := max 1 (K₀ + nScr)
  let extra := max 1 (L.B.extraWords 0 w)
  have haw' : max (1 * w) wMin ≤ w := max_le (Nat.one_mul w).le hwm
  refine ⟨liftedRandImpl (base' := base) (K := K) (initTime' := (K : ℝ≥0∞) * C.initTime +
      (L.B.buildTime 0 w + bankSpanTime qTab + mScr + 19) + 9 * extra) L.B P P' rfl rfl C.Seed
      C.seedLaw C.seedSlack C.seedSlack_ne_top C.singleState C.spaceBound C.peakSpaceBound
      C.initPotential C.charge C.rep C.potential C.encode C.argMatch C.decode (RData.comap
      (Fin.castAdd _)) (fun _ => embedRData aux) (fun _ d => comap_embedRData aux d) (fun o _ d =>
      congrArg (C.decode o) (funext fun i => Fin.append_left _ _ i)) (htab w) (fun h => by
        simpa only [RData.comap_frontier] using (C.frontier_le h).2.1) (fun hr hf hm hb hc =>
        C.rep_supported hr hf (fun a _ ha2 => hm a (by omega) ha2) (hb.comap _) hc)
      (fun hr hf hm hc => C.potential_supported hr hf (fun a _ ha2 => hm a (by omega) ha2) hc)
      C.arguments_fit C.encode_matches (fun _ => rfl) (fun h => by simpa only [add_assoc] using h)
      (fw_unshiftedRand_init_exec L mScr hmB hmS C hpar haw' hinit) (unshiftedRand_step_exec L mScr
        hmS rfl C (fw_lift_par hpar) haw' hstep), rfl, HEq.rfl, rfl, rfl, fun _ => rfl,
    fun _ _ => rfl, fun _ _ _ h => by
      obtain ⟨_, _, _, _, hrep, _⟩ := h
      simpa only [RData.comap_frontier] using (C.frontier_le hrep).2.1,
    le_of_eq (by simp only [liftedRandImpl, Nat.cast_add, Nat.cast_ofNat, K, extra]), rfl,
    fun _ _ => rfl, rfl, rfl, HEq.rfl⟩

/-- Zero-base relocated full-word `L = w` randomized Resizable Four-Russians elimination (`0`
caller confinement, unchanged `params : Fin k_init → ℕ`). -/
theorem elimFriendly_fullWord_resizableRandStateTransition_reloc_zero (F : MixedOpFamily)
    (hfull : ∀ j, FullWordFriendly (F.friendly j)) {r_ds k_init : ℕ}
    (P : Resizable.SubroutineCode (F.toBasis .standard none none) r_ds k_init) (Cw : ℕ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (rAux wMin K C_bd K_init : ℕ) (tabW extra build : ℕ → ℕ) (P' : Resizable.SubroutineCode
      .standard (r_ds + rAux) k_init), (∀ j, P'.initParams j ≠ P'.baseReg) ∧
      (∀ i, P'.initParams i = Fin.castAdd rAux (P.initParams i)) ∧
      P'.input = Fin.addCases P.input (fun _ => false) ∧ (¬P.code.ReadsWidth → ¬P'.code.ReadsWidth)
      ∧ (∀ w, tabW w ≤ extra w) ∧ (∀ {w M : ℕ}, w ≤ logWidth Cw M → ((extra w : ℕ) : ℝ) ≤
        (C_bd : ℝ) * (max M 1 : ℝ) ^ δ ∧ ((build w : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ δ) ∧
      ∀ {D : StateTransitionSpec.{u, v, z}} {w : ℕ} {params : Fin k_init → ℕ} {s₀ : D.State}
        (C : Resizable.Randomized.StateTransitionImpl (capRSubroutine 0 w P) D w 0 params s₀),
        wMin ≤ w → ∃ C' : Resizable.Randomized.StateTransitionImpl P' D w 0 params s₀,
          C'.Seed = C.Seed ∧ HEq C'.seedLaw C.seedLaw ∧ C'.seedSlack = C.seedSlack ∧
          C'.singleState = C.singleState ∧ (∀ s, C'.spaceBound s = C.spaceBound s + extra w) ∧
          (∀ s o, C'.peakSpaceBound s o = tabW w + C.peakSpaceBound s o) ∧
          (∀ θ s x, C'.rep θ s x → x.frontier ≤ tabW w + C.spaceBound s) ∧
          C'.initTime ≤ (K : ℝ≥0∞) * C.initTime + build w + K_init * extra w ∧
          C'.initPotential = K * C.initPotential ∧ (∀ s o, C'.charge s o = K * C.charge s o) ∧
          C'.argMatch = (fun o regs => C.argMatch o (regs ∘ Fin.castAdd rAux)) ∧
          C'.decode = (fun o regs => C.decode o (regs ∘ Fin.castAdd rAux)) ∧ HEq C'.potential
            (fun θ (z : RData (r_ds + rAux)) => K * C.potential θ ⟨z.regs ∘ Fin.castAdd rAux,
              fun a => z.mem (a + tabW w), z.frontier - tabW w⟩) := by
  obtain ⟨qTab, nScr, K₀, w₀, L, mScr, C_bd, wMin, hmB, hm1, hmS, htab, hbd_log, hpar⟩ :=
    exists_fw_ctx F hfull Cw hδ
  let P' := wrapRSubroutineFullWordReloc L.B mScr hmB hm1 hmS L.emitOp P
  refine ⟨subAuxCount qTab mScr, wMin, max 3 (K₀ + nScr), C_bd, 9, L.B.tableWords 0, fun w =>
      max 1 (L.B.extraWords 0 w), fun w => L.B.buildTime 0 w + bankSpanTime qTab + mScr + 19, P',
    wrapRSubroutineFullWord_initParams_ne_baseReg L.B mScr hmB hmS L.emitOp P, fun _ => rfl, rfl,
    fun h => compileMixedRCodeReloc_not_readsWidth hmS hm1 L.hnw h, htab, hbd_log,
    fun {D w params s₀} C hwm => ?_⟩
  let tabW := L.B.tableWords 0 w
  let K := max 3 (K₀ + nScr)
  let extra := max 1 (L.B.extraWords 0 w)
  have hfr_le {θ : C.Seed} {s : D.State} {x : RData (r_ds + subAuxCount qTab mScr)}
      (h : C.rep θ s (unrelocRData r_ds tabW x)) : x.frontier ≤ tabW + C.spaceBound s :=
    Nat.sub_le_iff_le_add'.mp (by simpa only [unrelocRData, zero_add] using (C.frontier_le h).2.1)
  refine ⟨liftedRandImpl (base' := 0) (K := K) (initTime' := (K : ℝ≥0∞) * C.initTime +
      (L.B.buildTime 0 w + bankSpanTime qTab + mScr + 19) + 9 * extra) L.B P P' rfl rfl C.Seed
      C.seedLaw C.seedSlack C.seedSlack_ne_top C.singleState C.spaceBound C.peakSpaceBound
      C.initPotential C.charge C.rep C.potential C.encode C.argMatch C.decode (unrelocRData r_ds
      tabW) (fun x₀ => relocEmbRMixed L.B r_ds mScr tabW w 0 w x₀.mem) (fun x₀ d =>
      unrelocRData_relocEmbRMixed L.B x₀.mem d) (fun o _ d => congrArg (C.decode o) (funext fun i =>
      Fin.append_left _ _ i)) (htab w) (fun h => by simpa only [zero_add] using hfr_le h)
      (fun hr hf hm hb hc => C.rep_supported hr (congrArg (· - tabW) hf) (unreloc_mem_agree hm)
        (unrelocRData_bounded hb) hc) (fun hr hf hm hc => C.potential_supported hr
        (congrArg (· - tabW) hf) (unreloc_mem_agree hm) hc) C.arguments_fit C.encode_matches
      (fun _ => rfl) (fun _ => by fits)
      (fw_relocZeroRand_init_exec L mScr hmB hm1 hmS C hpar (max_le (Nat.one_mul w).le hwm))
      (relocZeroRand_step_exec L mScr hm1 hmS rfl C (fw_lift_par hpar)
        (max_le (Nat.one_mul w).le hwm)),
    rfl, HEq.rfl, rfl, rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ _ h => by
      obtain ⟨_, _, _, _, hrep, _⟩ := h
      exact hfr_le hrep,
    le_of_eq (by simp only [liftedRandImpl, Nat.cast_add, Nat.cast_ofNat, K, extra]), rfl,
    fun _ _ => rfl, rfl, rfl, HEq.rfl⟩

end Friendly

end Cslib.DataStructure.WordRAM.FourRussians
