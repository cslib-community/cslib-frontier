/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.AddressSpace.Rename
public import CslibFrontier.Computability.WordRAM.WordSize.BitStream
import CslibFrontier.Computability.WordRAM.AddressSpace.Resize
import CslibFrontier.Computability.WordRAM.WordSize.Compile.Limbs
import CslibFrontier.Tactic.Fits

/-!
# Shared scaffolding for address-space word-size simulations

Layout-independent packed-frontier fit bounds, resize-setup and size-bump micro-sequences, and
generic pre-clear / simulation postconditions shared by `WordSize.AddressSpace.Single` and
`WordSize.AddressSpace.Multi`.

## Main definitions

* `Cslib.WordRAM.WordSize.AddressSpace.setupResizeCode`, `bumpSizeCode`: register setup for the
  twelve-lane resize routines and `± 1` logical-frontier update.
* `Cslib.WordRAM.WordSize.AddressSpace.PreClearPost`, `SimPost`: generic per-atom and structured
  simulation postconditions parametric in the step relation and scratch-zero predicate.

## Main results

* `fits_packed_mono`, `fits_frontier_w₂`: packed frontier `Fits` monotonicity and target-width
  logical-frontier bound.
* `hpeak_left`, `grow_le_peak`, `pk_max_packed`: source peak propagation and packed-peak max law.
* `setupResizeCode_exec`, `bumpSizeCode_exec`, `extend_kept`: `CodeExecPeak` specs and kept-register
  framing.
* `withClear_exec`, `mk_preClear_same`, `sim_refl`, `sim_join`: generic clear-epilogue folding and
  sequential composition for `SimPost`.
-/

public section

namespace Cslib.WordRAM.WordSize.AddressSpace

open Cslib.WordRAM.AddressSpace

variable {ι : Type*} {σ : AddressSpaceSig ι}

/-- Monotonicity of `Fits w₂ (base + packedWords s w₁ w₂)` in the logical frontier `s`. -/
theorem fits_packed_mono {base s₁ s₂ w₁ w₂ : ℕ}
    (hf : Fits w₂ (base + packedWords s₂ w₁ w₂)) (hs : s₁ ≤ s₂) :
    Fits w₂ (base + packedWords s₁ w₁ w₂) := by
  have := packedWords_mono (w₁ := w₁) (w₂ := w₂) hs le_rfl
  fits

/-- A logical frontier `S` that fits in `w₁` bits and whose packed end fits in `w₂ > 0` bits also
fits in `w₂` bits. -/
theorem fits_frontier_w₂ {base S w₁ w₂ : ℕ} (hw₂ : 0 < w₂)
    (hfitEnd : Fits w₂ (base + packedWords S w₁ w₂)) (hfitS : Fits w₁ S) :
    Fits w₂ S := by
  by_cases hle : w₁ ≤ w₂
  · exact hfitS.mono hle
  · have := le_packedWords_of_le (S := S) hw₂ (show w₂ ≤ w₁ by omega)
    fits

/-- Left peak bound propagated backward through a sequential `CodeExecPeak` continuation. -/
theorem hpeak_left [DecidableEq ι] {B' : Basis} {r w T : ℕ} {S_peak : ι → ℕ}
    {c₂ : AddressSpace.Code σ B' r} {mid post : AddressSpace.Data ι r → (ι → ℕ) → Prop}
    (h₂ : ∀ y pk₁, mid y pk₁ →
      CodeExecPeak w c₂ y (fun z pk₂ => post z (fun p => max (pk₁ p) (pk₂ p))) T)
    (hpeak : ∀ y pk, post y pk → y.Bounded w → ∀ p, pk p ≤ S_peak p) :
    ∀ y pk₁, mid y pk₁ → y.Bounded w → ∀ p, pk₁ p ≤ S_peak p := by
  intro y pk₁ hy hby p
  obtain ⟨z, pk₂, hpz, hbz⟩ := ((h₂ y pk₁ hy).post_bounded hby).exists_post
  exact (Nat.le_max_left _ _).trans (hpeak z _ hpz hbz p)

/-- Extract `frontier + 1 ≤ S_peak t` from a `CodeExecPeak.grow` premise and global peak bound by
instantiating the demonic word at `0`. -/
theorem grow_le_peak [DecidableEq ι] {r w₁ : ℕ} {S_peak : ι → ℕ} {dst : Fin r} {t : ι}
    {x : AddressSpace.Data ι r} {post : AddressSpace.Data ι r → (ι → ℕ) → Prop}
    (hxb : x.Bounded w₁) (hfitS : Fits w₁ ((x.addressSpaces t).frontier + 1))
    (hp : ∀ v t', (x.addressSpaces t).push? v = some t' →
      let y := (x.setAddressSpace t t').set dst (x.addressSpaces t).frontier
      post y (fun i => (y.addressSpaces i).frontier))
    (hpeak : ∀ y pk, post y pk → y.Bounded w₁ → ∀ p, pk p ≤ S_peak p) :
    (x.addressSpaces t).frontier + 1 ≤ S_peak t := by
  have hpush0 : (x.addressSpaces t).push? 0 = some _ :=
    AddressSpace.push?_eq_some.mpr ⟨fits_zero _, rfl⟩
  simpa [AddressSpace.Data.set, AddressSpace.Data.setAddressSpace] using
    hpeak _ _ (hp 0 _ hpush0)
      ((hxb.setAddressSpace ((hxb.2 t).push? hpush0)).set (by fits)) t

/-- `baseOf p + packedWords · w₁ w₂` commutes with pointwise `max` of peaks. -/
theorem pk_max_packed {w₁ w₂ : ℕ} {baseOf pk₁ pk₂ pk₁' pk₂' : ι → ℕ}
    (h₁ : ∀ p, pk₁' p = baseOf p + packedWords (pk₁ p) w₁ w₂)
    (h₂ : ∀ p, pk₂' p = baseOf p + packedWords (pk₂ p) w₁ w₂) (p : ι) :
    max (pk₁' p) (pk₂' p) = baseOf p + packedWords (max (pk₁ p) (pk₂ p)) w₁ w₂ := by
  rw [h₁ p, h₂ p]
  exact (Monotone.map_max (f := fun s => baseOf p + packedWords s w₁ w₂)
    (fun _ _ hs => Nat.add_le_add_left (packedWords_mono hs le_rfl) _)).symm

/-- A register satisfying `K` differs from one violating `K`. -/
theorem ne_of_kept {R : ℕ} {K : Fin R → Prop} {a b : Fin R} (ha : K a) (hb : ¬K b) : a ≠ b :=
  fun h => hb (h ▸ ha)

/-- Populate resize lanes `0`, `9`, `10` with `base`, `widthReg`, and `szReg` (`3` steps). -/
def setupResizeCode {R : ℕ} (rmap : Fin 12 → Fin R) (widthReg szReg : Fin R)
    (base : ℕ) : AddressSpace.Code σ .exact R :=
  .seq (.op (.const (rmap 0) base)) <|
  .seq (.op (.copy (rmap 9) widthReg)) <|
  .op (.copy (rmap 10) szReg)

/-- `setupResizeCode` executes in `3` steps, framing all `K`-kept registers and address spaces. -/
theorem setupResizeCode_exec [DecidableEq ι] {w R base w₁ sf : ℕ} {K : Fin R → Prop}
    {rmap : Fin 12 → Fin R} {widthReg szReg : Fin R} {x : AddressSpace.Data ι R}
    (hri : Function.Injective rmap) (hrm : ∀ m, ¬K (rmap m))
    (hwk : K widthReg) (hsk : K szReg) (hx : x.Bounded w)
    (hfitB : Fits w base) (hweq : x.regs widthReg = w₁) (hseq : x.regs szReg = sf) :
    ∃ u : AddressSpace.Data ι R,
      CodeExecPeak (σ := σ) w (setupResizeCode rmap widthReg szReg base) x
        (fun z pk => z = u ∧ ∀ p, pk p = (x.addressSpaces p).frontier) 3 ∧
      u.Bounded w ∧ u.addressSpaces = x.addressSpaces ∧
      (∀ j, K j → u.regs j = x.regs j) ∧
      u.regs (rmap 0) = base ∧ u.regs (rmap 9) = w₁ ∧ u.regs (rmap 10) = sf := by
  have hr1 : (x.set (rmap 0) base).regs widthReg = w₁ := by
    simp [AddressSpace.Data.set, ne_of_kept hwk (hrm 0), hweq]
  have hr2 : ((x.set (rmap 0) base).set (rmap 9) w₁).regs szReg = sf := by
    simp [AddressSpace.Data.set, ne_of_kept hsk (hrm 9), ne_of_kept hsk (hrm 0), hseq]
  have hc1 : CodeExecPeak (σ := σ) (B := .exact) w (.op (.copy (rmap 9) widthReg))
      (x.set (rmap 0) base) (fun z pk => z = (x.set (rmap 0) base).set (rmap 9) w₁ ∧
        ∀ p, pk p = (x.addressSpaces p).frontier) 1 :=
    hr1 ▸ CodeExecPeak.copy
  have hc2 : CodeExecPeak (σ := σ) (B := .exact) w (.op (.copy (rmap 10) szReg))
      ((x.set (rmap 0) base).set (rmap 9) w₁)
      (fun z pk => z = ((x.set (rmap 0) base).set (rmap 9) w₁).set (rmap 10) sf ∧
        ∀ p, pk p = (x.addressSpaces p).frontier) 1 :=
    hr2 ▸ CodeExecPeak.copy
  refine ⟨((x.set (rmap 0) base).set (rmap 9) w₁).set (rmap 10) sf,
    CodeExecPeak.seq_eq_same (CodeExecPeak.const hfitB) (fun _ => le_rfl)
      (CodeExecPeak.seq_eq_same hc1 (fun _ => le_rfl) hc2),
    ((hx.set hfitB).set (hweq ▸ hx.1 widthReg)).set (hseq ▸ hx.1 szReg), rfl,
    fun j hj => by
      simp [AddressSpace.Data.set, ne_of_kept hj (hrm 10), ne_of_kept hj (hrm 9),
        ne_of_kept hj (hrm 0)],
    by simp [AddressSpace.Data.set, hri.ne (show (0 : Fin 12) ≠ 10 by decide),
      hri.ne (show (0 : Fin 12) ≠ 9 by decide)],
    by simp [AddressSpace.Data.set, hri.ne (show (9 : Fin 12) ≠ 10 by decide)],
    Function.update_self _ _ _⟩

/-- Load `1` into scratch `oneReg` and apply exact `op` to bump `szReg` by `1` (`2` steps). -/
def bumpSizeCode {R : ℕ} (op : BinOp) (szReg oneReg : Fin R) :
    AddressSpace.Code σ .exact R :=
  .seq (.op (.const oneReg 1)) (.op (.exactBin op szReg szReg oneReg))

/-- `bumpSizeCode` executes in `2` steps, setting `szReg` to `nxt` and framing other `K`-kept
registers. -/
theorem bumpSizeCode_exec [DecidableEq ι] {R w cur nxt : ℕ} {K : Fin R → Prop} {op : BinOp}
    {szReg oneReg : Fin R} {x : AddressSpace.Data ι R}
    (hszk : K szReg) (hone : ¬K oneReg) (hw : 0 < w) (hx : x.Bounded w)
    (hcur : x.regs szReg = cur) (hev : op.evalExact cur 1 = some nxt) (hfit : Fits w nxt) :
    let y := (x.set oneReg 1).set szReg nxt
    CodeExecPeak (σ := σ) w (bumpSizeCode op szReg oneReg) x
      (fun z pk => z = y ∧ ∀ p, pk p = (x.addressSpaces p).frontier) 2 ∧
    y.Bounded w ∧ y.addressSpaces = x.addressSpaces ∧ y.regs szReg = nxt ∧
    ∀ j, K j → j ≠ szReg → y.regs j = x.regs j := by
  have h1 : Fits w 1 := Nat.one_lt_two_pow hw.ne'
  have he : CodeExecPeak (σ := σ) w (.op (.exactBin op szReg szReg oneReg)) (x.set oneReg 1)
      (fun z pk => z = _ ∧ ∀ p, pk p = (x.addressSpaces p).frontier) 1 :=
    CodeExecPeak.exactBin (by
      change op.evalExact (Function.update x.regs oneReg 1 szReg)
        (Function.update x.regs oneReg 1 oneReg) = some nxt
      rw [Function.update_of_ne (ne_of_kept hszk hone), Function.update_self, hcur]
      exact hev) hfit
  exact ⟨CodeExecPeak.seq_eq_same (CodeExecPeak.const h1) (fun _ => le_rfl) he,
    (hx.set h1).set hfit, rfl, Function.update_self _ _ _,
    fun j hjk hjn => (Function.update_of_ne hjn _ _).trans
      (Function.update_of_ne (ne_of_kept hjk hone) _ _)⟩

/-- Kept registers disjoint from `Set.range rmap` are unchanged after a renamed subroutine
extension. -/
theorem extend_kept {R m₀ : ℕ} {K : Fin R → Prop} {rmap : Fin m₀ → Fin R}
    {gz : AddressSpace.Data ι m₀} {u tgt : AddressSpace.Data ι R}
    (hrm : ∀ m, ¬K (rmap m)) (huk : ∀ j, K j → u.regs j = tgt.regs j) {j : Fin R} (hj : K j) :
    (gz.extend rmap u).regs j = tgt.regs j :=
  (AddressSpace.Data.extend_regs_of_notMem _ _ fun ⟨m, hm⟩ => hrm m (hm ▸ hj)).trans (huk j hj)

/-- Per-atom postcondition before the scratch-clearing epilogue runs. -/
@[expose] def PreClearPost {ι : Type*} {r R k : ℕ} (w₁ w₂ : ℕ) (portIdx : ι → Fin k)
    (baseOf : ι → ℕ) (sizeReg : Fin k → Fin R)
    (Rel : AddressSpace.Data ι r → AddressSpace.Data ι R → Prop)
    (tgt : AddressSpace.Data ι R) (post : AddressSpace.Data ι r → (ι → ℕ) → Prop)
    (u : AddressSpace.Data ι R) (pk : ι → ℕ) : Prop :=
  ∃ y pk₁, post y pk₁ ∧ Rel y u ∧
    (∀ p, pk p = baseOf p + packedWords (pk₁ p) w₁ w₂) ∧
    (∀ j : Fin k, j ∉ Set.range portIdx → u.regs (sizeReg j) = tgt.regs (sizeReg j)) ∧
    ∀ p a, a < baseOf p → (u.addressSpaces p).mem a = (tgt.addressSpaces p).mem a

/-- Structured simulation postcondition tracking `Rel`, exact packed peaks, scratch-zero
preservation, unused `sizeReg` slots, and background cells below `baseOf`. -/
@[expose] def SimPost {ι : Type*} {r R k : ℕ} (w₁ w₂ : ℕ) (portIdx : ι → Fin k)
    (baseOf : ι → ℕ) (sizeReg : Fin k → Fin R)
    (Rel : AddressSpace.Data ι r → AddressSpace.Data ι R → Prop)
    (ScratchZero : AddressSpace.Data ι R → Prop)
    (tgt : AddressSpace.Data ι R) (post : AddressSpace.Data ι r → (ι → ℕ) → Prop)
    (z : AddressSpace.Data ι R) (pk₂ : ι → ℕ) : Prop :=
  (∃ y pk₁, post y pk₁ ∧ Rel y z ∧
    ∀ p, pk₂ p = baseOf p + packedWords (pk₁ p) w₁ w₂) ∧
  (ScratchZero tgt → ScratchZero z) ∧
  (∀ j : Fin k, j ∉ Set.range portIdx → z.regs (sizeReg j) = tgt.regs (sizeReg j)) ∧
  ∀ p a, a < baseOf p → (z.addressSpaces p).mem a = (tgt.addressSpaces p).mem a

/-- Append a relation- and frontier-preserving scratch-clearing epilogue `clr`, folding its peaks
into `c`'s via `frontier_le` and upgrading `PreClearPost` to `SimPost`. -/
theorem withClear_exec [DecidableEq ι] {r R k w₁ w₂ T Tc : ℕ} {portIdx : ι → Fin k}
    {baseOf : ι → ℕ} {sizeReg : Fin k → Fin R}
    {Rel : AddressSpace.Data ι r → AddressSpace.Data ι R → Prop}
    {ScratchZero : AddressSpace.Data ι R → Prop}
    {c clr : AddressSpace.Code σ .exact R} {tgt : AddressSpace.Data ι R}
    {post : AddressSpace.Data ι r → (ι → ℕ) → Prop}
    (hclear : ∀ {y u}, Rel y u → ∃ z : AddressSpace.Data ι R,
      CodeExecPeak w₂ clr u (fun v pk => v = z ∧ ∀ p, pk p = (u.addressSpaces p).frontier) Tc ∧
      Rel y z ∧ z.addressSpaces = u.addressSpaces ∧ ScratchZero z ∧
      ∀ q : Fin k, z.regs (sizeReg q) = u.regs (sizeReg q))
    (h : CodeExecPeak w₂ c tgt (PreClearPost w₁ w₂ portIdx baseOf sizeReg Rel tgt post) T) :
    CodeExecPeak w₂ (.seq c clr) tgt
      (SimPost w₁ w₂ portIdx baseOf sizeReg Rel ScratchZero tgt post) (T + Tc) :=
  h.frontier_le.seq fun _ pk ⟨⟨y, pk₁, hp, hru, hpk, hout, hbg⟩, hfr⟩ => by
    obtain ⟨z, e, hrz, has, hzs, hsz⟩ := hclear hru
    refine e.mono (fun _ pk₂ ⟨hz, hpk₂⟩ => ?_) le_rfl
    rw [show (fun p => max (pk p) (pk₂ p)) = pk from
      funext fun p => Nat.max_eq_left ((hpk₂ p).le.trans (hfr p))]
    exact hz ▸ ⟨⟨y, pk₁, hp, hrz, hpk⟩, fun _ => hzs,
      fun j hj => (hsz j).trans (hout j hj), fun p a ha => has ▸ hbg p a ha⟩

/-- Build `PreClearPost` for an atom whose peak equals pre-step frontiers. -/
theorem mk_preClear_same {r R k w₁ w₂ : ℕ} {portIdx : ι → Fin k} {baseOf : ι → ℕ}
    {sizeReg : Fin k → Fin R} {Rel : AddressSpace.Data ι r → AddressSpace.Data ι R → Prop}
    {src src' : AddressSpace.Data ι r} {tgt u : AddressSpace.Data ι R}
    {post : AddressSpace.Data ι r → (ι → ℕ) → Prop} {pk : ι → ℕ}
    (hfr : ∀ p, (tgt.addressSpaces p).frontier =
      baseOf p + packedWords (src.addressSpaces p).frontier w₁ w₂)
    (hp : post src' (fun p => (src.addressSpaces p).frontier)) (hru : Rel src' u)
    (hpk : ∀ p, pk p = (tgt.addressSpaces p).frontier)
    (hout : ∀ j : Fin k, j ∉ Set.range portIdx → u.regs (sizeReg j) = tgt.regs (sizeReg j))
    (hbg : ∀ p a, a < baseOf p → (u.addressSpaces p).mem a = (tgt.addressSpaces p).mem a) :
    PreClearPost w₁ w₂ portIdx baseOf sizeReg Rel tgt post u pk :=
  ⟨src', _, hp, hru, fun p => (hpk p).trans (hfr p), hout, hbg⟩

/-- Reflexive `SimPost` for `skip` and direct loop exits. -/
theorem sim_refl {r R k w₁ w₂ : ℕ} {portIdx : ι → Fin k} {baseOf : ι → ℕ}
    {sizeReg : Fin k → Fin R} {Rel : AddressSpace.Data ι r → AddressSpace.Data ι R → Prop}
    {ScratchZero : AddressSpace.Data ι R → Prop}
    {src : AddressSpace.Data ι r} {tgt : AddressSpace.Data ι R}
    {post : AddressSpace.Data ι r → (ι → ℕ) → Prop}
    (hrel : Rel src tgt)
    (hfr : ∀ p, (tgt.addressSpaces p).frontier =
      baseOf p + packedWords (src.addressSpaces p).frontier w₁ w₂)
    (hp : post src (fun p => (src.addressSpaces p).frontier)) :
    SimPost w₁ w₂ portIdx baseOf sizeReg Rel ScratchZero tgt post tgt
      (fun p => (tgt.addressSpaces p).frontier) :=
  ⟨⟨src, _, hp, hrel, hfr⟩, id, fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Compose `SimPost` across `CodeExecPeak.seq` using `pk_max_packed`. -/
theorem sim_join [DecidableEq ι] {r R k w₁ w₂ T : ℕ} {portIdx : ι → Fin k}
    {baseOf S_peak : ι → ℕ} {sizeReg : Fin k → Fin R}
    {Rel : AddressSpace.Data ι r → AddressSpace.Data ι R → Prop}
    {ScratchZero : AddressSpace.Data ι R → Prop}
    {c₂ : AddressSpace.Code σ .exact R} {tgt : AddressSpace.Data ι R}
    {mid post : AddressSpace.Data ι r → (ι → ℕ) → Prop}
    (hpeak : ∀ y pk, post y pk → y.Bounded w₁ → ∀ p, pk p ≤ S_peak p)
    (ih₂ : ∀ y pk₁, mid y pk₁ →
      (∀ z (pk₂ : ι → ℕ), post z (fun p => max (pk₁ p) (pk₂ p)) → z.Bounded w₁ →
        ∀ p, pk₂ p ≤ S_peak p) →
      ∀ {u : AddressSpace.Data ι R}, Rel y u →
        CodeExecPeak w₂ c₂ u
          (SimPost w₁ w₂ portIdx baseOf sizeReg Rel ScratchZero u
            (fun z pk₂ => post z (fun p => max (pk₁ p) (pk₂ p)))) T) :
    ∀ u pk₁', SimPost w₁ w₂ portIdx baseOf sizeReg Rel ScratchZero tgt mid u pk₁' →
      CodeExecPeak w₂ c₂ u
        (fun z pk₂' => SimPost w₁ w₂ portIdx baseOf sizeReg Rel ScratchZero tgt post z
          (fun p => max (pk₁' p) (pk₂' p))) T := by
  rintro u pk₁' ⟨⟨y, pk₁, hy, hru, hpk₁⟩, hsz₁, hout₁, hbg₁⟩
  refine (ih₂ y pk₁ hy (fun z pk₂ hpz hbz p =>
    (Nat.le_max_right _ _).trans (hpeak z _ hpz hbz p)) hru).mono ?_ le_rfl
  rintro z pk₂' ⟨⟨y₂, pk₂, hp₂, hrz, hpk₂⟩, hsz₂, hout₂, hbg₂⟩
  exact ⟨⟨y₂, _, hp₂, hrz, pk_max_packed hpk₁ hpk₂⟩,
    fun hs => hsz₂ (hsz₁ hs), fun j hj => (hout₂ j hj).trans (hout₁ j hj),
    fun p a ha => (hbg₂ p a ha).trans (hbg₁ p a ha)⟩

end Cslib.WordRAM.WordSize.AddressSpace

end
