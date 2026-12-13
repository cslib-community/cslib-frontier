/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.FourRussians.Table
public import CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArray
public import CslibFrontier.DataStructure.Memory.TripleFrame
public import CslibFrontier.DataStructure.WordRAM.FourRussians.PackedTable
public import CslibFrontier.Foundations.FieldTheory.Finite.Trinomial
import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic

/-!
# Bit-Packed Four-Russians Carryless Multiplication Table Initializer on the Word RAM

Intermediate Word-RAM realization step toward `#5349` ([LiLiangYuZhou2024], Section 5.1,
`arXiv:2310.20536v1`). Compiles the dynamic-programming initializer for a bit-packed
Four-Russians carryless multiplication table (`2 ^ (2 * b_tri)` entries of width `2 * b_tri` bits,
including the `b_tri = 0` boundary; `2 * b_tri < w` follows from the table's `Fits w` bound) via
`Tabulatable.ofStep` on `StorageBackend.bitPacked`, parameterized solely by chunk width `bTri : ℕ`
and `TableLayout`.

The bit-packed DP table initializer and its Word-RAM realization are original formalization
infrastructure over `Tabulatable.ofStep`, `StorageBackend.bitPacked`, and `Cslib.clmul`.

### Relation to existing Four-Russians `clmul` table initializers

The library already contains Four-Russians carryless multiplication tables in
`CslibFrontier/DataStructure/HashFamily/WordRAM/KWise.lean` (`TableRep`, `clmulTabLoop`),
`CslibFrontier/DataStructure/HashFamily/WordRAM/ReducedKWise.lean` (`TableRep`), and
`CslibFrontier/DataStructure/HashFamily/WordRAM/RuntimeReducedKWise/ParamsInit.lean`
(`initTableGenProg`). This module cannot reuse those initializers because:
- `KWise.TableRep` and `KWise.clmulTabLoop` store one full `w`-bit word per entry at
  `base + 8 + k + idx` (`2 ^ (2 * b) * w` bits) alongside an 8-word `KWise` header in a
  fixed-register `Code .exact 18` loop;
- `ReducedKWise.TableRep` and `RuntimeReducedKWise.initTableGenProg` pack a power-of-two `2 ^ p`
  entries per `w`-bit word without straddling word boundaries (`getLimb (2 * c)` indexed by
  `idx >>> p` and `idx &&& (2 ^ p - 1)`, leaving unused top bits per word whenever `2 * c` does
  not divide `w`) and are specialized to the fixed `reducedChunkBits` / `reducedPackShift` /
  `HashParams` universe-reduction layout.

For the planned integration with `#5349`, this module chooses `StorageBackend.bitPacked`, which
allows entries to straddle word boundaries. The initializer fills a preallocated slice of
`packedWords (2 ^ (2 * b_tri)) (2 * b_tri) w` words, including the guard words, for an arbitrary
runtime chunk width `b_tri` (including `b_tri = 0`) given only `bTri : ℕ` and `TableLayout`.
`BitBudget.lean` accounts for the shared tables in bits, independently of this layout.

## Main definitions

* `clmulChunkExp`, `clmulChunkBits`, `effLimbExp`, `effChunkBits`, `effHalfLimbs`: power-of-3
  Four-Russians chunk schedule reused across trinomial evaluation and tree routing.
* `clmulLayout`, `clmulSpec`, `ClmulTabRep`: Four-Russians `TableLayout`, entry specification, and
  representation invariant specializing `TableRep StorageBackend.bitPacked` to every entry
  `idx < 2 ^ (2 * b_tri)` holding `clmul (idx >>> b_tri) (idx &&& (2 ^ b_tri - 1))`.
* `initClmulTabGenProg`: compiled `Tabulatable.ofStep` initializer populating entries
  `[0, 2 ^ (2 * b_tri))`.

## Main results

* `clmulChunkBits_pos`, `clmulChunkBits_le`, `effChunkBits_pos`, `effHalfLimbs_pos`,
  `effChunkBits_le_clmulChunkBits`, `effHalfLimbs_mul_effChunkBits`,
  `two_mul_effHalfLimbs_mul_effChunkBits`: basic positivity and factorization identities for the
  power-of-3 chunk schedule.
* `ClmulTabRep.congr`: heap-frame congruence via `TableRep.congr` on `StorageBackend.bitPacked`.
* `realizes_initClmulTabGen`: uniform parameter-free `RealizesBounded .exact` certificate with
  zero residual local work.
* `initClmulTabGenProg_framedTriple`: `Memory.FramedTriple` specification with memory cost
  `≤ 6 * 2 ^ (2 * b_tri)`, exact `ClmulTabRep` postcondition, `Memory.WellFormed w` preservation,
  and frame confinement to `[clmulBase, clmulBase + packedWords ...)`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ClmulTabProg

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.WordRAM.FourRussians
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray

/-- Largest base-3 exponent `k_c` with `3 ^ k_c ≤ max 1 (⌊log₂ (max n 2)⌋ / 3)`. -/
@[expose] def clmulChunkExp (n : ℕ) : ℕ :=
  Nat.log 3 (max 1 (Nat.log 2 (max n 2) / 3))

/-- Power-of-3 Four-Russians chunk bit-width `b_tri = 3 ^ clmulChunkExp n`. -/
@[expose] def clmulChunkBits (n : ℕ) : ℕ :=
  3 ^ clmulChunkExp n

theorem clmulChunkBits_pos (n : ℕ) : 0 < clmulChunkBits n :=
  Nat.pow_pos (by decide)

theorem clmulChunkBits_le (n : ℕ) :
    clmulChunkBits n ≤ max 1 (Nat.log 2 (max n 2) / 3) :=
  Nat.pow_log_le_self 3 (by positivity)

/-- Effective limb exponent `min (clmulChunkExp n) t` for `TrinomialField t`. -/
@[expose] def effLimbExp (n t : ℕ) : ℕ :=
  min (clmulChunkExp n) t

/-- Effective limb width `c_eff = 3 ^ min (clmulChunkExp n) t ≤ clmulChunkBits n`. -/
@[expose] def effChunkBits (n t : ℕ) : ℕ :=
  3 ^ effLimbExp n t

/-- Half-field limb count `L₀ = 3 ^ (t - min (clmulChunkExp n) t)` (`L₀ * c_eff = 3 ^ t`). -/
@[expose] def effHalfLimbs (n t : ℕ) : ℕ :=
  3 ^ (t - effLimbExp n t)

theorem effChunkBits_pos (n t : ℕ) : 0 < effChunkBits n t :=
  Nat.pow_pos (by decide)

theorem effHalfLimbs_pos (n t : ℕ) : 0 < effHalfLimbs n t :=
  Nat.pow_pos (by decide)

theorem effChunkBits_le_clmulChunkBits (n t : ℕ) :
    effChunkBits n t ≤ clmulChunkBits n :=
  Nat.pow_le_pow_right (by decide) (Nat.min_le_left _ _)

theorem effHalfLimbs_mul_effChunkBits (n t : ℕ) :
    effHalfLimbs n t * effChunkBits n t = 3 ^ t := by
  dsimp only [effHalfLimbs, effChunkBits, effLimbExp]
  rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.min_le_right _ _)]

theorem two_mul_effHalfLimbs_mul_effChunkBits (n t : ℕ) :
    2 * effHalfLimbs n t * effChunkBits n t = 2 * 3 ^ t := by
  rw [Nat.mul_assoc, effHalfLimbs_mul_effChunkBits]

/-- Table descriptor for a bit-packed Four-Russians `clmul` table of `2 ^ (2 * b_tri)` entries
of `2 * b_tri` bits at word address `clmulBase` and machine word width `w`. -/
abbrev clmulLayout (clmulBase b_tri w : ℕ) : TableLayout :=
  ⟨clmulBase, 2 ^ (2 * b_tri), 2 * b_tri, w⟩

/-- Pure specification for entry `idx` of the Four-Russians `clmul` table:
`clmul (idx >>> b_tri) (idx &&& (2 ^ b_tri - 1))`. -/
abbrev clmulSpec (b_tri idx : ℕ) : ℕ :=
  clmul (idx >>> b_tri) (idx &&& (2 ^ b_tri - 1))

/-- Representation invariant for a bit-packed Four-Russians carryless multiplication table at
`clmulBase`: specializes `TableRep StorageBackend.bitPacked` to `clmulLayout clmulBase b_tri w`
and `clmulSpec b_tri`. -/
@[expose] def ClmulTabRep (clmulBase b_tri w : ℕ) (mem : ℕ → ℕ) : Prop :=
  TableRep StorageBackend.bitPacked (clmulLayout clmulBase b_tri w) (clmulSpec b_tri) mem

/-- `ClmulTabRep` depends only on words in
`[clmulBase, clmulBase + packedWords (2 ^ (2 * b_tri)) (2 * b_tri) w)`. -/
theorem ClmulTabRep.congr {clmulBase b_tri w : ℕ} {mem mem' : ℕ → ℕ}
    (hw : 0 < w) (h : ClmulTabRep clmulBase b_tri w mem)
    (heq : ∀ a, clmulBase ≤ a → a < clmulBase + packedWords (2 ^ (2 * b_tri)) (2 * b_tri) w →
      mem' a = mem a) :
    ClmulTabRep clmulBase b_tri w mem' :=
  TableRep.congr hw h fun a ha => by
    simp only [StorageBackend.bitPacked_region, clmulLayout, Set.mem_Ico] at ha
    exact heq a ha.1 ha.2

private theorem two_mul_lt_of_fits_packedWords {w clmulBase b_tri : ℕ}
    (hfit : Fits w (clmulBase + packedWords (2 ^ (2 * b_tri)) (2 * b_tri) w)) :
    2 * b_tri < w := by
  dsimp only [Fits, packedWords] at hfit
  have hw_pos : 0 < w := by
    by_contra hw
    rw [show w = 0 by omega, pow_zero] at hfit
    omega
  by_contra hge
  have hmul : 2 ^ w * w ≤ 2 ^ (2 * b_tri) * (2 * b_tri) + w - 1 := by
    calc 2 ^ w * w
      _ ≤ 2 ^ (2 * b_tri) * (2 * b_tri) :=
          Nat.mul_le_mul (Nat.pow_le_pow_right two_pos (by omega)) (by omega)
      _ ≤ 2 ^ (2 * b_tri) * (2 * b_tri) + w - 1 := by omega
  have hdiv : 2 ^ w ≤ (2 ^ (2 * b_tri) * (2 * b_tri) + w - 1) / w :=
    (Nat.le_div_iff_mul_le hw_pos).mpr hmul
  omega

private theorem clmul_step_arith {w bTri idx prev : ℕ}
    (hu : idx >>> bTri < 2 ^ bTri) (hprev : prev < 2 ^ (2 * bTri)) (h2b : 2 * bTri < w) :
    ((idx &&& (2 ^ bTri - 1)) &&& 1) * (idx >>> bTri) < 2 ^ w ∧
    prev <<< 1 < 2 ^ w ∧
    (((idx &&& (2 ^ bTri - 1)) &&& 1) * (idx >>> bTri) ^^^ (prev <<< 1)) < 2 ^ w := by
  have hmul_lt : ((idx &&& (2 ^ bTri - 1)) &&& 1) * (idx >>> bTri) < 2 ^ w :=
    ((Nat.mul_le_mul_right _ Nat.and_le_right).trans_eq (Nat.one_mul _)).trans_lt
      (hu.trans (Nat.pow_lt_pow_right Nat.one_lt_two (by omega)))
  have hsh_lt : prev <<< 1 < 2 ^ w :=
    (Nat.shiftLeft_lt hprev).trans_le (Nat.pow_le_pow_right two_pos (by omega))
  exact ⟨hmul_lt, hsh_lt, Nat.xor_lt_two_pow hmul_lt hsh_lt⟩

private abbrev clmulValid (bTri : ℕ) (L : TableLayout) (fr : ℕ) : Prop :=
  L.Ok StorageBackend.bitPacked.toStorageOps fr ∧
    L.numEntries = 2 ^ (2 * bTri) ∧ L.entryBits = 2 * bTri

private def clmulDpStep : (ℕ × TableLayout) × ℕ → Memory.Prog ℕ
  | ((bTri, L), idx) => do
    let u ← pure (idx >>> bTri)
    let v ← pure (idx &&& ((1 <<< bTri) - 1))
    if 0 < v then do
      let prevIdx ← pure ((u <<< bTri) + (v >>> 1))
      let prevVal ← StorageBackend.bitPacked.lookupProg (L, prevIdx)
      pure (((v &&& 1) * u) ^^^ (prevVal <<< 1))
    else
      pure 0

private theorem clmulDpStep_realizes :
    Tabulatable.StepRealizes StorageBackend.bitPacked (WordEncoding.encode (α := ℕ))
      (fun bTri => 2 ^ (2 * bTri)) clmulSpec clmulValid clmulDpStep := by
  unfold clmulDpStep
  realize [StorageBackend.bitPacked.realizes_lookup]
  all_goals (
    rcases d with ⟨⟨bTri, L⟩, idx⟩
    dsimp only at *
    obtain ⟨rfl, ⟨hok, hnum, hbits⟩, hidx_lt, hpref⟩ := h
    have h2b_lt : 2 * bTri < L.wordWidth := by
      have hpow := hwords (Fin.castAdd (WordEncoding.width ℕ) (Fin.natAdd (WordEncoding.width ℕ) 1))
      simp only [appendWords_castAdd, appendWords_natAdd, tableLayoutWords_coord_1, Fits,
        hnum] at hpow
      exact (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp hpow
    obtain ⟨hu_lt, hv_lt, _, hp_le, hp_lt_fn, _, hp_u, hp_v⟩ := clmulTab_index_props hidx_lt
    dsimp only [Fits] at *
    try rw [Nat.one_shiftLeft] at hc
    try rw [Nat.one_shiftLeft])
  all_goals first
    | omega
    | exact Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
    | exact (Nat.lt_two_pow_self (n := L.wordWidth)).trans_le' (by omega)
    | exact lt_of_le_of_lt hp_le (hidx_lt.trans (Nat.pow_lt_pow_right Nat.one_lt_two h2b_lt))
    | (have hp_lt : (idx >>> bTri <<< bTri) + ((idx &&& (2 ^ bTri - 1)) >>> 1) < idx :=
         hp_lt_fn (by omega)
       have hres := (framedTriple_iff.mp
         (StorageBackend.bitPacked.triple_lookup hok (hnum ▸ hp_lt.trans hidx_lt))).2.2.2.1
       rw [clientResult_width] at hres
       have hprev_eq := hres.trans (hpref _ hp_lt)
       dsimp only [clmulSpec] at hprev_eq
       have hprev_lt : (Memory.spec 0).clientResult s
           (StorageBackend.bitPacked.lookupProg
             (L, (idx >>> bTri <<< bTri) + ((idx &&& (2 ^ bTri - 1)) >>> 1))) <
           2 ^ (2 * bTri) := by
         rw [hprev_eq, hp_u, hp_v]
         refine clmul_lt_two_pow_two_mul hu_lt ?_
         rw [Nat.shiftRight_eq_div_pow]
         exact (Nat.div_le_self _ _).trans_lt hv_lt
       have harith := clmul_step_arith hu_lt hprev_lt h2b_lt
       first | exact harith.1 | exact harith.2.1 | exact harith.2.2)

private theorem clmulDpStep_triple {bTri : ℕ} {L : TableLayout} {idx : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed L.wordWidth s) (hv : clmulValid bTri L s.frontier)
    (hidx : idx < 2 ^ (2 * bTri))
    (hprev : ∀ j < idx, StorageBackend.bitPacked.read L s.mem j = clmulSpec bTri j) :
    Memory.FramedTriple L.wordWidth s (clmulDpStep ((bTri, L), idx))
      StorageBackend.bitPacked.lookupCost (StorageBackend.bitPacked.region L)
      fun v t => t.frontier = s.frontier ∧ Memory.WellFormed L.wordWidth t ∧
        v = clmulSpec bTri idx ∧
        ∀ j < idx, StorageBackend.bitPacked.read L t.mem j = clmulSpec bTri j := by
  obtain ⟨_, _, _, _, hp_lt_fn, _, hp_u, hp_v⟩ := clmulTab_index_props hidx
  dsimp only [clmulDpStep]
  rw [Nat.one_shiftLeft]
  simp only [pure_bind]
  split_ifs with hv0
  · have hp_lt : (idx >>> bTri <<< bTri) + ((idx &&& (2 ^ bTri - 1)) >>> 1) < idx :=
      hp_lt_fn hv0.ne'
    refine (Memory.FramedTriple.bind_same (c₂ := 0)
      (((StorageBackend.bitPacked.triple_lookup hv.1 (hv.2.1 ▸ hp_lt.trans hidx)).frame_mono
        (Set.empty_subset _)).mono le_rfl fun prevVal t hpt => ?_)).mono
      (Nat.add_zero _).le fun _ _ h => h
    rcases hpt with ⟨hpr, rfl⟩
    refine Memory.FramedTriple.pure ⟨rfl, hwf, ?_, hprev⟩
    rw [hpr, hprev _ hp_lt]
    dsimp only [clmulSpec]
    rw [hp_u, hp_v]
    exact clmul_eq_bit_mul_xor _ _
  · refine (Memory.FramedTriple.pure ⟨rfl, hwf, ?_, hprev⟩).mono
      (Nat.zero_le _) fun _ _ h => h
    have hvz : idx &&& (2 ^ bTri - 1) = 0 := by omega
    rw [clmulSpec, hvz, clmul_zero_right]

private def clmulTable :
    Tabulatable StorageBackend.bitPacked (WordEncoding.encode (α := ℕ))
      (fun bTri => 2 ^ (2 * bTri)) (fun bTri => 2 * bTri)
      (fun bTri => 2 ^ (2 * bTri) *
        (StorageBackend.bitPacked.lookupCost + StorageBackend.bitPacked.writeCost))
      clmulSpec clmulValid :=
  Tabulatable.ofStep StorageBackend.bitPacked (WordEncoding.encode (α := ℕ))
    (fun bTri => 2 ^ (2 * bTri)) (fun bTri => 2 * bTri)
    (fun _ => StorageBackend.bitPacked.lookupCost) clmulSpec clmulValid
    (fun hv => hv)
    (fun _ hi =>
      clmul_lt_two_pow_two_mul (clmulTab_index_props hi).1 (clmulTab_index_props hi).2.1)
    clmulDpStep
    StorageBackend.bitPacked_one_le_writeMem
    clmulDpStep_realizes
    (fun hwf hv hi hpref => clmulDpStep_triple hwf hv hi hpref)

/-- Compiled `Memory.Prog` initializer populating all `2 ^ (2 * bTri)` entries of the Four-Russians
`clmul` table specified by `(bTri, L)` via `Tabulatable.ofStep`. -/
def initClmulTabGenProg : ℕ × TableLayout → Memory.Prog Unit :=
  clmulTable.initProg

/-- Uniform parameter-free `RealizesBounded .exact` certificate for `initClmulTabGenProg`. -/
theorem realizes_initClmulTabGen :
    RealizesBounded .exact initClmulTabGenProg
      (appendWords (WordEncoding.encode (α := ℕ)) tableLayoutWords)
      (WordEncoding.encode (α := Unit))
      (fun w (bTri, L) s =>
        L.wordWidth = w ∧ L.Ok StorageBackend.bitPacked.toStorageOps s.frontier ∧
        L.numEntries = 2 ^ (2 * bTri) ∧ L.entryBits = 2 * bTri)
      (fun _ _ => 0) := by
  unfold initClmulTabGenProg
  exact clmulTable.realizes_init

/-- Exact `Memory.FramedTriple` specification for `initClmulTabGenProg`: populates
`ClmulTabRep clmulBase b_tri w t.mem` in at most `6 * 2 ^ (2 * b_tri)` memory operations,
confined to `[clmulBase, clmulBase + packedWords (2 ^ (2 * b_tri)) (2 * b_tri) w)`, preserving
`s₀.frontier` and `Memory.WellFormed w`. -/
theorem initClmulTabGenProg_framedTriple {w clmulBase b_tri : ℕ} {s₀ : Memory.State}
    (hwf₀ : Memory.WellFormed w s₀)
    (hfr : clmulBase + packedWords (2 ^ (2 * b_tri)) (2 * b_tri) w ≤ s₀.frontier) :
    let L := clmulLayout clmulBase b_tri w
    Memory.FramedTriple w s₀ (initClmulTabGenProg (b_tri, L)) (6 * 2 ^ (2 * b_tri))
      (Set.Ico clmulBase (clmulBase + packedWords (2 ^ (2 * b_tri)) (2 * b_tri) w))
      fun _ t => t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
        ClmulTabRep clmulBase b_tri w t.mem := by
  intro L
  have h2b_lt := two_mul_lt_of_fits_packedWords (hwf₀.frontier_fits.of_le hfr)
  have hok : L.Ok StorageBackend.bitPacked.toStorageOps s₀.frontier := by
    rw [StorageBackend.bitPacked_ok]
    dsimp only [L]
    exact ⟨by omega, h2b_lt.le, hfr⟩
  have htri := clmulTable.triple_init (L := L) hwf₀ ⟨hok, rfl, rfl⟩
  dsimp only [L] at htri
  rw [StorageBackend.bitPacked_region] at htri
  dsimp only [initClmulTabGenProg]
  refine htri.mono ?_ fun _ t ⟨hfr', hwf', hrep⟩ => ⟨hfr', hwf', hrep⟩
  simp [StorageBackend.bitPacked_lookupCost, StorageBackend.bitPacked_writeCost, Nat.mul_comm]

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ClmulTabProg

end
