/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.FourRussians.Table
public import CslibFrontier.Computability.WordRAM.Realization.Basic
public import CslibFrontier.Computability.WordRAM.Realization.Loop
public import CslibFrontier.Computability.WordRAM.Realization.Structure
public import CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArray
public import CslibFrontier.DataStructure.Memory.TripleFrame
public import CslibFrontier.DataStructure.WordRAM.FourRussians.PackedTable
public import CslibFrontier.Foundations.FieldTheory.Finite.Trinomial
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArrayProg
import CslibFrontier.Tactic.Realize

/-!
# Bit-Packed Four-Russians Carryless Multiplication Table Initializer on the Word RAM

Intermediate Word-RAM realization step toward `#5349` ([LiLiangYuZhou2024], Section 5.1,
`arXiv:2310.20536v1`). Compiles the dynamic-programming initializer for a bit-packed
Four-Russians carryless multiplication table (`2 ^ (2 * b_tri)` entries of width `2 * b_tri` bits,
including the `b_tri = 0` boundary; `2 * b_tri < w` follows from the table's `Fits w` bound) into
parameter-free (`¬ReadsWidth`) `Memory.Prog` subroutines certified via `Realizes .exact`,
`Realizes.iterate₀`, and `Memory.FramedTriple`.

The bit-packed DP table initializer and its Word-RAM realization are original formalization
infrastructure over `BitPackedArrayProg`, `Cslib.clmul`, and `FramedLoop`.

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

For the planned integration with `#5349`, this module chooses `BitPackedArray` storage, which
allows entries to straddle word boundaries. The initializer fills a preallocated slice of
`packedWords (2 ^ (2 * b_tri)) (2 * b_tri) w` words, including the guard words, for an arbitrary
runtime chunk width `b_tri` (including `b_tri = 0`) over a 3-word `ClmulInitEnv`.
`BitBudget.lean` accounts for the shared tables in bits, independently of this layout.

## Main definitions

* `clmulChunkExp`, `clmulChunkBits`, `effLimbExp`, `effChunkBits`, `effHalfLimbs`: power-of-3
  Four-Russians chunk schedule reused across trinomial evaluation and tree routing.
* `clmulLayout`, `clmulSpec`, `ClmulTabRep`: Four-Russians `TableLayout`, entry specification, and
  representation invariant specializing `TableRep StorageBackend.bitPacked` to every entry
  `idx < 2 ^ (2 * b_tri)` holding `clmul (idx >>> b_tri) (idx &&& (2 ^ b_tri - 1))`.
* `ClmulInitEnv`, `encClmulInitEnv`: minimal 3-word register environment `(clmulBase, bTri, w)`.
* `initClmulStepGenProg`, `InitClmulStepPre`, `initClmulTabGenProg`: single DP step,
  frontier-independent safety domain, and bounded loop populating the full table.

## Main results

* `clmulChunkBits_pos`, `clmulChunkBits_le`, `effChunkBits_pos`, `effHalfLimbs_pos`,
  `effChunkBits_le_clmulChunkBits`, `effHalfLimbs_mul_effChunkBits`,
  `two_mul_effHalfLimbs_mul_effChunkBits`: basic positivity and factorization identities for the
  power-of-3 chunk schedule.
* `ClmulTabRep.congr`: heap-frame congruence via `TableRep.congr` on `StorageBackend.bitPacked`.
* `realizes_initClmulTabGen`: uniform parameter-free `Realizes .exact` certificate with zero
  residual local work.
* `initClmulTabGenProg_framedTriple`: `iterationSafe` and `Memory.FramedTriple` specification with
  memory cost `≤ 6 * 2 ^ (2 * b_tri)`, exact `ClmulTabRep` postcondition, `Memory.WellFormed w`
  preservation, and frame confinement to `[clmulBase, clmulBase + packedWords ...)`.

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

/-- Runtime environment for building a bit-packed Four-Russians `clmul` table. -/
structure ClmulInitEnv where
  /-- Base word address of the bit-packed `clmul` table. -/
  clmulBase : ℕ
  /-- Chunk bit-width `b_tri` (`2 * b_tri < w`). -/
  bTri : ℕ
  /-- Machine word width `w`. -/
  w : ℕ
  deriving DecidableEq

/-- Faithful 3-word register encoding of `ClmulInitEnv`. -/
word_enc_structure encClmulInitEnv : ClmulInitEnv where
  clmulBase : wordWords, bTri : wordWords, w : wordWords

instance : WordEncoding ClmulInitEnv := ⟨3, encClmulInitEnv⟩

/-- Single DP step filling entry `idx` of the Four-Russians `clmul` table and returning `idx + 1`.
-/
def initClmulStepGenProg : ClmulInitEnv × ℕ → Memory.Prog ℕ
  | (env, idx) => do
    let twoBTri ← pure (env.bTri + env.bTri)
    let maskB ← pure ((1 <<< env.bTri) - 1)
    let u ← pure (idx >>> env.bTri)
    let v ← pure (idx &&& maskB)
    if 0 < v then do
      let prevIdx ← pure ((u <<< env.bTri) + (v >>> 1))
      let prevVal ← readPackedGenProg (((env.clmulBase, 0), (twoBTri, env.w)), prevIdx)
      let newVal ← pure (((v &&& 1) * u) ^^^ (prevVal <<< 1))
      writePackedGenProg ((((env.clmulBase, 0), (twoBTri, env.w)), idx), newVal)
      pure (idx + 1)
    else do
      writePackedGenProg ((((env.clmulBase, 0), (twoBTri, env.w)), idx), 0)
      pure (idx + 1)

/-- Frontier-independent safety domain for `initClmulStepGenProg`. -/
@[expose] def InitClmulStepPre (w : ℕ) : ClmulInitEnv × ℕ → Memory.State → Prop
  | (env, idx), _ =>
    env.w = w ∧ idx < 2 ^ (2 * env.bTri) ∧
    Fits w (env.clmulBase + packedWords (2 ^ (2 * env.bTri)) (2 * env.bTri) w)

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

private theorem realizes_initClmulStepGen :
    Realizes .exact initClmulStepGenProg
      (WordEncoding.encode (α := ClmulInitEnv × ℕ))
      (WordEncoding.encode (α := ℕ))
      InitClmulStepPre (fun _ _ => 0) := by
  realize [realizes_readPackedGen, realizes_writePackedGen]
  all_goals (
    rcases d with ⟨env, idx⟩
    obtain ⟨hw_eq, hidx_lt, hfit_end⟩ := h
    subst hw_eq
    have h2b_lt : 2 * env.bTri < env.w := two_mul_lt_of_fits_packedWords hfit_end
    have hw_pos : 0 < env.w := by omega
    have hpow2b : Fits env.w (2 ^ (2 * env.bTri)) := Nat.pow_lt_pow_right Nat.one_lt_two h2b_lt
    obtain ⟨hu_lt, _, _, _, hp_lt_fn, _, _, _⟩ := clmulTab_index_props hidx_lt
    have hsh1_b : 1 <<< env.bTri = 2 ^ env.bTri := by rw [Nat.shiftLeft_eq, one_mul]
    have h2b_eq : env.bTri + env.bTri = 2 * env.bTri := (two_mul env.bTri).symm
    dsimp only [Fits] at *
    simp only [hsh1_b, h2b_eq, readPackedGenProg, clientResult_readPackedProg, Nat.add_zero] at *)
  all_goals first
    | omega
    | exact Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
    | exact (Nat.lt_two_pow_self (n := env.w)).trans_le' (by omega)
    | exact ⟨2 ^ (2 * env.bTri), by trivial, hw_pos, h2b_lt.le,
        (hp_lt_fn (by omega)).trans hidx_lt, by simpa only [Nat.add_zero] using hfit_end⟩
    | exact ⟨2 ^ (2 * env.bTri), by trivial, hw_pos, h2b_lt.le, hidx_lt,
        by simpa only [Nat.add_zero] using hfit_end⟩
    | (have hbit : (idx &&& (2 ^ env.bTri - 1)) &&& 1 ≤ 1 := by
         rw [Nat.and_one_is_mod]
         omega
       have hmul : ((idx &&& (2 ^ env.bTri - 1)) &&& 1) * (idx >>> env.bTri) ≤ idx >>> env.bTri :=
         (Nat.mul_le_mul_right _ hbit).trans_eq (Nat.one_mul _)
       have hmul_lt : ((idx &&& (2 ^ env.bTri - 1)) &&& 1) * (idx >>> env.bTri) < 2 ^ env.w :=
         hmul.trans_lt (hu_lt.trans (Nat.pow_lt_pow_right Nat.one_lt_two (by omega)))
       have hsh_lt :
           (readPacked env.clmulBase (2 * env.bTri) env.w s.mem
             ((idx >>> env.bTri <<< env.bTri) + ((idx &&& (2 ^ env.bTri - 1)) >>> 1))) <<< 1 <
             2 ^ env.w := by
         rw [Nat.shiftLeft_eq, pow_one]
         have hp : readPacked env.clmulBase (2 * env.bTri) env.w s.mem
             ((idx >>> env.bTri <<< env.bTri) + ((idx &&& (2 ^ env.bTri - 1)) >>> 1)) <
             2 ^ (env.w - 1) :=
           (readPacked_lt _ _ _ _ _).trans_le (Nat.pow_le_pow_right two_pos (by omega))
         have h2w : 2 ^ (env.w - 1) * 2 = 2 ^ env.w := by
           rw [← pow_succ, Nat.sub_add_cancel hw_pos]
         omega
       first
         | exact hmul_lt
         | exact hsh_lt
         | exact Nat.xor_lt_two_pow hmul_lt hsh_lt)

/-- Bounded loop executing `fuel` DP steps of `initClmulStepGenProg` starting at index `idx₀`. -/
def initClmulTabGenProg : (ClmulInitEnv × ℕ) × ℕ → Memory.Prog ℕ
  | ((env, idx₀), fuel) => iterate initClmulStepGenProg env fuel idx₀

/-- Uniform parameter-free `Realizes .exact` certificate for `initClmulTabGenProg`. -/
theorem realizes_initClmulTabGen :
    Realizes .exact initClmulTabGenProg
      (WordEncoding.encode (α := (ClmulInitEnv × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w ((env, idx₀), fuel) s =>
        iterationSafe initClmulStepGenProg InitClmulStepPre w env fuel idx₀ s)
      (fun _ _ => 0) :=
  Realizes.iterate₀ (WordEncoding.encode (α := ClmulInitEnv))
    (WordEncoding.encode (α := ℕ)) realizes_initClmulStepGen fun ⟨env, idx⟩ s => by
      dsimp only [initClmulStepGenProg]
      simp only [pure_bind]
      split_ifs
      · simp only [readPackedGenProg, writePackedGenProg, memoryCost_bind',
          memoryCost_readPackedProg, memoryCost_writePackedProg, memoryCost_pure]
        omega
      · simp only [writePackedGenProg, memoryCost_bind', memoryCost_writePackedProg,
          memoryCost_pure]
        omega

private theorem initClmulStep_framedTriple {w clmulBase b_tri k : ℕ} {s : Memory.State}
    (hk : k < 2 ^ (2 * b_tri)) (hwf : Memory.WellFormed w s)
    (hfr : clmulBase + packedWords (2 ^ (2 * b_tri)) (2 * b_tri) w ≤ s.frontier)
    (hprev : ∀ i < k, readPacked clmulBase (2 * b_tri) w s.mem i =
      clmul (i >>> b_tri) (i &&& (2 ^ b_tri - 1))) :
    let env : ClmulInitEnv := ⟨clmulBase, b_tri, w⟩
    let N := 2 ^ (2 * b_tri)
    InitClmulStepPre w (env, k) s ∧
    Memory.FramedTriple w s (initClmulStepGenProg (env, k)) 6
      (Set.Ico clmulBase (clmulBase + packedWords N (2 * b_tri) w))
      fun r t =>
        r = k + 1 ∧ t.frontier = s.frontier ∧ Memory.WellFormed w t ∧
        (∀ i < k + 1, readPacked clmulBase (2 * b_tri) w t.mem i =
          clmul (i >>> b_tri) (i &&& (2 ^ b_tri - 1))) := by
  intro env N
  have hfit_end := hwf.frontier_fits.of_le hfr
  have h2b_lt : 2 * b_tri < w := two_mul_lt_of_fits_packedWords hfit_end
  have hw_pos : 0 < w := by omega
  obtain ⟨hu_lt, hv_lt, _, _, hp_lt_fn, _, hp_u, hp_v⟩ := clmulTab_index_props hk
  set u := k >>> b_tri
  set v := k &&& (2 ^ b_tri - 1)
  set pIdx := (u <<< b_tri) + (v >>> 1)
  refine ⟨⟨rfl, hk, hfit_end⟩, ?_⟩
  have hwrite (val : ℕ) (hval : val = clmul u v) :
      Memory.FramedTriple w s
        (writePackedGenProg ((((clmulBase, 0), (2 * b_tri, w)), k), val) >>= fun _ => pure (k + 1))
        4 (Set.Ico clmulBase (clmulBase + packedWords N (2 * b_tri) w))
        fun r t =>
          r = k + 1 ∧ t.frontier = s.frontier ∧ Memory.WellFormed w t ∧
          (∀ i < k + 1, readPacked clmulBase (2 * b_tri) w t.mem i =
            clmul (i >>> b_tri) (i &&& (2 ^ b_tri - 1))) := by
    have hW := (framedTriple_writePackedGen (w := w) (base := clmulBase) (offset := 0) (N := N)
      (k := 2 * b_tri) (idx := k) (val := val)
      (S := Set.Ico clmulBase (clmulBase + packedWords N (2 * b_tri) w))
      hw_pos h2b_lt.le hk hwf (by simpa only [Nat.add_zero] using hfr)
      (by simpa only [Nat.add_zero] using subset_rfl)).wellFormed hwf
    refine hW.call (c₂ := 0) subset_rfl ?_
    rintro _ _ ⟨⟨_, rfl⟩, hwf'⟩ _
    refine .pure ⟨rfl, rfl, hwf', fun i hi => ?_⟩
    rw [Nat.add_zero]
    rcases eq_or_ne i k with rfl | hne
    · rw [hval, readPacked_writePacked_self _ _ _ _ _ (clmul_lt_two_pow_two_mul hu_lt hv_lt)]
    · rw [readPacked_writePacked_of_ne hw_pos s.mem hne val]
      exact hprev i (by omega)
  unfold initClmulStepGenProg
  have hsh1_b : 1 <<< b_tri = 2 ^ b_tri := by rw [Nat.shiftLeft_eq, one_mul]
  have h2b_eq : b_tri + b_tri = 2 * b_tri := (two_mul b_tri).symm
  dsimp only [env]
  simp only [pure_bind, hsh1_b, h2b_eq]
  split_ifs with hv0
  · have hp_lt : pIdx < k := hp_lt_fn hv0.ne'
    have hR := framedTriple_readPackedGen (base := clmulBase) (offset := 0) (N := N)
      (k := 2 * b_tri) (idx := pIdx) hw_pos (hp_lt.trans hk)
      (by simpa only [Nat.add_zero] using hfr)
    refine hR.call_eq (c₂ := 4) (Set.empty_subset _) ?_
    rw [Nat.add_zero, hprev pIdx hp_lt, hp_u, hp_v]
    exact hwrite _ (clmul_eq_bit_mul_xor u v)
  · exact (hwrite 0 (by rw [show v = 0 by omega, clmul_zero_right])).mono (by omega) fun _ _ h => h

/-- Exact `iterationSafe` and `Memory.FramedTriple` specification for `initClmulTabGenProg`:
populates `ClmulTabRep clmulBase b_tri w t.mem` in at most `6 * 2 ^ (2 * b_tri)` memory operations,
confined to `[clmulBase, clmulBase + packedWords (2 ^ (2 * b_tri)) (2 * b_tri) w)`, preserving
`s₀.frontier` and `Memory.WellFormed w`. -/
theorem initClmulTabGenProg_framedTriple {w clmulBase b_tri : ℕ} {s₀ : Memory.State}
    (hwf₀ : Memory.WellFormed w s₀)
    (hfr : clmulBase + packedWords (2 ^ (2 * b_tri)) (2 * b_tri) w ≤ s₀.frontier) :
    let env : ClmulInitEnv := ⟨clmulBase, b_tri, w⟩
    let N := 2 ^ (2 * b_tri)
    iterationSafe initClmulStepGenProg InitClmulStepPre w env N 0 s₀ ∧
    Memory.FramedTriple w s₀ (initClmulTabGenProg ((env, 0), N)) (6 * N)
      (Set.Ico clmulBase (clmulBase + packedWords N (2 * b_tri) w)) fun r t =>
        r = N ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
        ClmulTabRep clmulBase b_tri w t.mem := by
  intro env N
  refine Memory.FramedTriple.iterate
    (fun k idx t =>
      idx = k ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
      ∀ i < k, readPacked clmulBase (2 * b_tri) w t.mem i =
        clmul (i >>> b_tri) (i &&& (2 ^ b_tri - 1)))
    ⟨rfl, rfl, hwf₀, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
    (fun k hk idx t ⟨hidx, hfr_t, hwf_t, hprev_t⟩ _ => by
      subst hidx
      obtain ⟨hsafe, hft⟩ := initClmulStep_framedTriple hk hwf_t (hfr_t.symm ▸ hfr) hprev_t
      exact ⟨hsafe, hft.mono le_rfl fun r t' ⟨hr, hfr', hwf', htab'⟩ =>
        ⟨hr, hfr'.trans hfr_t, hwf', htab'⟩⟩)
    (fun r t ⟨hr, hfr_t, hwf_t, htab⟩ _ =>
      ⟨hr, hfr_t, hwf_t, fun i hi => by
        simpa only [StorageBackend.bitPacked_read] using htab i hi⟩)

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ClmulTabProg

end
