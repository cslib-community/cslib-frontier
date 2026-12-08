/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Realization.Basic
public import CslibFrontier.Computability.WordRAM.Realization.Loop
public import CslibFrontier.Computability.WordRAM.Realization.Structure
public import CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArray
public import CslibFrontier.DataStructure.Memory.TripleFrame
public import CslibFrontier.Foundations.FieldTheory.Finite.Trinomial
import CslibFrontier.Computability.WordRAM.FourRussians.Table
import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic
import CslibFrontier.Computability.WordRAM.Realization.LoopCongr
import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArrayProg
import CslibFrontier.DataStructure.WordRAM.FourRussians.PackedTable

/-!
# Bit-Packed Four-Russians Carryless Multiplication Table Initializer on the Word RAM

Intermediate Word-RAM realization step toward `#5349` ([LiLiangYuZhou2024], Section 5.1,
`arXiv:2310.20536v1`). Instantiates `Cslib.WordRAM.FourRussians.Tabulatable.ofStep` on
`StorageBackend.bitPacked` (`PackedTable`) for the dynamic-programming carryless multiplication
table (`2 ^ (2 * b_tri)` entries of width `2 * b_tri` bits, including `b_tri = 0`), while also
providing the frontier-unbounded (`Realizes .exact`, arbitrary `(idx₀, fuel)`) `initClmulTabGenProg`
certificate over the 3-word `ClmulInitEnv`.

## Main definitions

* `clmulChunkExp`, `clmulChunkBits`, `effLimbExp`, `effChunkBits`, `effHalfLimbs`: power-of-3
  Four-Russians chunk schedule reused across trinomial evaluation and tree routing.
* `ClmulTabRep`: representation invariant asserting every entry `idx < 2 ^ (2 * b_tri)` holds
  `clmul (idx >>> b_tri) (idx &&& (2 ^ b_tri - 1))`.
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
  preservation, and frame confinement to `[clmulBase, clmulBase + packedWords ...)`, derived from
  `Tabulatable.ofStep` on `StorageBackend.bitPacked`.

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

/-- Representation invariant for a bit-packed Four-Russians carryless multiplication table at
`clmulBase`: for every `idx < 2 ^ (2 * b_tri)`, entry `idx` holds
`clmul (idx >>> b_tri) (idx &&& (2 ^ b_tri - 1))` packed in `2 * b_tri` bits. -/
@[expose] def ClmulTabRep (clmulBase b_tri w : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ idx < 2 ^ (2 * b_tri),
    readPacked clmulBase (2 * b_tri) w mem idx =
      clmul (idx >>> b_tri) (idx &&& (2 ^ b_tri - 1))

private abbrev clmulLayout (clmulBase b_tri w : ℕ) : TableLayout :=
  ⟨clmulBase, 2 ^ (2 * b_tri), 2 * b_tri, w⟩

private abbrev clmulSpec (b_tri idx : ℕ) : ℕ :=
  clmul (idx >>> b_tri) (idx &&& (2 ^ b_tri - 1))

private theorem clmulTabRep_iff_tableRep {clmulBase b_tri w : ℕ} {mem : ℕ → ℕ} :
    ClmulTabRep clmulBase b_tri w mem ↔
      TableRep StorageBackend.bitPacked (clmulLayout clmulBase b_tri w) (clmulSpec b_tri) mem := by
  simp only [ClmulTabRep, TableRep, StorageBackend.bitPacked_read, clmulLayout, clmulSpec]

/-- `ClmulTabRep` depends only on words in
`[clmulBase, clmulBase + packedWords (2 ^ (2 * b_tri)) (2 * b_tri) w)`. -/
theorem ClmulTabRep.congr {clmulBase b_tri w : ℕ} {mem mem' : ℕ → ℕ}
    (hw : 0 < w) (h : ClmulTabRep clmulBase b_tri w mem)
    (heq : ∀ a, clmulBase ≤ a → a < clmulBase + packedWords (2 ^ (2 * b_tri)) (2 * b_tri) w →
      mem' a = mem a) :
    ClmulTabRep clmulBase b_tri w mem' :=
  clmulTabRep_iff_tableRep.mpr <|
    (clmulTabRep_iff_tableRep.mp h).congr hw fun a ha => by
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

private def clmulDpStep : (ClmulInitEnv × TableLayout) × ℕ → Memory.Prog ℕ
  | ((env, L), idx) => do
    let u ← pure (idx >>> env.bTri)
    let v ← pure (idx &&& ((1 <<< env.bTri) - 1))
    if 0 < v then do
      let prevIdx ← pure ((u <<< env.bTri) + (v >>> 1))
      let prevVal ← StorageBackend.bitPacked.lookupProg (L, prevIdx)
      pure (((v &&& 1) * u) ^^^ (prevVal <<< 1))
    else
      pure 0

/-- Single DP step filling entry `idx` of the Four-Russians `clmul` table and returning `idx + 1`.
-/
def initClmulStepGenProg : ClmulInitEnv × ℕ → Memory.Prog ℕ
  | (env, idx) => do
    let L := clmulLayout env.clmulBase env.bTri env.w
    let val ← clmulDpStep ((env, L), idx)
    StorageBackend.bitPacked.writeProg ((L, idx), val)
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

private theorem clmul_step_arith {b_tri w idx prev : ℕ} (hw_pos : 0 < w)
    (h2b_lt : 2 * b_tri < w) (hu_lt : idx >>> b_tri < 2 ^ b_tri)
    (hprev : prev < 2 ^ (2 * b_tri)) :
    ((idx &&& (2 ^ b_tri - 1)) &&& 1) * (idx >>> b_tri) < 2 ^ w ∧ prev <<< 1 < 2 ^ w := by
  have hbit : (idx &&& (2 ^ b_tri - 1)) &&& 1 ≤ 1 := by
    rw [Nat.and_one_is_mod]
    omega
  have hmul : ((idx &&& (2 ^ b_tri - 1)) &&& 1) * (idx >>> b_tri) ≤ idx >>> b_tri :=
    (Nat.mul_le_mul_right _ hbit).trans_eq (Nat.one_mul _)
  have hmul_lt : ((idx &&& (2 ^ b_tri - 1)) &&& 1) * (idx >>> b_tri) < 2 ^ w :=
    hmul.trans_lt (hu_lt.trans (Nat.pow_lt_pow_right Nat.one_lt_two (by omega)))
  have hsh_lt : prev <<< 1 < 2 ^ w := by
    rw [Nat.shiftLeft_eq, pow_one]
    have hp : prev < 2 ^ (w - 1) :=
      hprev.trans_le (Nat.pow_le_pow_right two_pos (by omega))
    have h2w : 2 ^ (w - 1) * 2 = 2 ^ w := by
      rw [← pow_succ, Nat.sub_add_cancel hw_pos]
    omega
  exact ⟨hmul_lt, hsh_lt⟩

private theorem realizes_initClmulStepGen :
    Realizes .exact initClmulStepGenProg
      (WordEncoding.encode (α := ClmulInitEnv × ℕ))
      (WordEncoding.encode (α := ℕ))
      InitClmulStepPre (fun _ _ => 0) := by
  unfold initClmulStepGenProg clmulDpStep
  dsimp only [clmulLayout]
  simp only [StorageBackend.bitPacked_lookupProg, StorageBackend.bitPacked_writeProg]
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
    dsimp only [Fits] at *
    simp only [hsh1_b, readPackedGenProg, clientResult_readPackedProg, Nat.add_zero] at *)
  all_goals first
    | omega
    | exact Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
    | exact (Nat.lt_two_pow_self (n := env.w)).trans_le' (by omega)
    | exact ⟨2 ^ (2 * env.bTri), by trivial, hw_pos, h2b_lt.le,
        (hp_lt_fn (by omega)).trans hidx_lt, by simpa only [Nat.add_zero] using hfit_end⟩
    | exact ⟨2 ^ (2 * env.bTri), by trivial, hw_pos, h2b_lt.le, hidx_lt,
        by simpa only [Nat.add_zero] using hfit_end⟩
    | (have hlt := readPacked_lt env.clmulBase (2 * env.bTri) env.w s.mem
         ((idx >>> env.bTri <<< env.bTri) + ((idx &&& (2 ^ env.bTri - 1)) >>> 1))
       have ⟨hmul_lt, hsh_lt⟩ := clmul_step_arith hw_pos h2b_lt hu_lt hlt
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
      dsimp only [initClmulStepGenProg, clmulDpStep, clmulLayout]
      simp only [StorageBackend.bitPacked_lookupProg, StorageBackend.bitPacked_writeProg,
        pure_bind]
      split_ifs
      · simp only [readPackedGenProg, writePackedGenProg, memoryCost_bind',
          memoryCost_readPackedProg, memoryCost_writePackedProg, memoryCost_pure]
        omega
      · simp only [writePackedGenProg, memoryCost_bind', memoryCost_writePackedProg,
          memoryCost_pure]
        omega

private abbrev clmulValid (env : ClmulInitEnv) (L : TableLayout) (fr : ℕ) : Prop :=
  L = clmulLayout env.clmulBase env.bTri env.w ∧
    L.Ok StorageBackend.bitPacked.toStorageOps fr

private theorem clmulValid_ok {env : ClmulInitEnv} {L : TableLayout} {fr : ℕ}
    (h : clmulValid env L fr) :
    L.Ok StorageBackend.bitPacked.toStorageOps fr ∧
      L.numEntries = 2 ^ (2 * env.bTri) ∧ L.entryBits = 2 * env.bTri := by
  rcases h with ⟨rfl, hok⟩
  exact ⟨hok, rfl, rfl⟩

private theorem clmulSpec_lt {env : ClmulInitEnv} {L : TableLayout} {fr idx : ℕ}
    (_hv : clmulValid env L fr) (hidx : idx < 2 ^ (2 * env.bTri)) :
    clmulSpec env.bTri idx < 2 ^ (2 * env.bTri) := by
  obtain ⟨hu, hv, _, _, _, _, _, _⟩ := clmulTab_index_props hidx
  exact clmul_lt_two_pow_two_mul hu hv

private theorem clmulDpStep_realizes :
    RealizesBounded .exact clmulDpStep
      (appendWords (appendWords (WordEncoding.encode (α := ClmulInitEnv)) tableLayoutWords)
        (WordEncoding.encode (α := ℕ)))
      (WordEncoding.encode (α := ℕ))
      (fun w ((env, L), idx) s => L.wordWidth = w ∧ clmulValid env L s.frontier ∧
        Memory.WellFormed w s ∧ idx < 2 ^ (2 * env.bTri) ∧
        ∀ j < idx, StorageBackend.bitPacked.read L s.mem j = clmulSpec env.bTri j)
      (fun _ _ => 0) := by
  dsimp only [clmulDpStep]
  realize [StorageBackend.bitPacked.realizes_lookup]
  all_goals (
    rcases d with ⟨⟨env, L⟩, idx⟩
    dsimp only at *
    obtain ⟨rfl, ⟨rfl, hok⟩, hwf, hidx_lt, _⟩ := h
    have hfit_end := hwf.frontier_fits.of_le hok.2.2
    simp only [StorageBackend.bitPacked_words] at hfit_end
    have h2b_lt : 2 * env.bTri < env.w := two_mul_lt_of_fits_packedWords hfit_end
    have hw_pos : 0 < env.w := hok.1
    obtain ⟨hu_lt, _, _, hp_le, hp_lt_fn, _, _, _⟩ := clmulTab_index_props hidx_lt
    have hsh1_b : 1 <<< env.bTri = 2 ^ env.bTri := by rw [Nat.shiftLeft_eq, one_mul]
    dsimp only [Fits] at *
    try rw [hsh1_b] at hc
    try rw [hsh1_b])
  all_goals first
    | omega
    | exact Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
    | exact (Nat.lt_two_pow_self (n := env.w)).trans_le' (by omega)
    | exact lt_of_le_of_lt hp_le (hidx_lt.trans (Nat.pow_lt_pow_right Nat.one_lt_two h2b_lt))
    | (have hres := (framedTriple_iff.mp (StorageBackend.bitPacked.triple_lookup hok
         ((hp_lt_fn (by omega)).trans hidx_lt))).2.2.2.1
       rw [clientResult_width, StorageBackend.bitPacked_read] at hres
       have hlt := readPacked_lt env.clmulBase (2 * env.bTri) env.w s.mem
         ((idx >>> env.bTri <<< env.bTri) + ((idx &&& (2 ^ env.bTri - 1)) >>> 1))
       rw [← hres] at hlt
       have ⟨hmul_lt, hsh_lt⟩ := clmul_step_arith hw_pos h2b_lt hu_lt hlt
       first
         | exact hmul_lt
         | exact hsh_lt
         | exact Nat.xor_lt_two_pow hmul_lt hsh_lt)

private theorem clmulDpStep_triple {env : ClmulInitEnv} {L : TableLayout} {idx : ℕ}
    {s : Memory.State} (hwf : Memory.WellFormed L.wordWidth s)
    (hv : clmulValid env L s.frontier) (hidx : idx < 2 ^ (2 * env.bTri))
    (hpref : ∀ j < idx, StorageBackend.bitPacked.read L s.mem j = clmulSpec env.bTri j) :
    Memory.FramedTriple L.wordWidth s (clmulDpStep ((env, L), idx)) 2
      (StorageBackend.bitPacked.region L) fun v t =>
        t.frontier = s.frontier ∧ Memory.WellFormed L.wordWidth t ∧
        v = clmulSpec env.bTri idx ∧
        ∀ j < idx, StorageBackend.bitPacked.read L t.mem j = clmulSpec env.bTri j := by
  rcases hv with ⟨rfl, hok⟩
  obtain ⟨_, _, _, _, hp_lt_fn, _, hp_u, hp_v⟩ := clmulTab_index_props hidx
  set u := idx >>> env.bTri
  set v := idx &&& (2 ^ env.bTri - 1)
  unfold clmulDpStep
  have hsh1_b : 1 <<< env.bTri = 2 ^ env.bTri := by rw [Nat.shiftLeft_eq, one_mul]
  dsimp only [clmulLayout]
  simp only [pure_bind, hsh1_b]
  split_ifs with hv0
  · have hp_lt : (u <<< env.bTri) + (v >>> 1) < idx := hp_lt_fn hv0.ne'
    let L_pref : TableLayout := ⟨env.clmulBase, idx, 2 * env.bTri, env.w⟩
    have hok_pref : L_pref.Ok StorageBackend.bitPacked.toStorageOps s.frontier := by
      simp only [StorageBackend.bitPacked_ok, L_pref] at hok ⊢
      exact ⟨hok.1, hok.2.1, le_trans (Nat.add_le_add_left
        (packedWords_mono hidx.le le_rfl) _) hok.2.2⟩
    have hrep_pref : TableRep StorageBackend.bitPacked L_pref (clmulSpec env.bTri) s.mem :=
      fun j hj => by simpa only [StorageBackend.bitPacked_read, L_pref] using hpref j hj
    have hR := framedTriple_tableLookup hok_pref hp_lt hrep_pref
    rw [show StorageBackend.bitPacked.lookupProg (L_pref, (u <<< env.bTri) + (v >>> 1)) =
        StorageBackend.bitPacked.lookupProg (clmulLayout env.clmulBase env.bTri env.w,
          (u <<< env.bTri) + (v >>> 1)) from by
      simp only [StorageBackend.bitPacked_lookupProg, clmulLayout, L_pref]] at hR
    refine (Memory.FramedTriple.bind_same (c₂ := 0)
      ((hR.frame_mono (Set.empty_subset _)).mono le_rfl fun r t ⟨hr, ht⟩ =>
        Memory.FramedTriple.pure ⟨ht ▸ rfl, ht ▸ hwf, ?_, fun j hj => ht ▸ hpref j hj⟩)).mono
      (StorageBackend.bitPacked_lookupCost ▸ (Nat.add_zero 2).le) fun _ _ h => h
    rw [hr]
    dsimp only [clmulSpec]
    rw [hp_u, hp_v, ← clmul_eq_bit_mul_xor u v]
  · exact (Memory.FramedTriple.pure
      ⟨rfl, hwf, by rw [clmulSpec, show idx &&& (2 ^ env.bTri - 1) = 0 by omega,
        clmul_zero_right], hpref⟩).mono
      (Nat.zero_le 2) fun _ _ h => h

private def clmulTable :
    Tabulatable StorageBackend.bitPacked (WordEncoding.encode (α := ClmulInitEnv))
      (fun env => 2 ^ (2 * env.bTri)) (fun env => 2 * env.bTri)
      (fun env => 2 ^ (2 * env.bTri) * (2 + StorageBackend.bitPacked.writeCost))
      (fun env => clmulSpec env.bTri) clmulValid :=
  Tabulatable.ofStep StorageBackend.bitPacked (WordEncoding.encode (α := ClmulInitEnv))
    (fun env => 2 ^ (2 * env.bTri)) (fun env => 2 * env.bTri) (fun _ => 2)
    (fun env => clmulSpec env.bTri) clmulValid
    clmulValid_ok clmulSpec_lt clmulDpStep clmulDpStep_realizes clmulDpStep_triple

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
  have hfit_end := hwf₀.frontier_fits.of_le hfr
  have h2b_lt : 2 * b_tri < w := two_mul_lt_of_fits_packedWords hfit_end
  have hv : clmulValid env (clmulLayout clmulBase b_tri w) s₀.frontier := by
    simp only [clmulValid, StorageBackend.bitPacked_ok, clmulLayout]
    exact ⟨rfl, Nat.lt_of_le_of_lt (Nat.zero_le _) h2b_lt, h2b_lt.le, hfr⟩
  have hsafe := Tabulatable.ofStep_iterationSafe @clmulValid_ok @clmulSpec_lt clmulDpStep
    @clmulDpStep_triple hwf₀ hv
  refine ⟨iterationSafe_imp hsafe (fun _ => rfl) fun _ _ ⟨_, _, _, hi, _⟩ =>
    ⟨rfl, hi, hfit_end⟩, ?_⟩
  have htri := clmulTable.triple_init hwf₀ hv
  rw [clmulTable, Tabulatable.ofStep_initProg] at htri
  have hiter : iterate (fun x =>
      Prod.casesOn x.1 fun _ L => do
        let v ← clmulDpStep x
        StorageBackend.bitPacked.writeProg ((L, x.2), v)
        pure (x.2 + 1)) (env, clmulLayout clmulBase b_tri w) N 0 =
      initClmulTabGenProg ((env, 0), N) := by
    dsimp only [initClmulTabGenProg]
    apply iterate_congr
    intro _
    rfl
  rw [hiter] at htri
  dsimp only [clmulLayout] at htri
  obtain ⟨hvld, hcost, hmod, hfr', hwf', hrep⟩ := framedTriple_iff.mp htri
  rw [validHistory_bind'] at hvld
  have hhist : (Memory.spec w).clientHistory s₀
      (initClmulTabGenProg ((env, 0), N) >>= fun _ => pure ()) =
      (Memory.spec w).clientHistory s₀ (initClmulTabGenProg ((env, 0), N)) :=
    (congrArg (·.2.2) ((Memory.spec w).runClient_bind
      (initClmulTabGenProg ((env, 0), N)) (fun _ => pure ()) s₀)).trans
      (List.append_nil _)
  rw [hhist, StorageBackend.bitPacked_writeCost] at hcost
  rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
    at hmod hfr' hwf' hrep
  have hres : (Memory.spec w).clientResult s₀ (initClmulTabGenProg ((env, 0), N)) = N := by
    rw [clientResult_width]
    exact (iterate_nat_inv initClmulStepGenProg env N (fun _ _ => True)
      (fun i _ _ _ => ⟨by
        dsimp only [initClmulStepGenProg]
        rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_bind]
        rfl, trivial⟩)
      s₀ trivial).1
  refine framedTriple_iff.mpr ⟨hvld.1, hcost.trans (by simp [N, env, Nat.mul_comm]), ?_, ?_⟩
  · simpa only [StorageBackend.bitPacked_region, clmulLayout] using hmod
  · rw [hres]
    exact ⟨rfl, hfr', hwf', clmulTabRep_iff_tableRep.mpr hrep⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ClmulTabProg

end
