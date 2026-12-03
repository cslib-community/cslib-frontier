/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.Dynamic.Spec
public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.Prog
public import CslibFrontier.DataStructure.Memory.TripleFrame
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Realize

/-!
# Small-Capacity Deterministic Flat Bit-Packed Dictionary for the `k`-Kick Tree Track

This module is an **intermediate regime step toward `#5186`**, providing the deterministic
small-capacity (`nMax < 2 ^ bMin`) regime for the `k`-kick tree dynamic dictionary track; the
large-capacity quotiented `k`-kick tree of [BenderFarachColtonKuszmaulKuszmaulLiu2022] and
top-level regime dispatch remain open under `#5186`.

The construction in this file is **original** (a local formalization fallback for capacities below
the asymptotic quotienting threshold `2 ^ bMin`): active `(key, val)` pairs occupy a dense prefix
`[0, len)` (`len = s.mem base ≤ nMax`) over the unquotiented
`CslibFrontier/DataStructure/Dictionary/WordRAM/KickTree/Layout.lean` layout
`mkKickTreeParams w nMax U V k 1 0 false` (`hSpace = 1`, `cMeta = 0`, `quotiented = false`).
Slot probing reuses `querySlotGenProg` and swap-compacted deletion reuses
`popUnindexedSlotGenProg` from `CslibFrontier/DataStructure/Dictionary/WordRAM/KickTree/Prog.lean`.
Under `nMax < 2 ^ bMin`, the word footprint fits within `kickTreeWords (bMin + 7) 15 U V w k nMax`
(`totalSpace_smallParams_le_kickTreeWords`), and the certified width-free Word-RAM realization
(`realizes_smallOpGen`, `work = 0`, `¬ReadsWidth`) combined with `smallOpProg_spec` executes every
`query`, `insert`, and `delete` deterministically with failure probability `0` and
`O(nMax + 1)` (`≤ 6 * nMax + 48` memory units) Word-RAM cost.

### Relation to `SuccinctWhp`'s small-regime fallback

The library already contains a deterministic small-regime flat bit-packed dictionary for
`Dynamic.spec U V nMax` in `CslibFrontier/DataStructure/Dictionary/SuccinctWhpFallback.lean`
(`SmallDictState`, `ValidSmallState`, `smallQuery`, `smallInsert`, `smallDelete`),
`CslibFrontier/DataStructure/Dictionary/SuccinctWhpParams.lean` (`smallSpaceWhp`),
`CslibFrontier/DataStructure/Dictionary/WordRAM/SuccinctWhpLayout.lean` (`SmallMemRep`,
`WhpCoreParams`), and
`CslibFrontier/DataStructure/Dictionary/WordRAM/SuccinctWhpSmallCsrProg.lean`
(`smallStepOpGenProg`, `encodeOpWhp`). This module does not import or reuse that construction
because `SuccinctWhp`'s fallback is coupled to a 32-word mode header, the 68-word `WhpCoreParams`
tuple, the `whpThreshold c` cutoff, a sparse `n_max`-slot lazy-delete layout scanning all `n_max`
slots via a `present` bit, double-tabulation hash-family imports, and legacy `ValidProg` /
`CostBoundedStep` proofs. Here we instead target the
`CslibFrontier/DataStructure/Dictionary/WordRAM/KickTree/Layout.lean` `KickTreeParams` footprint
(sharing `totalSpace_le_kickTreeWords_of_quotBits_le`, `querySlotGenProg`, and
`popUnindexedSlotGenProg`), maintain a dense swap-compacted `[0, len)` prefix, encode inputs via
`word_enc_structure`, and verify correctness and memory framing with `Memory.FramedTriple`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.smallParams`: unquotiented `KickTreeParams`
  configuration (`hSpace = 1`, `cMeta = 0`, `quotiented = false`).
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.SmallDictRep`: concrete flat-array memory
  representation invariant linking `Dictionary.State U` to
  `[base, base + totalSpace (smallParams ...))`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.SmallOpInput`, `encSmallOpInput`,
  `mkSmallOpInput`, `SmallOpSafe`, `smallOpGenProg`: `word_enc_structure`-encoded input record,
  direct operation input constructor, safety domain, and parameter-free `Memory.Prog` dictionary
  dispatch subroutine.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.kickEnv_smallParams`: `KickEnv` certificate for
  `smallParams U V w k nMax`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.totalSpace_smallParams_le_kickTreeWords`:
  `totalSpace (smallParams U V w k nMax) ≤ kickTreeWords (bMin + 7) 15 U V w k nMax` whenever
  `nMax < 2 ^ bMin`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.smallDictRep_init`: zeroed memory represents
  `Dictionary.empty U`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.realizes_smallOpGen`: uniform parameter-free
  `Realizes .exact` (`¬ReadsWidth`, zero auxiliary work) certificate for `smallOpGenProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.smallOpProg_spec`: end-to-end
  `Memory.FramedTriple` functional correctness, `SmallOpSafe`, admissibility, framing on
  `Set.Ico base (base + totalSpace (smallParams ...))`, `SmallDictRep` preservation, and
  `6 * nMax + 48` memory-cost bound across `query`, `insert`, and `delete`.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, W. Kuszmaul, and M. Liu,
  *On the Optimal Time/Space Tradeoff for Hash Tables*][BenderFarachColtonKuszmaulKuszmaulLiu2022],
  STOC 2022, pp. 1284–1297 (`arXiv:2111.00602v2`).
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.KickTree

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open scoped Cslib.WordRAM
open Cslib.DataStructure
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.KickTree
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray

/-- Unquotiented `KickTreeParams` configuration for the small-capacity flat bit-packed regime:
`hSpace = 1` (`mem base` stores `activeCount ≤ nMax`), `cMeta = 0`, `quotiented = false`. -/
@[expose] def smallParams (U V w k nMax : ℕ) : KickTreeParams :=
  mkKickTreeParams w nMax U V k 1 0 false

private theorem one_lt_totalSpace_smallParams (U V w k nMax : ℕ) :
    1 < totalSpace (smallParams U V w k nMax) := by
  rw [totalSpace_eq]
  have hq : 2 ≤ quotWords (smallParams U V w k nMax) := Nat.le_add_left 2 _
  dsimp only [smallParams, mkKickTreeParams] at hq ⊢
  omega

/-- `KickEnv` certificate for `smallParams U V w k nMax`. -/
theorem kickEnv_smallParams {U V w k nMax base : ℕ} (hn : nMax < 2 ^ w)
    (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w)
    (hfit : Fits w (base + totalSpace (smallParams U V w k nMax))) :
    KickEnv (smallParams U V w k nMax) w base := by
  have hw : 0 < w := by
    have h1 := one_lt_totalSpace_smallParams U V w k nMax
    by_contra hw0
    have hwz : w = 0 := by omega
    subst hwz
    change base + totalSpace (smallParams U V 0 k nMax) < 2 ^ 0 at hfit
    omega
  exact ⟨rfl, hw, Nat.clog_le_of_le_pow hU, Nat.clog_le_of_le_pow hV,
    metaBits_le_of_lt_pow hw hn, hfit⟩

/-- When `nMax < 2 ^ bMin`, `totalSpace (smallParams U V w k nMax)` fits within
`kickTreeWords (bMin + 7) 15 U V w k nMax` for all `U, V, w, k`. -/
theorem totalSpace_smallParams_le_kickTreeWords {bMin U V w k nMax : ℕ}
    (hn : nMax < 2 ^ bMin) :
    totalSpace (smallParams U V w k nMax) ≤
      kickTreeWords (bMin + 7) 15 U V w k nMax := by
  have hkey_le : nMax * keyBits U ≤ nMax * fullQuotBits U nMax + bMin * nMax := by
    rcases Nat.eq_zero_or_pos nMax with rfl | hpos
    · simp
    · have hb_lt : bucketIndexBits nMax < bMin := Nat.log_lt_of_lt_pow (by omega) hn
      have hk_add : keyBits U ≤ fullQuotBits U nMax + bMin := by
        unfold fullQuotBits
        omega
      calc nMax * keyBits U
          ≤ nMax * (fullQuotBits U nMax + bMin) := Nat.mul_le_mul_left _ hk_add
        _ = nMax * fullQuotBits U nMax + bMin * nMax := by
          rw [Nat.mul_add, Nat.mul_comm nMax bMin]
  simpa [smallParams, mkKickTreeParams] using
    totalSpace_le_kickTreeWords_of_quotBits_le (smallParams U V w k nMax) bMin hkey_le

/-- Concrete flat-array representation invariant on `[base, base + totalSpace (smallParams ...))`:
`mem base = len ≤ nMax` active entries occupy `[0, len)` with `occAt = 1`, pairwise distinct keys
`< U`, bounded values `< V`, `occAt = 0` on `[len, nMax)`, and exact lookup agreement with `dict`.
-/
structure SmallDictRep (U V w k nMax base : ℕ) (dict : Dictionary.State U)
    (mem : ℕ → ℕ) : Prop where
  /-- Active entry count fits within capacity `nMax`. -/
  len_le : mem base ≤ nMax
  /-- Every active slot `< mem base` is marked occupied (`1`). -/
  occ_one : ∀ i < mem base, occAt base (smallParams U V w k nMax) mem i = 1
  /-- Every inactive primary slot `mem base ≤ i < nMax` is marked vacant (`0`). -/
  occ_zero : ∀ i, mem base ≤ i → i < nMax → occAt base (smallParams U V w k nMax) mem i = 0
  /-- Every active slot stores a valid key `< U`. -/
  key_lt : ∀ i < mem base, quotAt base (smallParams U V w k nMax) mem i < U
  /-- Every active slot stores a bounded value `< V`. -/
  val_lt : ∀ i < mem base, valAt base (smallParams U V w k nMax) mem i < V
  /-- Stored keys in `[0, mem base)` are pairwise distinct. -/
  key_inj : ∀ i < mem base, ∀ j < mem base,
    quotAt base (smallParams U V w k nMax) mem i =
      quotAt base (smallParams U V w k nMax) mem j → i = j
  /-- Exact functional correspondence between `dict u` and active slots `[0, mem base)`. -/
  lookup_iff : ∀ (u : Fin U) (v : ℕ),
    dict u = some v ↔ ∃ i < mem base,
      quotAt base (smallParams U V w k nMax) mem i = u.val ∧
      valAt base (smallParams U V w k nMax) mem i = v

private theorem SmallDictRep.sound {U V w k nMax base : ℕ} {dict : Dictionary.State U}
    {mem : ℕ → ℕ} (hrep : SmallDictRep U V w k nMax base dict mem)
    {i : ℕ} (hi : i < mem base) :
    dict ⟨quotAt base (smallParams U V w k nMax) mem i, hrep.key_lt i hi⟩ =
      some (valAt base (smallParams U V w k nMax) mem i) :=
  (hrep.lookup_iff _ _).mpr ⟨i, hi, rfl, rfl⟩

private theorem SmallDictRep.of_sound_complete {U V w k nMax base : ℕ} {dict : Dictionary.State U}
    {mem : ℕ → ℕ}
    (hlen : mem base ≤ nMax)
    (hocc₁ : ∀ i < mem base, occAt base (smallParams U V w k nMax) mem i = 1)
    (hocc₀ : ∀ i, mem base ≤ i → i < nMax → occAt base (smallParams U V w k nMax) mem i = 0)
    (hkey : ∀ i < mem base, quotAt base (smallParams U V w k nMax) mem i < U)
    (hval : ∀ i < mem base, valAt base (smallParams U V w k nMax) mem i < V)
    (hinj : ∀ i < mem base, ∀ j < mem base,
      quotAt base (smallParams U V w k nMax) mem i =
        quotAt base (smallParams U V w k nMax) mem j → i = j)
    (hsound : ∀ i (hi : i < mem base),
      dict ⟨quotAt base (smallParams U V w k nMax) mem i, hkey i hi⟩ =
        some (valAt base (smallParams U V w k nMax) mem i))
    (hcomp : ∀ (u : Fin U) (v : ℕ), dict u = some v →
      ∃ i < mem base, quotAt base (smallParams U V w k nMax) mem i = u.val) :
    SmallDictRep U V w k nMax base dict mem := by
  refine ⟨hlen, hocc₁, hocc₀, hkey, hval, hinj,
    fun u v => ⟨fun hdu => ?_, fun ⟨i, hi, hq, hv⟩ => ?_⟩⟩
  · obtain ⟨i, hi, hq⟩ := hcomp u v hdu
    have hs := hsound i hi
    have hfin : (⟨quotAt base (smallParams U V w k nMax) mem i, hkey i hi⟩ : Fin U) = u :=
      Fin.ext hq
    rw [hfin, hdu] at hs
    exact ⟨i, hi, hq, Option.some.inj hs.symm⟩
  · have hfin : (⟨quotAt base (smallParams U V w k nMax) mem i, hkey i hi⟩ : Fin U) = u :=
      Fin.ext hq
    rw [← hfin, ← hv]
    exact hsound i hi

/-- Zeroed `[base, base + totalSpace (smallParams ...))` represents `Dictionary.empty U`. -/
theorem smallDictRep_init {U V w k nMax base : ℕ} {mem : ℕ → ℕ} (hw : 0 < w)
    (hz : ∀ a, base ≤ a → a < base + totalSpace (smallParams U V w k nMax) → mem a = 0) :
    SmallDictRep U V w k nMax base (Dictionary.empty U) mem := by
  set p := smallParams U V w k nMax
  have hpos : 1 < totalSpace p := one_lt_totalSpace_smallParams U V w k nMax
  have hb0 : mem base = 0 := hz base le_rfl (by omega)
  have hocc0 : occAt base p mem = fun _ => 0 :=
    occAt_zero_of_init p hw fun a ha1 ha2 =>
      hz a (Nat.le_of_add_right_le ha1) ha2
  exact SmallDictRep.of_sound_complete (by omega) (fun _ hi => by omega)
    (fun i _ _ => congrFun hocc0 i) (fun _ hi => by omega) (fun _ hi => by omega)
    (fun _ hi _ _ _ => by omega) (fun _ hi => by omega)
    (fun _ _ h => by simp [Dictionary.empty] at h)

private theorem SmallDictRep.len_eq_card_dom {U V w k nMax base : ℕ} {dict : Dictionary.State U}
    {mem : ℕ → ℕ} (hrep : SmallDictRep U V w k nMax base dict mem) :
    mem base = (Dictionary.dom dict).card := by
  classical
  set p := smallParams U V w k nMax
  set len := mem base
  let keyOf : Fin len → Fin U := fun i => ⟨quotAt base p mem i.val, hrep.key_lt i.val i.isLt⟩
  have hinj : Function.Injective keyOf := fun i j hij =>
    Fin.ext (hrep.key_inj i.val i.isLt j.val j.isLt (congrArg Fin.val hij))
  have himg : Finset.univ.image keyOf = Dictionary.dom dict := by
    ext u
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Dictionary.mem_dom_iff_isSome,
      Option.isSome_iff_exists]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨valAt base p mem i.val, hrep.sound i.isLt⟩
    · rintro ⟨v, hv⟩
      obtain ⟨i, hi, hq, _⟩ := (hrep.lookup_iff u v).mp hv
      exact ⟨⟨i, hi⟩, Fin.ext hq⟩
  rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_fin]

private theorem arrays_update_base {U V w k nMax base : ℕ} (hw : 0 < w) (m : ℕ → ℕ) (v : ℕ) :
    let p := smallParams U V w k nMax
    quotAt base p (Function.update m base v) = quotAt base p m ∧
      valAt base p (Function.update m base v) = valAt base p m ∧
      occAt base p (Function.update m base v) = occAt base p m := by
  have h := arrays_congr_of_eq_on (base := base) (smallParams U V w k nMax) hw
    (fun a ha1 _ => by
      have hne : a ≠ base := by
        have : (smallParams U V w k nMax).hSpace = 1 := rfl
        omega
      exact Function.update_of_ne hne v m)
  exact ⟨h.1, h.2.1, h.2.2.1⟩

private theorem SmallDictRep.append {U V w k nMax base : ℕ} {dict : Dictionary.State U}
    {m m' : ℕ → ℕ} {u : Fin U} {v : ℕ}
    (hrep : SmallDictRep U V w k nMax base dict m)
    (hdu : dict u = none) (hlt : m base < nMax) (hv_lt : v < V)
    (hbase : m' base = m base + 1)
    (hq : quotAt base (smallParams U V w k nMax) m' =
      Function.update (quotAt base (smallParams U V w k nMax) m) (m base) u.val)
    (hv : valAt base (smallParams U V w k nMax) m' =
      Function.update (valAt base (smallParams U V w k nMax) m) (m base) v)
    (ho : occAt base (smallParams U V w k nMax) m' =
      Function.update (occAt base (smallParams U V w k nMax) m) (m base) 1) :
    SmallDictRep U V w k nMax base (Function.update dict u (some v)) m' := by
  let p := smallParams U V w k nMax
  have hno_u : ∀ j < m base, quotAt base p m j ≠ u.val := fun j hj hqj => by
    have hsome := (hrep.lookup_iff u (valAt base p m j)).mpr ⟨j, hj, hqj, rfl⟩
    rw [hdu] at hsome
    cases hsome
  refine SmallDictRep.of_sound_complete (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i hi
    rw [hbase] at hi
    rw [ho, Function.update_apply]
    split_ifs
    · rfl
    · exact hrep.occ_one i (by omega)
  · intro i hle hi_n
    rw [hbase] at hle
    rw [ho, Function.update_of_ne (by omega)]
    exact hrep.occ_zero i (by omega) hi_n
  · intro i hi
    rw [hbase] at hi
    rw [hq, Function.update_apply]
    split_ifs
    · exact u.isLt
    · exact hrep.key_lt i (by omega)
  · intro i hi
    rw [hbase] at hi
    rw [hv, Function.update_apply]
    split_ifs
    · exact hv_lt
    · exact hrep.val_lt i (by omega)
  · intro i hi j hj heq_q
    rw [hbase] at hi hj
    rw [hq, Function.update_apply, Function.update_apply] at heq_q
    split_ifs at heq_q
    · omega
    · exact absurd heq_q.symm (hno_u j (by omega))
    · exact absurd heq_q (hno_u i (by omega))
    · exact hrep.key_inj i (by omega) j (by omega) heq_q
  · intro i hi
    rw [hbase] at hi
    by_cases hil : i = m base
    · subst hil
      have hq1 : quotAt base p m' (m base) = u.val := by rw [hq, Function.update_self]
      have hv1 : valAt base p m' (m base) = v := by rw [hv, Function.update_self]
      have hfin : ∀ h', (⟨quotAt base p m' (m base), h'⟩ : Fin U) = u := fun _ => Fin.ext hq1
      rw [hfin _, Function.update_self, hv1]
    · have hq1 : quotAt base p m' i = quotAt base p m i := by rw [hq, Function.update_of_ne hil]
      have hv1 : valAt base p m' i = valAt base p m i := by rw [hv, Function.update_of_ne hil]
      have hfin : ∀ h', (⟨quotAt base p m' i, h'⟩ : Fin U) =
          ⟨quotAt base p m i, hrep.key_lt i (by omega)⟩ := fun _ => Fin.ext hq1
      have hne : (⟨quotAt base p m i, hrep.key_lt i (by omega)⟩ : Fin U) ≠ u :=
        fun h => hno_u i (by omega) (congrArg Fin.val h)
      rw [hfin _, Function.update_of_ne hne, hv1]
      exact hrep.sound (by omega)
  · intro x w_val hdx
    by_cases hxu : x = u
    · subst hxu
      exact ⟨m base, by omega, by rw [hq, Function.update_self]⟩
    · rw [Function.update_of_ne hxu] at hdx
      obtain ⟨i, hi, hqi, _⟩ := (hrep.lookup_iff x w_val).mp hdx
      refine ⟨i, by omega, ?_⟩
      rw [hq, Function.update_of_ne hi.ne]
      exact hqi

private theorem SmallDictRep.overwrite {U V w k nMax base : ℕ} {dict : Dictionary.State U}
    {m m' : ℕ → ℕ} {u : Fin U} {slot v : ℕ}
    (hrep : SmallDictRep U V w k nMax base dict m)
    (hsl : slot < m base) (hq_sl : quotAt base (smallParams U V w k nMax) m slot = u.val)
    (hv_lt : v < V) (hbase : m' base = m base)
    (hq : quotAt base (smallParams U V w k nMax) m' = quotAt base (smallParams U V w k nMax) m)
    (hv : valAt base (smallParams U V w k nMax) m' =
      Function.update (valAt base (smallParams U V w k nMax) m) slot v)
    (ho : occAt base (smallParams U V w k nMax) m' = occAt base (smallParams U V w k nMax) m) :
    SmallDictRep U V w k nMax base (Function.update dict u (some v)) m' := by
  let p := smallParams U V w k nMax
  refine SmallDictRep.of_sound_complete (hbase ▸ hrep.len_le)
    (fun i hi => ho ▸ hrep.occ_one i (hbase ▸ hi))
    (fun i hle hi_n => ho ▸ hrep.occ_zero i (hbase ▸ hle) hi_n)
    (fun i hi => hq ▸ hrep.key_lt i (hbase ▸ hi)) ?_
    (fun i hi j hj heq_q => hrep.key_inj i (hbase ▸ hi) j (hbase ▸ hj) (hq ▸ heq_q)) ?_ ?_
  · intro i hi
    rw [hbase] at hi
    rw [hv, Function.update_apply]
    split_ifs
    · exact hv_lt
    · exact hrep.val_lt i hi
  · intro i hi
    rw [hbase] at hi
    have hq1 : quotAt base p m' i = quotAt base p m i := congrFun hq i
    by_cases his : i = slot
    · subst i
      have hv1 : valAt base p m' slot = v := by rw [hv, Function.update_self]
      have hfin : ∀ h', (⟨quotAt base p m' slot, h'⟩ : Fin U) = u :=
        fun _ => Fin.ext (hq1.trans hq_sl)
      rw [hfin _, Function.update_self, hv1]
    · have hv1 : valAt base p m' i = valAt base p m i := by rw [hv, Function.update_of_ne his]
      have hfin : ∀ h', (⟨quotAt base p m' i, h'⟩ : Fin U) =
          ⟨quotAt base p m i, hrep.key_lt i hi⟩ := fun _ => Fin.ext hq1
      have hne : (⟨quotAt base p m i, hrep.key_lt i hi⟩ : Fin U) ≠ u :=
        fun h => his (hrep.key_inj i hi slot hsl ((congrArg Fin.val h).trans hq_sl.symm))
      rw [hfin _, Function.update_of_ne hne, hv1]
      exact hrep.sound hi
  · intro x w_val hdx
    by_cases hxu : x = u
    · subst hxu
      exact ⟨slot, hbase ▸ hsl, (congrFun hq slot).trans hq_sl⟩
    · rw [Function.update_of_ne hxu] at hdx
      obtain ⟨i, hi, hqi, _⟩ := (hrep.lookup_iff x w_val).mp hdx
      exact ⟨i, hbase ▸ hi, (congrFun hq i).trans hqi⟩

private theorem SmallDictRep.swapDelete {U V w k nMax base : ℕ} {dict : Dictionary.State U}
    {m m' : ℕ → ℕ} {u : Fin U} {slot : ℕ}
    (hrep : SmallDictRep U V w k nMax base dict m)
    (hsl : slot < m base) (hq_sl : quotAt base (smallParams U V w k nMax) m slot = u.val)
    (hbase : m' base = m base - 1)
    (hq : quotAt base (smallParams U V w k nMax) m' =
      Function.update (Function.update (quotAt base (smallParams U V w k nMax) m) slot
        (quotAt base (smallParams U V w k nMax) m (m base - 1))) (m base - 1) 0)
    (hv : valAt base (smallParams U V w k nMax) m' =
      Function.update (Function.update (valAt base (smallParams U V w k nMax) m) slot
        (valAt base (smallParams U V w k nMax) m (m base - 1))) (m base - 1) 0)
    (ho : occAt base (smallParams U V w k nMax) m' =
      Function.update (Function.update (occAt base (smallParams U V w k nMax) m) slot
        (occAt base (smallParams U V w k nMax) m (m base - 1))) (m base - 1) 0) :
    SmallDictRep U V w k nMax base (Function.update dict u none) m' := by
  let p := smallParams U V w k nMax
  have hlen_le : m base ≤ nMax := hrep.len_le
  let srcIdx (i : ℕ) : ℕ := if i = slot then m base - 1 else i
  have hsrc_lt : ∀ i < m base - 1, srcIdx i < m base := fun i hi => by
    dsimp only [srcIdx]
    split_ifs <;> omega
  have hupd : ∀ {f f' : ℕ → ℕ},
      f' = Function.update (Function.update f slot (f (m base - 1))) (m base - 1) 0 →
      ∀ i < m base - 1, f' i = f (srcIdx i) := fun h i hi => by
    rw [h, Function.update_of_ne (by omega : i ≠ m base - 1), Function.update_apply]
    dsimp only [srcIdx]
    split_ifs <;> rfl
  have hq_src := hupd hq
  have hv_src := hupd hv
  refine SmallDictRep.of_sound_complete (by omega) ?_ ?_
    (fun i hi => (hq_src i (by omega)).symm ▸ hrep.key_lt (srcIdx i) (hsrc_lt i (by omega)))
    (fun i hi => (hv_src i (by omega)).symm ▸ hrep.val_lt (srcIdx i) (hsrc_lt i (by omega)))
    ?_ ?_ ?_
  · intro i hi
    rw [hbase] at hi
    rw [hupd ho i hi]
    exact hrep.occ_one (srcIdx i) (hsrc_lt i hi)
  · intro i hle hi_n
    rw [hbase] at hle
    rw [ho, Function.update_apply]
    split_ifs with hil
    · rfl
    · rw [Function.update_of_ne (by omega : i ≠ slot)]
      exact hrep.occ_zero i (by omega) hi_n
  · intro i hi j hj heq_q
    rw [hbase] at hi hj
    rw [hq_src i hi, hq_src j hj] at heq_q
    have hsrc_eq := hrep.key_inj (srcIdx i) (hsrc_lt i hi) (srcIdx j) (hsrc_lt j hj) heq_q
    dsimp only [srcIdx] at hsrc_eq
    split_ifs at hsrc_eq <;> omega
  · intro i hi
    rw [hbase] at hi
    have hsrc_ne : srcIdx i ≠ slot := by
      dsimp only [srcIdx]
      split_ifs <;> omega
    have hfin : ∀ h', (⟨quotAt base p m' i, h'⟩ : Fin U) =
        ⟨quotAt base p m (srcIdx i), hrep.key_lt (srcIdx i) (hsrc_lt i hi)⟩ :=
      fun _ => Fin.ext (hq_src i hi)
    have hne : (⟨quotAt base p m (srcIdx i), hrep.key_lt (srcIdx i) (hsrc_lt i hi)⟩ : Fin U) ≠ u :=
      fun h => hsrc_ne (hrep.key_inj (srcIdx i) (hsrc_lt i hi) slot hsl
        ((congrArg Fin.val h).trans hq_sl.symm))
    rw [hfin _, Function.update_of_ne hne, hv_src i hi]
    exact hrep.sound (hsrc_lt i hi)
  · intro x w_val hdx
    have hxu : x ≠ u := fun h => by
      subst h
      simp at hdx
    rw [Function.update_of_ne hxu] at hdx
    obtain ⟨j, hj, hqj, _⟩ := (hrep.lookup_iff x w_val).mp hdx
    have hjs : j ≠ slot := fun h => hxu (Fin.ext (hqj.symm.trans (h ▸ hq_sl)))
    by_cases hjl : j = m base - 1
    · subst hjl
      have hsl_lt : slot < m base - 1 := by omega
      refine ⟨slot, by omega, ?_⟩
      rw [hq_src slot hsl_lt]
      simpa [srcIdx] using hqj
    · have hj_lt : j < m base - 1 := by omega
      refine ⟨j, by omega, ?_⟩
      rw [hq_src j hj_lt]
      simpa [srcIdx, hjs] using hqj

private structure SmallScanEnv where
  base : ℕ
  uVal : ℕ
  rp : KickRuntimeParams

private word_enc_structure encSmallScanEnv : SmallScanEnv where
  base : wordWords, uVal : wordWords, rp : encKickRuntimeParams

private instance : WordEncoding SmallScanEnv := ⟨14, encSmallScanEnv⟩

private structure SmallScanState where
  idx : ℕ
  found : ℕ
  slot : ℕ
  val : ℕ
deriving DecidableEq, Repr

private word_enc_structure encSmallScanState : SmallScanState where
  idx : wordWords, found : wordWords, slot : wordWords, val : wordWords

private instance : WordEncoding SmallScanState := ⟨4, encSmallScanState⟩

private def smallScanStepGenProg (d : SmallScanEnv × SmallScanState) :
    Memory.Prog SmallScanState := do
  let env := d.1
  let st := d.2
  let res ← querySlotGenProg ⟨env.rp, env.base, st.idx, env.uVal⟩
  if st.found = 0 then
    match res with
    | some v => pure ⟨st.idx + 1, 1, st.idx, v⟩
    | none => pure ⟨st.idx + 1, 0, 0, 0⟩
  else
    pure ⟨st.idx + 1, st.found, st.slot, st.val⟩

private theorem memoryCost_smallScanStepGenProg_pos (d : SmallScanEnv × SmallScanState)
    (s : Memory.State) :
    1 ≤ memoryCost (smallScanStepGenProg d) s := by
  unfold smallScanStepGenProg
  dsimp only
  rw [memoryCost_bind']
  have h1 := one_le_memoryCost_querySlotGenProg ⟨d.1.rp, d.1.base, d.2.idx, d.1.uVal⟩ s
  omega

private def SmallScanStepSafe (w : ℕ) (d : SmallScanEnv × SmallScanState)
    (_ : Memory.State) : Prop :=
  KickEnvGen w d.1.rp d.1.base ∧ d.2.idx < d.1.rp.nMax ∧ Fits w d.1.rp.nMax

private theorem realizes_smallScanStepGen :
    Realizes .exact smallScanStepGenProg
      (WordEncoding.encode (α := SmallScanEnv × SmallScanState))
      (WordEncoding.encode (α := SmallScanState))
      SmallScanStepSafe
      (fun _ _ => 0) := by
  unfold smallScanStepGenProg
  realize [realizes_querySlotGen]
  all_goals obtain ⟨henv, hidx, hn_fit⟩ := h
  all_goals first
    | exact henv
    | exact hidx
    | exact fits_one_of_env henv
    | exact hn_fit.of_le (by omega)

private def smallScanIterGenProg : (SmallScanEnv × SmallScanState) × ℕ → Memory.Prog SmallScanState
  | ((env, st), len) => iterate smallScanStepGenProg env len st

private theorem realizes_smallScanIterGen :
    Realizes .exact smallScanIterGenProg
      (WordEncoding.encode (α := (SmallScanEnv × SmallScanState) × ℕ))
      (WordEncoding.encode (α := SmallScanState))
      (fun w ((env, st), len) s =>
        iterationSafe smallScanStepGenProg SmallScanStepSafe w env len st s)
      (fun _ _ => 0) :=
  Realizes.iterate₀ (WordEncoding.encode (α := SmallScanEnv))
    (WordEncoding.encode (α := SmallScanState)) realizes_smallScanStepGen
    memoryCost_smallScanStepGenProg_pos

/-- Input record for `smallOpGenProg` (`tag`: `0` = `query`, `1` = `insert`, `2` = `delete`). -/
structure SmallOpInput where
  /-- Base word address of the table. -/
  base : ℕ
  /-- Operation tag (`0` = `query`, `1` = `insert`, `2` = `delete`). -/
  tag : ℕ
  /-- Raw key `u.val`. -/
  uVal : ℕ
  /-- Value argument (`v` for `insert`, `0` otherwise). -/
  vVal : ℕ
  /-- Runtime layout parameters. -/
  rp : KickRuntimeParams

/-- Faithful 16-word encoding of `SmallOpInput`. -/
word_enc_structure encSmallOpInput : SmallOpInput where
  base : wordWords, tag : wordWords, uVal : wordWords, vVal : wordWords, rp : encKickRuntimeParams

instance : WordEncoding SmallOpInput := ⟨16, encSmallOpInput⟩

private structure SmallInsertArgs where
  base : ℕ
  len : ℕ
  uVal : ℕ
  vVal : ℕ
  found : ℕ
  slot : ℕ
  rp : KickRuntimeParams

private word_enc_structure encSmallInsertArgs : SmallInsertArgs where
  base : wordWords, len : wordWords, uVal : wordWords, vVal : wordWords,
  found : wordWords, slot : wordWords, rp : encKickRuntimeParams

private instance : WordEncoding SmallInsertArgs := ⟨18, encSmallInsertArgs⟩

private def smallInsertBranchGenProg (d : SmallInsertArgs) : Memory.Prog (Option ℕ) :=
  if d.found = 0 then do
    writePackedGenProg ((((d.base, d.rp.offQuot), (d.rp.quotBits, d.rp.w)), d.len), d.uVal)
    writePackedGenProg ((((d.base, d.rp.offVal), (d.rp.valBits, d.rp.w)), d.len), d.vVal)
    writePackedGenProg ((((d.base, d.rp.offOcc), (1, d.rp.w)), d.len), 1)
    Memory.write d.base (d.len + 1)
    pure none
  else do
    writePackedGenProg ((((d.base, d.rp.offVal), (d.rp.valBits, d.rp.w)), d.slot), d.vVal)
    pure none

private def SmallInsertBranchSafe (w' : ℕ) (d : SmallInsertArgs) (_ : Memory.State) : Prop :=
  KickEnvGen w' d.rp d.base ∧
    Fits w' d.rp.nMax ∧
    d.len ≤ d.rp.nMax ∧
    (d.found = 0 → d.len < d.rp.nMax) ∧
    (d.found ≠ 0 → d.slot < d.len)

private theorem realizes_smallInsertBranchGen :
    Realizes .exact smallInsertBranchGenProg
      (WordEncoding.encode (α := SmallInsertArgs))
      (WordEncoding.encode (α := Option ℕ))
      SmallInsertBranchSafe
      (fun _ _ => 0) := by
  unfold smallInsertBranchGenProg
  realize [realizes_writePackedGen]
  all_goals obtain ⟨henv, hn_fit, hlen_le, hins_lt, hfnd_lt⟩ := h
  · exact readPacked_quot_safe henv (hins_lt hc)
  · exact readPacked_val_safe henv (hins_lt hc)
  · exact fits_one_of_env henv
  · exact readPacked_occ_safe henv (hins_lt hc)
  · exact hn_fit.of_le (Nat.succ_le_of_lt (hins_lt hc))
  · exact readPacked_val_safe henv (lt_of_lt_of_le (hfnd_lt hc) hlen_le)

private structure SmallDeleteArgs where
  base : ℕ
  len : ℕ
  found : ℕ
  slot : ℕ
  rp : KickRuntimeParams

private word_enc_structure encSmallDeleteArgs : SmallDeleteArgs where
  base : wordWords, len : wordWords, found : wordWords, slot : wordWords, rp : encKickRuntimeParams

private instance : WordEncoding SmallDeleteArgs := ⟨16, encSmallDeleteArgs⟩

private def smallDeleteBranchGenProg (d : SmallDeleteArgs) : Memory.Prog (Option ℕ) :=
  if d.found = 0 then
    pure none
  else do
    let lastIdx ← pure (d.len - 1)
    let _ ← popUnindexedSlotGenProg ⟨d.rp, d.base, d.slot, lastIdx⟩
    Memory.write d.base lastIdx
    pure none

private def SmallDeleteBranchSafe (w : ℕ) (d : SmallDeleteArgs) (_ : Memory.State) : Prop :=
  KickEnvGen w d.rp d.base ∧
    Fits w d.rp.nMax ∧
    d.len ≤ d.rp.nMax ∧
    (d.found ≠ 0 → d.slot < d.len ∧ 1 ≤ d.len)

private theorem realizes_smallDeleteBranchGen :
    Realizes .exact smallDeleteBranchGenProg
      (WordEncoding.encode (α := SmallDeleteArgs))
      (WordEncoding.encode (α := Option ℕ))
      SmallDeleteBranchSafe
      (fun _ _ => 0) := by
  unfold smallDeleteBranchGenProg
  realize [realizes_popUnindexedSlotGen]
  all_goals obtain ⟨henv, hn_fit, hlen_le, hfnd_lt⟩ := h
  all_goals first
    | exact henv
    | (have ⟨hsl, h1l⟩ := hfnd_lt (by assumption)
       first
       | exact lt_of_lt_of_le hsl hlen_le
       | omega)

/-- Parameter-free `Memory.Prog` implementing `query` (`tag = 0`), `insert` (`tag = 1`, overwriting
in place when found or appending at `len` when absent), and `delete` (`tag = 2`, swap-compacting via
`popUnindexedSlotGenProg`). -/
def smallOpGenProg (d : SmallOpInput) : Memory.Prog (Option ℕ) := do
  let len ← Memory.read d.base
  let scan ← smallScanIterGenProg ((⟨d.base, d.uVal, d.rp⟩, ⟨0, 0, 0, 0⟩), len)
  if d.tag = 0 then
    if scan.found = 0 then
      pure none
    else
      pure (some scan.val)
  else if d.tag = 1 then
    smallInsertBranchGenProg ⟨d.base, len, d.uVal, d.vVal, scan.found, scan.slot, d.rp⟩
  else
    smallDeleteBranchGenProg ⟨d.base, len, scan.found, scan.slot, d.rp⟩

/-- Construct a `SmallOpInput` for `o : Dynamic.Op U` at `base` with parameters `p`. Uses the same
`0`/`1`/`2` (`query`/`insert`/`delete`) tag convention as `SuccinctWhp.encodeOpWhp`, without
importing `SuccinctWhp`'s tuple encoding or hash-family stack. -/
@[expose] def mkSmallOpInput {U : ℕ} (base : ℕ) (p : KickTreeParams) (o : Dynamic.Op U) :
    SmallOpInput :=
  { base := base
    tag := match o with
      | .query _ => 0
      | .insert _ _ => 1
      | .delete _ => 2
    uVal := match o with
      | .query u => u.val
      | .insert u _ => u.val
      | .delete u => u.val
    vVal := match o with
      | .query _ => 0
      | .insert _ v => v
      | .delete _ => 0
    rp := mkKickRuntimeParams p }

/-- Safety domain for `smallOpGenProg`. -/
def SmallOpSafe (w : ℕ) (d : SmallOpInput) (s : Memory.State) : Prop :=
  let len := s.mem d.base
  let scan := (Memory.spec 0).clientResult s
    (smallScanIterGenProg ((⟨d.base, d.uVal, d.rp⟩, ⟨0, 0, 0, 0⟩), len))
  KickEnvGen w d.rp d.base ∧
    Fits w d.rp.nMax ∧
    len ≤ d.rp.nMax ∧
    iterationSafe smallScanStepGenProg SmallScanStepSafe w
      ⟨d.base, d.uVal, d.rp⟩ len ⟨0, 0, 0, 0⟩ s ∧
    (d.tag = 1 → scan.found = 0 → len < d.rp.nMax) ∧
    (scan.found ≠ 0 → scan.slot < len ∧ 1 ≤ len)

/-- Uniform `Realizes .exact` (`¬ReadsWidth`, zero auxiliary work) certificate for
`smallOpGenProg`. Combined with `smallOpProg_spec`'s `6 * nMax + 48` memory-cost bound, every
dictionary operation executes in `O(nMax + 1)` deterministic Word-RAM instructions with failure
probability `0`. -/
theorem realizes_smallOpGen :
    Realizes .exact smallOpGenProg
      (WordEncoding.encode (α := SmallOpInput))
      (WordEncoding.encode (α := Option ℕ))
      SmallOpSafe
      (fun _ _ => 0) := by
  unfold smallOpGenProg
  realize [realizes_smallScanIterGen, realizes_smallInsertBranchGen, realizes_smallDeleteBranchGen]
  all_goals obtain ⟨henv, hn_fit, hlen_le, hiter, hins_lt, hfnd_lt⟩ := h
  all_goals first
    | exact hiter
    | exact fits_one_of_env henv
    | exact ⟨henv, hn_fit, hlen_le, hfnd_lt⟩
    | exact ⟨henv, hn_fit, hlen_le, hins_lt (by assumption), fun hne => (hfnd_lt hne).1⟩

private theorem ico_subset_totalSpace {base off len tot : ℕ} (hle : off + len ≤ tot) :
    Set.Ico (base + off) (base + off + len) ⊆ Set.Ico base (base + tot) :=
  fun _ ⟨ha1, ha2⟩ => ⟨by omega, by omega⟩

private theorem framedTriple_writePacked {w base offset N k idx val : ℕ} {S : Set ℕ}
    {s : Memory.State} (hw : 0 < w) (hkw : k ≤ w) (hidx : idx < N) (hwf : Memory.WellFormed w s)
    (ha : base + offset + packedWords N k w ≤ s.frontier)
    (hsub : Set.Ico (base + offset) (base + offset + packedWords N k w) ⊆ S) :
    Memory.FramedTriple w s
      (writePackedGenProg ((((base, offset), (k, w)), idx), val)) 4 S
      fun r t => r = () ∧ t = ⟨writePacked (base + offset) k w s.mem idx val, s.frontier⟩ :=
  (framedTriple_iff_realization.mpr ⟨validHistory_writePackedProg hw hkw hidx hwf ha,
    (memoryCost_writePackedProg base offset k w idx val s).le,
    ⟨le_rfl, fun a _ haS =>
      writePacked_outside hw s.mem hidx val (by simpa [Set.mem_Ico] using haS)⟩,
    rfl, clientState_writePackedProg base offset k w idx val s⟩).frame_mono hsub

private theorem smallScanIter_spec {U V w k nMax base : ℕ} {dict : Dictionary.State U}
    (u : Fin U) {s : Memory.State}
    (henv : KickEnv (smallParams U V w k nMax) w base) (hn_fit : Fits w nMax)
    (ha : base + totalSpace (smallParams U V w k nMax) ≤ s.frontier)
    (hrep : SmallDictRep U V w k nMax base dict s.mem) :
    let p := smallParams U V w k nMax
    let env : SmallScanEnv := ⟨base, u.val, mkKickRuntimeParams p⟩
    let len := s.mem base
    iterationSafe smallScanStepGenProg SmallScanStepSafe w env len ⟨0, 0, 0, 0⟩ s ∧
      Memory.FramedTriple w s (smallScanIterGenProg ((env, ⟨0, 0, 0, 0⟩), len))
        (6 * len) ∅ fun scan t =>
          t = s ∧
            ((scan.found = 0 ∧ dict u = none) ∨
              (scan.found = 1 ∧ scan.slot < len ∧
                quotAt base p s.mem scan.slot = u.val ∧
                valAt base p s.mem scan.slot = scan.val ∧
                dict u = some scan.val)) := by
  set p := smallParams U V w k nMax
  set env : SmallScanEnv := ⟨base, u.val, mkKickRuntimeParams p⟩
  set len := s.mem base
  have hw : 0 < w := henv.2.1
  have hlen_le : len ≤ nMax := hrep.len_le
  let inv (i : ℕ) (st : SmallScanState) (t : Memory.State) : Prop :=
    t = s ∧
      st.idx = i ∧
      ((st.found = 0 ∧ ∀ j < i, quotAt base p s.mem j ≠ u.val) ∨
        (st.found = 1 ∧ st.slot < i ∧
          quotAt base p s.mem st.slot = u.val ∧
          valAt base p s.mem st.slot = st.val))
  refine Memory.FramedTriple.iterate (w := w) (s := s) (c := 6) (S := ∅)
    (body := smallScanStepGenProg) (safe := SmallScanStepSafe) (d := env) (n := len)
    (a₀ := ⟨0, 0, 0, 0⟩) inv
    ⟨rfl, rfl, Or.inl ⟨rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩⟩
    (fun i hi st t ⟨ht, hidx, hcases⟩ _ => by
      subst t
      have hi_lt : st.idx < nMax := by omega
      have hq_spec := querySlotProg_spec p (base := base) (slot := st.idx) (q := u.val) hi_lt s
      have hq_ft := Memory.FramedTriple.of_readOnly
        (validHistory_querySlotProg (w := w) p rfl hw hi_lt ha) hq_spec.1 hq_spec.2
        (memoryCost_querySlotProg_le p base st.idx u.val s)
      refine ⟨⟨⟨p, rfl, henv⟩, hi_lt, hn_fit⟩, ?_⟩
      unfold smallScanStepGenProg
      dsimp only [env]
      refine Memory.FramedTriple.call_eq (c₂ := 0) hq_ft subset_rfl ?_
      rcases hcases with ⟨hf0, hnone⟩ | ⟨hf1, hsl, hq_eq, hv_eq⟩
      · have hocc1 : occAt base p s.mem st.idx = 1 := hrep.occ_one st.idx (by omega)
        rw [ite_eq_left hf0, ite_eq_right (by omega : occAt base p s.mem st.idx ≠ 0)]
        by_cases hhit : quotAt base p s.mem st.idx = u.val
        · rw [ite_eq_left hhit]
          exact Memory.FramedTriple.pure
            ⟨rfl, hidx ▸ rfl, Or.inr ⟨rfl, Nat.lt_succ_of_le (le_of_eq hidx), hhit, rfl⟩⟩
        · rw [ite_eq_right hhit]
          refine Memory.FramedTriple.pure ⟨rfl, hidx ▸ rfl, Or.inl ⟨rfl, fun j hj => ?_⟩⟩
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj_lt | rfl
          · exact hnone j hj_lt
          · simpa [hidx] using hhit
      · rw [ite_eq_right (by omega : st.found ≠ 0)]
        exact Memory.FramedTriple.pure
          ⟨rfl, hidx ▸ rfl, Or.inr ⟨hf1, Nat.lt_succ_of_lt hsl, hq_eq, hv_eq⟩⟩)
    (fun scan t ⟨ht, _, hcases⟩ _ => by
      refine ⟨ht, ?_⟩
      rcases hcases with ⟨hf0, hnone⟩ | ⟨hf1, hsl, hq_eq, hv_eq⟩
      · refine Or.inl ⟨hf0, ?_⟩
        cases hdu : dict u with
        | none => rfl
        | some v =>
          obtain ⟨j, hj, hqj, _⟩ := (hrep.lookup_iff u v).mp hdu
          exact absurd hqj (hnone j hj)
      · exact Or.inr ⟨hf1, hsl, hq_eq, hv_eq, (hrep.lookup_iff u _).mpr ⟨_, hsl, hq_eq, hv_eq⟩⟩)

private theorem SmallDictRep.len_lt_of_valid_insert_none {U V w k nMax base : ℕ}
    {dict : Dictionary.State U} {m : ℕ → ℕ} {u : Fin U} {v : ℕ}
    (hrep : SmallDictRep U V w k nMax base dict m)
    (hval : (Dynamic.spec U V nMax).valid dict (.insert u v)) (hdu : dict u = none) :
    m base < nMax := by
  rcases hval.1 with hcard | hsome
  · exact hrep.len_eq_card_dom.trans_lt hcard
  · rw [hdu] at hsome
    simp at hsome

private theorem smallInsertBranch_spec {U V w k nMax base : ℕ} {dict : Dictionary.State U}
    {u : Fin U} {v : ℕ} {scan : SmallScanState} {s : Memory.State}
    (henv : KickEnv (smallParams U V w k nMax) w base) (hn_fit : Fits w nMax)
    (hwf : Memory.WellFormed w s)
    (ha : base + totalSpace (smallParams U V w k nMax) ≤ s.frontier)
    (hrep : SmallDictRep U V w k nMax base dict s.mem)
    (hval : (Dynamic.spec U V nMax).valid dict (.insert u v))
    (hscan : (scan.found = 0 ∧ dict u = none) ∨
      (scan.found = 1 ∧ scan.slot < s.mem base ∧
        quotAt base (smallParams U V w k nMax) s.mem scan.slot = u.val)) :
    let p := smallParams U V w k nMax
    Memory.FramedTriple w s
      (smallInsertBranchGenProg
        ⟨base, s.mem base, u.val, v, scan.found, scan.slot, mkKickRuntimeParams p⟩)
      13 (Set.Ico base (base + totalSpace p)) fun res s' =>
        s'.frontier = s.frontier ∧
          SmallDictRep U V w k nMax base (Function.update dict u (some v)) s'.mem ∧
          res = none := by
  set p := smallParams U V w k nMax
  set len := s.mem base
  have hw : 0 < w := henv.2.1
  have hv_lt : v < V := hval.2
  obtain ⟨hQ, hV, _, hO⟩ := array_ends_le_frontier p ha
  have hv_bits : v < 2 ^ valBits V := hv_lt.trans_le (Nat.le_pow_clog Nat.one_lt_two V)
  unfold smallInsertBranchGenProg
  dsimp only [mkKickRuntimeParams]
  rcases hscan with ⟨hf0, hdu⟩ | ⟨hf1, hsl, hq_sl⟩
  · rw [ite_eq_left hf0]
    have hpos : 1 < totalSpace p := one_lt_totalSpace_smallParams U V w k nMax
    have hlt : len < nMax := hrep.len_lt_of_valid_insert_none hval hdu
    have hlt_occ : len < occLen p := slot_lt_occLen hlt
    have h1 := framedTriple_writePacked (s := s) (S := Set.Ico base (base + totalSpace p))
      (base := base) (offset := offQuot p) (N := p.nMax) (k := quotBits p) (idx := len)
      (val := u.val) hw henv.2.2.1 hlt hwf hQ (ico_subset_totalSpace (quot_end_le_totalSpace p))
    let s1 : Memory.State := ⟨writeQuotMem base p s.mem len u.val, s.frontier⟩
    have hwf1 : Memory.WellFormed w s1 :=
      ⟨hwf.frontier_fits, writePacked_lt_two_pow hw henv.2.2.1 hwf.mem_fits len u.val⟩
    have h2 := framedTriple_writePacked (s := s1) (S := Set.Ico base (base + totalSpace p))
      (base := base) (offset := offVal p) (N := p.nMax) (k := valBits p.V) (idx := len) (val := v)
      hw henv.2.2.2.1 hlt hwf1 hV (ico_subset_totalSpace (val_end_le_totalSpace p))
    let s2 : Memory.State := ⟨writeValMem base p s1.mem len v, s.frontier⟩
    have hwf2 : Memory.WellFormed w s2 :=
      ⟨hwf.frontier_fits, writePacked_lt_two_pow hw henv.2.2.2.1 hwf1.mem_fits len v⟩
    have h3 := framedTriple_writePacked (s := s2) (S := Set.Ico base (base + totalSpace p))
      (base := base) (offset := offOcc p) (N := occLen p) (k := 1) (idx := len) (val := 1)
      hw hw hlt_occ hwf2 hO (ico_subset_totalSpace (occ_end_le_totalSpace p))
    let s3 : Memory.State := ⟨writeOccMem base p s2.mem len 1, s.frontier⟩
    have hfit_len1 : Fits w (len + 1) := hn_fit.of_le (by omega)
    framed_triple
    dsimp only
    have hu_bits : u.val < 2 ^ quotBits p := u.isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two U)
    have heQ := writeQuotMem_effects (base := base) p hw s.mem hlt hu_bits
    have heV := writeValMem_effects (base := base) p hw s1.mem hlt hv_bits
    have heO := writeOccMem_effects (base := base) p hw s2.mem hlt_occ (by decide : 1 < 2 ^ 1)
    obtain ⟨hq4, hv4, ho4⟩ := arrays_update_base (U := U) (V := V) (k := k) (nMax := nMax)
      (base := base) hw s3.mem (len + 1)
    exact ⟨rfl, hrep.append hdu hlt hv_lt (Function.update_self _ _ _)
      (hq4.trans (heO.1.trans (heV.1.trans heQ.1)))
      (hv4.trans (heO.2.1.trans (heV.2.1.trans (by rw [heQ.2.1]))))
      (ho4.trans (heO.2.2.1.trans (by rw [heV.2.2.1, heQ.2.2.1]))), rfl⟩
  · rw [ite_eq_right (by omega : scan.found ≠ 0)]
    have hsl_n : scan.slot < nMax := lt_of_lt_of_le hsl hrep.len_le
    have hft := framedTriple_writePacked (s := s) (S := Set.Ico base (base + totalSpace p))
      (base := base) (offset := offVal p) (N := p.nMax) (k := valBits p.V) (idx := scan.slot)
      (val := v) hw henv.2.2.2.1 hsl_n hwf hV (ico_subset_totalSpace (val_end_le_totalSpace p))
    framed_triple
    dsimp only
    have heV := writeValMem_effects (base := base) p hw s.mem hsl_n hv_bits
    have hm1_base : writeValMem base p s.mem scan.slot v base = len :=
      heV.2.2.2.2.2 base (by
        unfold offVal offQuot
        dsimp only [p, smallParams, mkKickTreeParams]
        omega)
    exact ⟨rfl, hrep.overwrite hsl hq_sl hv_lt hm1_base heV.1 heV.2.1 heV.2.2.1, rfl⟩

private theorem smallDeleteBranch_spec {U V w k nMax base : ℕ} {dict : Dictionary.State U}
    {u : Fin U} {scan : SmallScanState} {s : Memory.State}
    (henv : KickEnv (smallParams U V w k nMax) w base) (hn_fit : Fits w nMax)
    (hwf : Memory.WellFormed w s)
    (ha : base + totalSpace (smallParams U V w k nMax) ≤ s.frontier)
    (hrep : SmallDictRep U V w k nMax base dict s.mem)
    (hscan : (scan.found = 0 ∧ dict u = none) ∨
      (scan.found = 1 ∧ scan.slot < s.mem base ∧
        quotAt base (smallParams U V w k nMax) s.mem scan.slot = u.val)) :
    let p := smallParams U V w k nMax
    Memory.FramedTriple w s
      (smallDeleteBranchGenProg ⟨base, s.mem base, scan.found, scan.slot, mkKickRuntimeParams p⟩)
      47 (Set.Ico base (base + totalSpace p)) fun res s' =>
        s'.frontier = s.frontier ∧
          SmallDictRep U V w k nMax base (Function.update dict u none) s'.mem ∧
          res = none := by
  set p := smallParams U V w k nMax
  have hw : 0 < w := henv.2.1
  unfold smallDeleteBranchGenProg
  dsimp only
  rcases hscan with ⟨hf0, hdu⟩ | ⟨hf1, hsl, hq_sl⟩
  · rw [ite_eq_left hf0]
    have hupd_eq : Function.update dict u none = dict := by
      funext x
      by_cases hxu : x = u
      · subst hxu
        rw [Function.update_self, hdu]
      · exact Function.update_of_ne hxu _ _
    exact Memory.FramedTriple.pure ⟨rfl, hupd_eq.symm ▸ hrep, rfl⟩
  · rw [ite_eq_right (by omega : scan.found ≠ 0), pure_bind]
    set len := s.mem base
    have hpos : 1 < totalSpace p := one_lt_totalSpace_smallParams U V w k nMax
    have hlen_le : len ≤ nMax := hrep.len_le
    have hsl_n : scan.slot < nMax := lt_of_lt_of_le hsl hlen_le
    have hlast_lt : len - 1 < len := by omega
    have hlast_n : len - 1 < nMax := lt_of_lt_of_le hlast_lt hlen_le
    obtain ⟨_, hfr_pop, hout_pop, hq_pop, hv_pop, _, ho_pop, _⟩ :=
      popUnindexedSlotProg_spec p hw (base := base) hsl_n hlast_n s
    have hpop_ft := Memory.FramedTriple.of_realization (S := Set.Ico base (base + totalSpace p))
      (validHistory_popUnindexedSlotProg p henv hsl_n hlast_n hwf ha) hfr_pop
      (fun a hne => by_contra fun haS => hne (hout_pop a (by
        simp only [Set.mem_Ico] at haS
        have : p.hSpace = 1 := rfl
        omega)))
    rw [memoryCost_popUnindexedSlotProg] at hpop_ft
    set sPop := (Memory.spec 0).clientState s (popUnindexedSlotProg p base scan.slot (len - 1))
    have hbase_lt : base < sPop.frontier := by
      rw [hfr_pop]
      omega
    have hfit_last : Fits w (len - 1) := hn_fit.of_le (by omega)
    framed_triple
    dsimp only
    obtain ⟨hqf, hvf, hof⟩ := arrays_update_base (U := U) (V := V) (k := k) (nMax := nMax)
      (base := base) hw sPop.mem (len - 1)
    exact ⟨hfr_pop, hrep.swapDelete hsl hq_sl (Function.update_self _ _ _)
      (hqf.trans hq_pop) (hvf.trans hv_pop) (hof.trans ho_pop), rfl⟩

/-- End-to-end `Memory.FramedTriple` specification for `smallOpGenProg` across `query`, `insert`,
and `delete`: proves `SmallOpSafe` (for `realizes_smallOpGen`), admissibility, memory framing on
`Set.Ico base (base + totalSpace (smallParams ...))`, frontier preservation, `SmallDictRep`
preservation, exact return values, and the `6 * nMax + 48` memory-cost bound. -/
theorem smallOpProg_spec {U V w k nMax base : ℕ} {dict : Dictionary.State U} (o : Dynamic.Op U)
    {s : Memory.State} (hn : nMax < 2 ^ w) (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w)
    (hwf : Memory.WellFormed w s)
    (ha : base + totalSpace (smallParams U V w k nMax) ≤ s.frontier)
    (hrep : SmallDictRep U V w k nMax base dict s.mem)
    (hval : (Dynamic.spec U V nMax).valid dict o) :
    let p := smallParams U V w k nMax
    let d := mkSmallOpInput base p o
    SmallOpSafe w d s ∧
      Memory.FramedTriple w s (smallOpGenProg d) (6 * nMax + 48)
        (Set.Ico base (base + totalSpace p)) fun res s' =>
          s'.frontier = s.frontier ∧
            SmallDictRep U V w k nMax base (Dynamic.step dict o).1 s'.mem ∧
            match o with
            | .query u => res = dict u
            | .insert _ _ => res = none
            | .delete _ => res = none := by
  set p := smallParams U V w k nMax
  have hpos : 1 < totalSpace p := one_lt_totalSpace_smallParams U V w k nMax
  have henv : KickEnv p w base := kickEnv_smallParams hn hU hV (hwf.frontier_fits.of_le ha)
  have hlen_le : s.mem base ≤ nMax := hrep.len_le
  have hbase_lt : base < s.frontier := by omega
  let key : Fin U := match (generalizing := false) o with
    | .query u => u
    | .insert u _ => u
    | .delete u => u
  obtain ⟨hsafe_sc, hft_sc⟩ := smallScanIter_spec key henv hn ha hrep
  have hsc_post := (framedTriple_iff_realization.mp hft_sc).2.2.2.2
  have huVal_eq : (mkSmallOpInput base p o).uVal = key.val := by cases o <;> rfl
  have hsafe_op : SmallOpSafe w (mkSmallOpInput base p o) s := by
    refine ⟨⟨p, rfl, henv⟩, hn, hlen_le, ?_, ?_, ?_⟩
    · rw [huVal_eq]
      exact hsafe_sc
    · intro htag hf0
      cases o with
      | query _ =>
        dsimp only [mkSmallOpInput] at htag
        omega
      | delete _ =>
        dsimp only [mkSmallOpInput] at htag
        omega
      | insert u v =>
        dsimp only [mkSmallOpInput, key, p, smallParams, mkKickTreeParams,
          mkKickRuntimeParams] at hf0 hsc_post ⊢
        rcases hsc_post with ⟨_, hdu⟩ | ⟨hf1, _⟩
        · exact hrep.len_lt_of_valid_insert_none hval hdu
        · omega
    · intro hne
      rw [huVal_eq] at hne ⊢
      rcases hsc_post with ⟨hf0, _⟩ | ⟨_, hsl, _⟩
      · exact absurd hf0 hne
      · exact ⟨hsl, Nat.lt_of_le_of_lt (Nat.zero_le _) hsl⟩
  refine ⟨hsafe_op, ?_⟩
  unfold smallOpGenProg
  refine Memory.FramedTriple.mono (c := (6 * s.mem base + 47) + 1) ?_ (by omega) (fun _ _ => id)
  refine Memory.FramedTriple.read_bind hbase_lt ?_
  rw [huVal_eq]
  refine Memory.FramedTriple.call hft_sc (Set.empty_subset _) fun scan t ⟨ht, hscan⟩ _ => ?_
  subst t
  have hscan' : (scan.found = 0 ∧ dict key = none) ∨
      (scan.found = 1 ∧ scan.slot < s.mem base ∧ quotAt base p s.mem scan.slot = key.val) :=
    hscan.imp id fun ⟨hf1, hsl, hq_sl, _⟩ => ⟨hf1, hsl, hq_sl⟩
  cases o with
  | query u =>
    simp only [mkSmallOpInput, key, ↓reduceIte] at hscan ⊢
    rcases hscan with ⟨hf0, hdu⟩ | ⟨hf1, _, _, _, hdu⟩
    · rw [ite_eq_left hf0]
      exact Memory.FramedTriple.pure ⟨rfl, hrep, hdu.symm⟩
    · rw [ite_eq_right (by omega : scan.found ≠ 0)]
      exact Memory.FramedTriple.pure ⟨rfl, hrep, hdu.symm⟩
  | insert u v =>
    simp only [mkSmallOpInput, key, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] at hscan' ⊢
    exact (smallInsertBranch_spec henv hn hwf ha hrep hval hscan').mono (by omega) (fun _ _ => id)
  | delete u =>
    simp only [mkSmallOpInput, key, show (2 : ℕ) ≠ 0 by decide,
      show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] at hscan' ⊢
    exact smallDeleteBranch_spec henv hn hwf ha hrep hscan'

end Cslib.DataStructure.Dictionary.WordRAM.KickTree
