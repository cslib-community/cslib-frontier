/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.InnerStorageTable

/-!
# Boundary and Regression Witnesses for `InnerStorageTable` and `InnerStorageWait`

Verifies via plain `public import` that:
* `swarFindEq` isolates the least matching lane under duplicate lanes (`[0, q, q]` returns `(1, 1)`
  with `1 < 3`, never overflowing to out-of-range index `3 = m`), and `SwarFindEqPre` enforces
  `m ≤ 2 ^ (fpBits + 2)`;
* `InnerReplacePre` rejects duplicate replacement keys (`kNew ∈ dom.erase kOld`) and out-of-width
  payloads (`qNew ≥ 2 ^ quotBits` or `vNew ≥ 2 ^ valBits`), while admitting fresh keys and same-key
  replacements;
* `InnerOverwritePre` and `InnerWriteSlotPre` reject out-of-width payloads and overlapping
  metadata/payload slices while admitting valid in-domain updates;
* `WaitPushPre` rejects duplicate keys already in `wl.dom` while admitting fresh keys.
-/

public section

namespace CslibFrontierTests.DataStructure.WordRAM.SubconstantInnerStorage

open Cslib.WordRAM Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.InnerStorageWait
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.InnerStorageTable

private abbrev sampleTabEnv : InnerTableEnv where
  w := 64
  streamBase := 0
  metaBitOff := 12
  payloadBitOff := 0
  cap := 3
  idBits := 2
  quotBits := 2
  valBits := 2

private abbrev sampleTbl : StorageTable 2 3 3 3 where
  tableMeta :=
    { slots := ![none, some 1, some 2]
      inj_slots := by
        intro i j k hi hj
        fin_cases i <;> fin_cases j <;> first | rfl | exact absurd (hi.trans hj.symm) (by decide) }
  payload := ![(0, 0), (1, 1), (2, 2)]

private theorem sampleTab_rep :
    InnerTableRep sampleTabEnv 3 3 sampleTbl (fun a => if a = 0 then 2640 + 50855936 else 0) :=
  { metaRep :=
      { cap_le_pow := by decide
        id_le_w := by decide
        two_cap_le_w := by decide
        lane_eq := fun i => by fin_cases i <;> decide }
    quot_lt_pow := by decide
    val_lt_pow := by decide
    quotBits_le_w := by decide
    valBits_le_w := by decide
    disjoint_meta_payload := Or.inr (by decide)
    quot_eq := fun i hi => by
      fin_cases i
      · exact absurd hi (by decide)
      · decide
      · decide
    val_eq := fun i hi => by
      fin_cases i
      · exact absurd hi (by decide)
      · decide
      · decide }

private abbrev sampleWaitEnv : WaitListEnv where
  w := 64
  streamBase := 0
  waitBitOff := 0
  cap := 3
  cntBits := 2
  idCurBits := 2
  idPrevBits := 2

private abbrev sampleWl : WaitingList 2 2 3 where
  entries := [(0, 2), (1, 1)]
  len_le := by decide
  nodup_fst := by decide

private theorem sampleWait_rep :
    WaitingListRep sampleWaitEnv sampleWl (fun a => if a = 0 then 2 + 516 + 6291456 else 0) :=
  { cap_lt_pow_cnt := by decide
    idPrev_pos := by decide
    cntBits_le_w := by decide
    two_cap_keys_le_w := by decide
    cap_vals_le_w := by decide
    cnt_eq := by decide
    keys_lt := by decide
    vals_lt := by decide
    key_lane_eq := fun j hj => by
      change j < 2 at hj
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> decide +revert
    val_lane_eq := fun j hj => by
      change j < 2 at hj
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> decide +revert }

private theorem dup_word_lanes {fpBits q : ℕ} (hq : q < 2 ^ fpBits) :
    let W := fpBits + 2
    let word := q * 2 ^ W + q * 2 ^ (2 * W)
    word < 2 ^ (3 * W) ∧
    laneGet W word 0 = 0 ∧ laneGet W word 1 = q ∧ laneGet W word 2 = q := by
  intro W word
  set B := 2 ^ W
  have hB_eq : B = 2 ^ fpBits * 4 := Nat.pow_add 2 fpBits 2
  have hB_pos : 0 < B := Nat.two_pow_pos W
  have hqB : q < B := by omega
  have h2W : 2 ^ (2 * W) = B * B := by rw [Nat.two_mul, Nat.pow_add]
  have h3W : 2 ^ (3 * W) = B * B * B := by
    rw [show 3 * W = W + W + W by omega, Nat.pow_add, Nat.pow_add]
  have hword_eq : word = q * B + q * (B * B) := by rw [← h2W]
  have hlt : word < 2 ^ (3 * W) := by
    rw [hword_eq, h3W]
    have h1 : q * B + q * (B * B) < B * B + q * (B * B) :=
      Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right hqB hB_pos) _
    have h2 : B * B + q * (B * B) = (q + 1) * (B * B) := by
      rw [Nat.add_comm, Nat.add_one_mul]
    have h3 : (q + 1) * (B * B) ≤ B * (B * B) := Nat.mul_le_mul_right _ hqB
    have h4 : B * (B * B) = B * B * B := (Nat.mul_assoc B B B).symm
    omega
  have hl0 : laneGet W word 0 = 0 := by
    rw [laneGet_eq_div_mod, Nat.zero_mul, Nat.pow_zero, Nat.div_one, hword_eq,
      show q * B + q * (B * B) = (q + q * B) * B by rw [Nat.add_mul, Nat.mul_assoc]]
    exact Nat.mul_mod_left _ _
  have hl1 : laneGet W word 1 = q := by
    rw [laneGet_eq_div_mod, Nat.one_mul, hword_eq,
      show q * B + q * (B * B) = B * (q + q * B) by rw [Nat.mul_add, Nat.mul_comm B q,
        Nat.mul_left_comm B q B],
      Nat.mul_div_cancel_left _ hB_pos, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hqB]
  have hl2 : laneGet W word 2 = q := by
    rw [laneGet_eq_div_mod, h2W, hword_eq,
      Nat.add_mul_div_right _ _ (Nat.mul_pos hB_pos hB_pos),
      Nat.div_eq_of_lt (Nat.mul_lt_mul_of_pos_right hqB hB_pos), Nat.zero_add,
      Nat.mod_eq_of_lt hqB]
  exact ⟨hlt, hl0, hl1, hl2⟩

/-- General duplicate-lane regression check: for every fingerprint width `fpBits`, word width
`w ≥ 6 * (fpBits + 2)`, and nonzero query `0 < q < 2 ^ fpBits`, the 3-lane duplicate word
`[0, q, q]` satisfies `SwarFindEqPre` and evaluates via `swarFindEq` to the least matching lane
`(1, 1)` (`1 < 3`), while over-capacity `m > 2 ^ (fpBits + 2)` is rejected by `SwarFindEqPre`. -/
theorem test_swarFindEq_duplicate_lanes_lowest_match
    {fpBits w q : ℕ} (s : Memory.State) (hw : 6 * (fpBits + 2) ≤ w)
    (hq_pos : 0 < q) (hq : q < 2 ^ fpBits) :
    let W := fpBits + 2
    let word := q * 2 ^ W + q * 2 ^ (2 * W)
    SwarFindEqPre w ⟨fpBits, 3, q, word⟩ s ∧
      swarFindEq fpBits 3 q word = (1, 1) ∧
      (swarFindEq fpBits 3 q word).2 < 3 ∧
      ¬ SwarFindEqPre 64 ⟨0, 5, 0, 0⟩ s := by
  intro W word
  obtain ⟨hword_lt, hl0, hl1, hl2⟩ := dup_word_lanes hq
  have h3_le : 3 ≤ 2 ^ W := by
    have := Nat.two_pow_pos fpBits
    rw [show W = fpBits + 2 from rfl, Nat.pow_add]
    omega
  have hlanes : ∀ j < 3, laneGet W word j < 2 ^ fpBits := fun j hj => by
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · rw [hl0]; exact Nat.two_pow_pos fpBits
    · rw [hl1]; exact hq
    · rw [hl2]; exact hq
  have hpre : SwarFindEqPre w ⟨fpBits, 3, q, word⟩ s :=
    ⟨h3_le, by simpa only [Nat.reduceMul] using hw, hq, hword_lt, hlanes⟩
  have hfind : swarFindEq fpBits 3 q word = (1, 1) :=
    (swarFindEq_min_spec h3_le hq hword_lt hlanes).1 1 (by decide) hl1 fun j hj => by
      have hj0 : j = 0 := by omega
      subst hj0
      rw [hl0]
      exact hq_pos.ne
  have hoob : ¬ SwarFindEqPre 64 ⟨0, 5, 0, 0⟩ s := fun h => absurd h.1 (by decide)
  exact ⟨hpre, hfind, by rw [hfind]; decide, hoob⟩

private theorem sampleTab_not_replace_dup :
    ¬ InnerReplacePre 64 (sampleTabEnv, ⟨1, 2, 0, 0⟩)
      ⟨fun a => if a = 0 then 2640 + 50855936 else 0, 3⟩ := by
  rintro ⟨_, _, _, tbl', _, _, _, _, _, hne, hrep', -, -, -, -⟩
  have hl2 : laneGet 6 (readBitsAt 0 12 18 64
      (fun a => if a = 0 then 2640 + 50855936 else 0)) 2 = 3 := by decide
  have hm2 := hrep'.metaRep.lane_eq ⟨2, by decide⟩
  change laneGet 6 (readBitsAt 0 12 18 64
      (fun a => if a = 0 then 2640 + 50855936 else 0)) 2 = _ at hm2
  rw [hl2] at hm2
  have hslot2 : tbl'.tableMeta.slots ⟨2, by decide⟩ = some ⟨2, by decide⟩ := by
    cases hs : tbl'.tableMeta.slots ⟨2, by decide⟩ with
    | none => rw [hs] at hm2; dsimp only [Option.elim] at hm2; omega
    | some k =>
      rw [hs] at hm2; dsimp only [Option.elim] at hm2
      exact congrArg some (Fin.ext (by change k.val = 2; omega))
  have hmem2 : (⟨2, by decide⟩ : Fin (2 ^ 2)) ∈ tbl'.tableMeta.dom.erase ⟨1, by decide⟩ :=
    Finset.mem_erase.mpr ⟨by decide, (tbl'.tableMeta.mem_dom_iff _).mpr ⟨⟨2, by decide⟩, hslot2⟩⟩
  exact hne (by decide) (by decide) hmem2

/-- Boundary and negative witnesses for `InnerStorageTable`: `InnerReplacePre`,
`InnerOverwritePre`, and `InnerWriteSlotPre` admit valid fresh/in-range operations while rejecting
duplicate replacement keys, out-of-width `(q, v)` payloads, and overlapping metadata/payload
slices; on a duplicate-key `metaWord` (`lanes = [0, 3, 3]`), `swarFindEq` returns in-bounds
`(1, 1)`. -/
theorem test_innerTable_preconditions_and_swar_bounds :
    let eTab : InnerTableEnv := ⟨64, 0, 12, 0, 3, 2, 2, 2⟩
    let sTab : Memory.State := ⟨fun a => if a = 0 then 2640 + 50855936 else 0, 3⟩
    InnerOverwritePre 64 (eTab, (2, (1, 2))) sTab ∧
    InnerReplacePre 64 (eTab, ⟨1, 3, 1, 2⟩) sTab ∧
    InnerReplacePre 64 (eTab, ⟨1, 1, 0, 2⟩) sTab ∧
    InnerWriteSlotPre 64 (eTab, ⟨0, 3, 2, 1⟩) sTab ∧
    ¬ InnerReplacePre 64 (eTab, ⟨1, 2, 0, 0⟩) sTab ∧
    ¬ InnerReplacePre 64 (eTab, ⟨1, 3, 4, 0⟩) sTab ∧
    ¬ InnerOverwritePre 64 (eTab, (2, (4, 0))) sTab ∧
    ¬ InnerOverwritePre 64 (eTab, (2, (0, 4))) sTab ∧
    ¬ InnerWriteSlotPre 64 (eTab, ⟨0, 3, 4, 0⟩) sTab ∧
    ¬ InnerWriteSlotPre 64 ({ eTab with payloadBitOff := 10 }, ⟨0, 3, 0, 0⟩) sTab ∧
    swarFindEq 4 3 3 (3 * 2 ^ 6 + 3 * 2 ^ 12) = (1, 1) := by
  intro eTab sTab
  have hrep := sampleTab_rep
  have hfresh : ∀ (h1 : 1 < 2 ^ 2) (h3 : 3 < 2 ^ 2),
      ⟨3, h3⟩ ∉ sampleTbl.tableMeta.dom.erase ⟨1, h1⟩ := fun _ _ hm => by
    obtain ⟨i, hi⟩ := (sampleTbl.tableMeta.mem_dom_iff _).mp (Finset.mem_of_mem_erase hm)
    change sampleTbl.tableMeta.slots i = some (3 : Fin 4) at hi
    fin_cases i <;> exact absurd hi (by decide)
  have hrep_oob : ¬ InnerReplacePre 64 (eTab, ⟨1, 3, 4, 0⟩) sTab := by
    rintro ⟨_, Q, _, _, _, _, _, hq, _, _, hrep', -, -, -, -⟩
    change 4 < Q at hq
    have hle : Q ≤ 4 := hrep'.quot_lt_pow
    omega
  have hov_q : ¬ InnerOverwritePre 64 (eTab, (2, (4, 0))) sTab := by
    rintro ⟨_, Q, _, _, _, _, hq, _, hrep', -, -, -, -⟩
    have hle : Q ≤ 4 := hrep'.quot_lt_pow
    omega
  have hov_v : ¬ InnerOverwritePre 64 (eTab, (2, (0, 4))) sTab := by
    rintro ⟨_, _, V, _, _, _, _, hv, hrep', -, -, -, -⟩
    have hle : V ≤ 4 := hrep'.val_lt_pow
    omega
  have hws_q : ¬ InnerWriteSlotPre 64 (eTab, ⟨0, 3, 4, 0⟩) sTab := by
    rintro ⟨_, _, _, _, hq, -⟩
    exact absurd hq (by decide)
  have hws_ov : ¬ InnerWriteSlotPre 64 ({ eTab with payloadBitOff := 10 }, ⟨0, 3, 0, 0⟩) sTab := by
    rintro ⟨_, _, _, _, _, _, _, _, _, hdisj, -⟩
    exact absurd hdisj (by decide)
  exact ⟨⟨31, 3, 3, sampleTbl, rfl, by decide, by decide, by decide, hrep, by decide, by decide,
      by decide, by decide⟩,
    ⟨31, 3, 3, sampleTbl, rfl, by decide, by decide, by decide, by decide, hfresh, hrep,
      by decide, by decide, by decide, by decide⟩,
    ⟨31, 3, 3, sampleTbl, rfl, by decide, by decide, by decide, by decide,
      fun _ _ hm => Finset.notMem_erase _ _ hm, hrep, by decide, by decide, by decide, by decide⟩,
    ⟨31, rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      Or.inr (by decide), by decide, by decide, by decide, by decide⟩,
    sampleTab_not_replace_dup, hrep_oob, hov_q, hov_v, hws_q, hws_ov, by decide⟩

/-- Boundary and negative witnesses for `WaitingList`: `WaitPushPre` admits fresh key `2` on
`[(0, 2), (1, 1)]` while rejecting duplicate keys `0` and `1` already in `wl.dom`. -/
theorem test_waitPushPre_rejects_duplicate_and_admits_fresh :
    let eWait : WaitListEnv := ⟨64, 0, 0, 3, 2, 2, 2⟩
    let sWait : Memory.State := ⟨fun a => if a = 0 then 2 + 516 + 6291456 else 0, 3⟩
    WaitPushPre 64 (eWait, (2, 3)) sWait ∧
    ¬ WaitPushPre 64 (eWait, (1, 3)) sWait ∧
    ¬ WaitPushPre 64 (eWait, (0, 3)) sWait := by
  intro eWait sWait
  have hdup (j k : ℕ) (hj : j < 2) (hk : k < 2 ^ 2)
      (hl : laneGet 6 (readBitsAt 0 (waitKeysOff eWait) 18 64 sWait.mem) j = k + 1) :
      ¬ WaitPushPre 64 (eWait, (k, 3)) sWait := by
    rintro ⟨_, wl', _, _, _, _, hnot, hrep', -, -, -⟩
    have hcnt : readBitsAt 0 0 2 64 sWait.mem = 2 := by decide
    have hlen : wl'.entries.length = 2 := hrep'.cnt_eq.symm.trans hcnt
    have hkl := hrep'.key_lane_eq j (by omega)
    change laneGet 6 (readBitsAt 0 (waitKeysOff eWait) 18 64 sWait.mem) j = _ at hkl
    rw [hl] at hkl
    have hkeq : (wl'.entries[j]'(by omega)).1 = ⟨k, hk⟩ :=
      Fin.ext (by change (wl'.entries[j]'(by omega)).1.val = k; omega)
    have hmem : (⟨k, hk⟩ : Fin (2 ^ 2)) ∈ wl'.dom :=
      (wl'.mem_dom_iff _).mpr (hkeq ▸ List.mem_map_of_mem (List.getElem_mem (by omega)))
    exact hnot hk hmem
  exact ⟨⟨27, sampleWl, rfl, by decide, by decide, by decide,
      fun _ hm => absurd ((sampleWl.mem_dom_iff (2 : Fin 4)).mp hm) (by decide), sampleWait_rep,
      by decide, by decide, by decide⟩,
    hdup 1 1 (by decide) (by decide) (by decide),
    hdup 0 0 (by decide) (by decide) (by decide)⟩

end CslibFrontierTests.DataStructure.WordRAM.SubconstantInnerStorage

end
