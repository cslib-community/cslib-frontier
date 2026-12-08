/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.FourRussians.Defs
public import Mathlib.Data.Nat.BitIndices
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Foundations.Data.Nat.Bitwise.SumTree

/-!
# Concrete Four-Russians BitOp Witnesses and Non-Vacuity Separations

Provides concrete bit operations (`popcountBitOp`, `countZerosBitOp`), positive compatibility and
1-round parallel / adaptive reducibility certificates (`popcountBitOp_lookupTableCompatible`,
`popcountBitOp_nonAdaptiveFriendly`, `popcountBitOp_lookupTableFriendly`), width-dependence
witness (`countZerosBitOp_lookupTableCompatible`, `countZerosBitOp_two_ne_four`), and a
super-exponential non-compatible separation (`superexp_not_lookupTableCompatible`).

## Main definitions

* `Cslib.WordRAM.FourRussians.popcountBitOp`: number of `1`-bits in the low `k` bits of `x`.
* `Cslib.WordRAM.FourRussians.countZerosBitOp`: number of `0`-bits in the low `k` bits of `x`.

## Main results

* `Cslib.WordRAM.FourRussians.popcountBitOp_lookupTableCompatible`,
  `Cslib.WordRAM.FourRussians.popcountBitOp_nonAdaptiveFriendly`,
  `Cslib.WordRAM.FourRussians.popcountBitOp_lookupTableFriendly`,
  `Cslib.WordRAM.FourRussians.popcountBitOp_atCap_half`,
  `Cslib.WordRAM.FourRussians.popcountBitOp_atSize_sqrt`,
  `Cslib.WordRAM.FourRussians.popcountBitOp_atWordWidth_sqrt`: positive compatibility,
  1-round parallel / adaptive reducibility certificates, and concrete envelopes for
  `popcountBitOp`.
* `Cslib.WordRAM.FourRussians.countZerosBitOp_lookupTableCompatible`,
  `Cslib.WordRAM.FourRussians.countZerosBitOp_two_ne_four`: explicit width `k`-dependence
  witnesses for `countZerosBitOp`.
* `Cslib.WordRAM.FourRussians.superexp_not_lookupTableCompatible`: non-vacuity separation proving
  `fun k _ => 2 ^ (k * k)` is not `LookupTableCompatible`.
-/

public section

namespace Cslib.WordRAM.FourRussians

open Cslib.WordRAM

/-! ## Pure `BitOp` definitions and arithmetic decompositions -/

/-- Number of `1`-bits among the low `k` bits of `x : Fin (2 ^ k)`. -/
@[expose] def popcountBitOp : BitOp :=
  fun _ x => x.val.bitIndices.length

/-- Number of `0`-bits among the low `k` bits of `x : Fin (2 ^ k)`. -/
@[expose] def countZerosBitOp : BitOp :=
  fun k x => k - x.val.bitIndices.length

private theorem popcount_mod_eq_sum (k x : ℕ) :
    (x % 2 ^ k).bitIndices.length = (Finset.range k).sum fun j => (x.testBit j).toNat := by
  rw [← Nat.sum_testBit_eq_length_bitIndices (Nat.mod_lt x (Nat.two_pow_pos k))]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Nat.testBit_mod_two_pow, decide_eq_true (Finset.mem_range.mp hj), Bool.true_and]

private theorem popcount_mod_le (k x : ℕ) : (x % 2 ^ k).bitIndices.length ≤ k := by
  rw [popcount_mod_eq_sum]
  calc (Finset.range k).sum (fun j => (x.testBit j).toNat)
      ≤ (Finset.range k).sum (fun _ => 1) :=
        Finset.sum_le_sum fun j _ => by cases x.testBit j <;> decide
    _ = k := by simp

private theorem popcount_mod_succ (k x : ℕ) :
    (x % 2 ^ (k + 1)).bitIndices.length =
      (x &&& 1) + ((x >>> 1) % 2 ^ k).bitIndices.length := by
  rw [popcount_mod_eq_sum, popcount_mod_eq_sum, Finset.sum_range_succ']
  have h0 : (x.testBit 0).toNat = x &&& 1 := by
    rw [Nat.and_one_is_mod, Nat.testBit_zero]
    cases Nat.mod_two_eq_zero_or_one x with
    | inl h => simp [h]
    | inr h => simp [h]
  have htail : (Finset.range k).sum (fun j => (x.testBit (j + 1)).toNat) =
      (Finset.range k).sum (fun j => ((x >>> 1).testBit j).toNat) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.testBit_shiftRight, Nat.add_comm 1 j]
  rw [h0, htail, Nat.add_comm]

private theorem popcount_mod_add (a b x : ℕ) :
    (x % 2 ^ (a + b)).bitIndices.length =
      (x % 2 ^ a).bitIndices.length + ((x / 2 ^ a) % 2 ^ b).bitIndices.length := by
  rw [popcount_mod_eq_sum, popcount_mod_eq_sum, popcount_mod_eq_sum, Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]

/-! ## `LookupTableCompatible` certificates for `popcountBitOp` and `countZerosBitOp` -/

private def popcountBodyCode : Code .exact 7 :=
  .seq (.op (Op.exactBin .and 3 1 4))
    (.seq (.op (Op.exactBin .add 2 2 3))
      (.seq (.op (Op.exactBin .shiftRight 1 1 4))
        (.op (Op.exactBin .sub 0 0 4))))

private def popcountCode : Code .exact 7 :=
  .seq (.op (.const 4 1))
    (.seq (.op (.load 0 4))
      (.seq (.op (.const 3 2))
        (.seq (.op (.load 1 3))
          (.seq (.op (.copy 6 0))
            (.seq (.op (.const 2 0))
              (.seq (.op (.const 5 0))
                (.loop (.lt 5 0) popcountBodyCode)))))))

private theorem popcountCode_not_readsWidth : ¬popcountCode.ReadsWidth := by
  simp [popcountCode, popcountBodyCode, Code.ReadsWidth, Op.ReadsWidth, Op.exactBin]

private theorem popcountLoop_exec {w : ℕ} (hw : 4 ≤ w) :
    ∀ k x acc (d : Data 7), d.regs 0 = k → d.regs 1 = x → d.regs 2 = acc →
      d.regs 4 = 1 → d.regs 5 = 0 →
      x < 2 ^ w → acc + (x % 2 ^ k).bitIndices.length < 2 ^ w → k < 2 ^ w →
      ∃ y, ExecWithin w (.loop (.lt 5 0) popcountBodyCode) d y (6 * k + 2) ∧
        y.regs 2 = acc + (x % 2 ^ k).bitIndices.length ∧ y.regs 6 = d.regs 6 := by
  intro k
  induction k with
  | zero =>
    intro x acc d h0 _ h2 _ h5 _ _ _
    have hn : ¬Cond.Holds (.lt 5 0) d := by simp [Cond.Holds, h0, h5]
    refine ⟨d, ExecWithin.loop_exit hn, ?_, rfl⟩
    simp [h2, Nat.mod_one]
  | succ m ih =>
    intro x acc d h0 h1 h2 h4 h5 hx hacc hk
    have hc : Cond.Holds (.lt 5 0) d := by simp [Cond.Holds, h0, h5]
    have hbit_fit : Fits w (x &&& 1) :=
      (by rw [Nat.and_one_is_mod]; omega : (x &&& 1) < 2 ^ 4).trans_le
        (Nat.pow_le_pow_right two_pos hw)
    have hsucc := popcount_mod_succ m x
    have hacc1_lt : acc + (x &&& 1) < 2 ^ w := by
      rw [hsucc] at hacc
      omega
    have hshr_fit : Fits w (x >>> 1) := (Nat.div_le_self x 2).trans_lt
      (by simpa [Nat.shiftRight_eq_div_pow] using hx)
    have hm_fit : Fits w m := Nat.lt_of_succ_lt hk
    refine WP.exists_execWithin (WP.loop_iter hc ?_)
    wram_exec [popcountBodyCode, h0, h1, h2, h4]
    · refine Exists.elim
        (ih (x >>> 1) (acc + (x &&& 1)) _ ?_ ?_ ?_ ?_ ?_ hshr_fit (by omega) hm_fit)
        fun y ⟨hy, hy2, hy6⟩ =>
          WP.of_execWithin hy ⟨by omega, by rw [hy2, hsucc]; omega, by simpa [Data.set] using hy6⟩
      all_goals first | rfl | exact h4 | exact h5

private theorem popcountCode_exec (k : ℕ) (x : Fin (2 ^ k)) :
    ∃ y, ExecWithin (4 * (k + 1)) popcountCode (.init [k, x.val]) y (6 * k + 9) ∧
      y.regs 2 = popcountBitOp k x ∧ y.regs 6 = k := by
  let w := 4 * (k + 1)
  have hw4 : 4 ≤ w := by omega
  have h1_fit : Fits w 1 := (by decide : 1 < 2 ^ 4).trans_le (Nat.pow_le_pow_right two_pos hw4)
  have h2_fit : Fits w 2 := (by decide : 2 < 2 ^ 4).trans_le (Nat.pow_le_pow_right two_pos hw4)
  have h0_fit : Fits w 0 := Nat.two_pow_pos _
  have hk_lt : k < 2 ^ w := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right two_pos (by omega))
  have hx_lt : x.val < 2 ^ w := x.isLt.trans_le (Nat.pow_le_pow_right two_pos (by omega))
  have hm1 : (Data.init (r := 7) [k, x.val]).mem 1 = k := by simp [Data.init_mem_succ]
  have hm2 : (Data.init (r := 7) [k, x.val]).mem 2 = x.val := by simp [Data.init_mem_succ]
  have hsum_lt : 0 + (x.val % 2 ^ k).bitIndices.length < 2 ^ w :=
    (Nat.zero_add _).symm ▸ (popcount_mod_le k x.val).trans_lt hk_lt
  refine WP.exists_execWithin ?_
  wram_exec [popcountCode, hm1, hm2]
  · refine Exists.elim
      (popcountLoop_exec hw4 k x.val 0 _ rfl rfl rfl rfl rfl hx_lt hsum_lt hk_lt)
      fun y ⟨hy, hy2, hy6⟩ => WP.of_execWithin hy
        ⟨by omega, by simpa [popcountBitOp, Nat.mod_eq_of_lt x.isLt] using hy2,
          by simpa [Data.set] using hy6⟩

private theorem six_mul_add_ten_le_pow (k : ℕ) :
    6 * k + 10 ≤ 2 ^ (4 * (k + 1)) - 1 := by
  induction k with
  | zero => decide
  | succ m ih =>
    rw [show 4 * (m + 1 + 1) = 4 * (m + 1) + 4 by omega, pow_add]
    omega

/-- `popcountBitOp` is lookup-table compatible. -/
theorem popcountBitOp_lookupTableCompatible : LookupTableCompatible popcountBitOp := by
  refine LookupTableCompatible.of_exact (c := 4) popcountCode 2 popcountCode_not_readsWidth ?_
  intro k x
  obtain ⟨y, hy, hy2, _⟩ := popcountCode_exec k x
  exact ⟨y, hy.mono (le_trans (by omega) (six_mul_add_ten_le_pow k)), hy2⟩

/-- `countZerosBitOp` is lookup-table compatible. -/
theorem countZerosBitOp_lookupTableCompatible : LookupTableCompatible countZerosBitOp := by
  let code : Code .exact 7 := .seq popcountCode (.op (Op.exactBin .sub 2 6 2))
  have hnw : ¬code.ReadsWidth := fun h => h.elim popcountCode_not_readsWidth fun h => by
    simp [Code.ReadsWidth, Op.ReadsWidth, Op.exactBin] at h
  refine LookupTableCompatible.of_exact (c := 4) code 2 hnw ?_
  intro k x
  have hle : popcountBitOp k x ≤ k := by
    rw [popcountBitOp, ← Nat.mod_eq_of_lt x.isLt]
    exact popcount_mod_le k x.val
  have hsub : k - popcountBitOp k x < 2 ^ (4 * (k + 1)) := by
    have hk_lt : k < 2 ^ (4 * (k + 1)) :=
      Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right two_pos (by omega))
    omega
  obtain ⟨y, hy, hy2, hy6⟩ := popcountCode_exec k x
  refine WP.exists_execWithin ?_
  wram_exec
  refine WP.of_execWithin hy ?_
  wram_exec [hy6, hy2]
  exact ⟨le_trans (by omega) (six_mul_add_ten_le_pow k), by simp [countZerosBitOp, popcountBitOp]⟩

/-! ## `NonAdaptiveFriendly` and `LookupTableFriendly` for `popcountBitOp` -/

private def pcPrefixChunks (r : ℕ) : (t : ℕ) → t ≤ r - 1 → Code .standard (8 + 3 * r)
  | 0, _ => .skip
  | t + 1, ht =>
    let j : Fin r := ⟨t, by omega⟩
    let qK : Fin (8 + 3 * r) := ⟨8 + j.val, by omega⟩
    let qX : Fin (8 + 3 * r) := ⟨8 + r + j.val, by omega⟩
    .seq (pcPrefixChunks r t (Nat.le_of_lt ht))
      (.seq (.op (.copy qK ⟨3, by omega⟩))
        (.seq (.op (Op.bin .and qX ⟨5, by omega⟩ ⟨7, by omega⟩))
          (.op (Op.bin .shiftRight ⟨5, by omega⟩ ⟨5, by omega⟩ ⟨3, by omega⟩))))

private def pcPrefixCode (r : ℕ) : Code .standard (8 + 3 * r) :=
  if h2 : 2 ≤ r then
    .seq (.op (.const ⟨7, by omega⟩ 1))
      (.seq (.op (Op.bin .shiftLeft ⟨7, by omega⟩ ⟨7, by omega⟩ ⟨3, by omega⟩))
        (.seq (.op (Op.bin .sub ⟨7, by omega⟩ ⟨7, by omega⟩ ⟨6, by omega⟩))
          (pcPrefixChunks r (r - 1) le_rfl)))
  else .skip

private def pcSplitCode (r : ℕ) (hr : 1 ≤ r) : Code .standard (8 + 3 * r) :=
  let rL : Fin (8 + 3 * r) := ⟨0, by omega⟩
  let rX : Fin (8 + 3 * r) := ⟨1, by omega⟩
  let rR : Fin (8 + 3 * r) := ⟨2, by omega⟩
  let rQ : Fin (8 + 3 * r) := ⟨3, by omega⟩
  let rRem : Fin (8 + 3 * r) := ⟨4, by omega⟩
  let rCur : Fin (8 + 3 * r) := ⟨5, by omega⟩
  let rOne : Fin (8 + 3 * r) := ⟨6, by omega⟩
  let jLast : Fin r := ⟨r - 1, by omega⟩
  let qKLast : Fin (8 + 3 * r) := ⟨8 + jLast.val, by omega⟩
  let qXLast : Fin (8 + 3 * r) := ⟨8 + r + jLast.val, by omega⟩
  let initCode : Code .standard (8 + 3 * r) :=
    .seq (.op (.const rR r))
      (.seq (.op (Op.bin .div rQ rL rR))
        (.seq (.op (Op.bin .mod rRem rL rR))
          (.seq (.op (.copy rCur rX))
            (.op (.const rOne 1)))))
  let tailCode : Code .standard (8 + 3 * r) :=
    .seq (.op (Op.bin .add qKLast rQ rRem))
      (.op (.copy qXLast rCur))
  .seq initCode (.seq (pcPrefixCode r) tailCode)

private def pcCombineAux (r : ℕ) : (t : ℕ) → t ≤ r → Code .standard (8 + 3 * r)
  | 0, _ => .op (.const ⟨2, by omega⟩ 0)
  | t + 1, ht =>
    let qAns : Fin (8 + 3 * r) := ⟨8 + 2 * r + t, by omega⟩
    .seq (pcCombineAux r t (Nat.le_of_lt ht))
      (.op (Op.bin .add ⟨2, by omega⟩ ⟨2, by omega⟩ qAns))

private theorem pcPrefixChunks_reg_nw (r : ℕ) :
    ∀ t (ht : t ≤ r - 1),
      IsRegOnlyCode (pcPrefixChunks r t ht) ∧ ¬(pcPrefixChunks r t ht).ReadsWidth
  | 0, _ => ⟨trivial, id⟩
  | t + 1, ht => by
    obtain ⟨h1, h2⟩ := pcPrefixChunks_reg_nw r t (Nat.le_of_lt ht)
    refine ⟨⟨h1, trivial, trivial, trivial⟩, fun h => by
      simp [pcPrefixChunks, Code.ReadsWidth, Op.ReadsWidth, Op.bin, h2] at h⟩

private theorem pcSplitCode_reg_nw (r : ℕ) (hr : 1 ≤ r) :
    IsRegOnlyCode (pcSplitCode r hr) ∧ ¬(pcSplitCode r hr).ReadsWidth := by
  have hpre : IsRegOnlyCode (pcPrefixCode r) ∧ ¬(pcPrefixCode r).ReadsWidth := by
    by_cases h2 : 2 ≤ r
    · obtain ⟨h1, hnw⟩ := pcPrefixChunks_reg_nw r (r - 1) le_rfl
      dsimp only [pcPrefixCode]
      split_ifs
      refine ⟨⟨trivial, trivial, trivial, h1⟩, fun h => by
        simp [Code.ReadsWidth, Op.ReadsWidth, Op.bin, hnw] at h⟩
    · dsimp only [pcPrefixCode]
      split_ifs
      exact ⟨trivial, id⟩
  unfold pcSplitCode
  refine ⟨⟨⟨trivial, trivial, trivial, trivial, trivial⟩, hpre.1, trivial, trivial⟩, fun h => by
    simp [Code.ReadsWidth, Op.ReadsWidth, Op.bin, hpre.2] at h⟩

private theorem pcCombineAux_reg_nw (r : ℕ) :
    ∀ t (ht : t ≤ r),
      IsRegOnlyCode (pcCombineAux r t ht) ∧ ¬(pcCombineAux r t ht).ReadsWidth
  | 0, _ => ⟨trivial, id⟩
  | t + 1, ht => by
    obtain ⟨h1, h2⟩ := pcCombineAux_reg_nw r t (Nat.le_of_lt ht)
    refine ⟨⟨h1, trivial⟩, fun h => by
      simp [pcCombineAux, Code.ReadsWidth, Op.ReadsWidth, Op.bin, h2] at h⟩

private theorem pcPrefixChunks_exec {r L w : ℕ} {x : Fin (2 ^ L)} (hr : 2 ≤ r)
    (hw : max L (max r 2) ≤ w) :
    ∀ t (ht : t ≤ r - 1) (d : Data (8 + 3 * r)),
      d.regs ⟨3, by omega⟩ = L / r →
      d.regs ⟨5, by omega⟩ = x.val →
      d.regs ⟨7, by omega⟩ = 2 ^ (L / r) - 1 →
      ∃ y, ExecWithin w (pcPrefixChunks r t ht) d y (3 * t) ∧
        y.regs ⟨3, by omega⟩ = L / r ∧
        y.regs ⟨5, by omega⟩ = x.val / 2 ^ (t * (L / r)) ∧
        y.regs ⟨7, by omega⟩ = 2 ^ (L / r) - 1 ∧
        (∀ i : Fin (8 + 3 * r), i.val < 8 ∨ 8 + 2 * r ≤ i.val →
          i.val ≠ 5 → y.regs i = d.regs i) ∧
        (∀ (j : Fin r), j.val < t →
          y.regs ⟨8 + j.val, by omega⟩ = L / r ∧
          y.regs ⟨8 + r + j.val, by omega⟩ = (x.val / 2 ^ (j.val * (L / r))) % 2 ^ (L / r)) := by
  intro t
  induction t with
  | zero =>
    intro ht d hQ hCur hMask
    refine ⟨d, ⟨0, Nat.zero_le _, Cslib.Program.Exec.skip⟩, hQ, by simpa using hCur, hMask,
      fun _ _ _ => rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ m ih =>
    intro ht d hQ hCur hMask
    obtain ⟨y₁, hex₁, hQ₁, hCur₁, hMask₁, hpres₁, hchunks₁⟩ :=
      ih (Nat.le_of_lt ht) d hQ hCur hMask
    have hq_lt : L / r < w :=
      (Nat.div_le_div_left hr (by omega)).trans_lt (by omega)
    have hpow_fit : Fits w (2 ^ (L / r)) := Nat.pow_lt_pow_right one_lt_two hq_lt
    have hmod_fit : Fits w ((x.val / 2 ^ (m * (L / r))) % 2 ^ (L / r)) :=
      (Nat.mod_lt _ (Nat.two_pow_pos _)).trans hpow_fit
    have hshr_fit : Fits w (x.val / 2 ^ ((m + 1) * (L / r))) :=
      (Nat.div_le_self _ _).trans_lt (x.isLt.trans_le (Nat.pow_le_pow_right two_pos (by omega)))
    have hdiv_eq : (x.val / 2 ^ (m * (L / r))) >>> (L / r) =
        x.val / 2 ^ ((m + 1) * (L / r)) := by
      rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add,
        show m * (L / r) + L / r = (m + 1) * (L / r) by ring]
    refine WP.exists_execWithin (WP.seq (WP.of_execWithin hex₁ ?_))
    wram_exec [hQ₁, hCur₁, hMask₁, Nat.and_two_pow_sub_one_eq_mod, hdiv_eq]
    refine ⟨by wram_simp [hQ₁], by wram_simp, by wram_simp [hMask₁], fun i hi hi5 => ?_,
      fun j hj => ?_⟩
    · wram_simp [Fin.ext_iff, show i.val ≠ 8 + m by omega,
        show i.val ≠ 8 + r + m by omega, show i.val ≠ 5 from hi5]
      exact hpres₁ i hi hi5
    · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with heq | hlt
      · refine ⟨by wram_simp [Fin.ext_iff, heq, hQ₁], by wram_simp [Fin.ext_iff, heq]⟩
      · obtain ⟨hc1, hc2⟩ := hchunks₁ j hlt
        refine ⟨?_, ?_⟩
        · wram_simp [Fin.ext_iff, show 8 + j.val ≠ 8 + m by omega,
            show 8 + j.val ≠ 8 + r + m by omega, hc1]
        · wram_simp [Fin.ext_iff, show 8 + r + j.val ≠ 8 + m by omega,
            show 8 + r + j.val ≠ 8 + r + m by omega, hc2]

private theorem pcPrefixCode_exec {r L w : ℕ} {x : Fin (2 ^ L)} (hr : 1 ≤ r)
    (hw : max L (max r 2) ≤ w) (d : Data (8 + 3 * r))
    (hQ : d.regs ⟨3, by omega⟩ = L / r) (hCur : d.regs ⟨5, by omega⟩ = x.val)
    (hOne : d.regs ⟨6, by omega⟩ = 1) :
    ∃ y, ExecWithin w (pcPrefixCode r) d y (3 * (r - 1) + 3) ∧
      y.regs ⟨3, by omega⟩ = L / r ∧
      y.regs ⟨5, by omega⟩ = x.val / 2 ^ ((r - 1) * (L / r)) ∧
      (∀ i : Fin (8 + 3 * r), i.val < 8 ∨ 8 + 2 * r ≤ i.val →
        i.val ≠ 5 → i.val ≠ 7 → y.regs i = d.regs i) ∧
      (∀ (j : Fin r), j.val < r - 1 →
        y.regs ⟨8 + j.val, by omega⟩ = L / r ∧
        y.regs ⟨8 + r + j.val, by omega⟩ = (x.val / 2 ^ (j.val * (L / r))) % 2 ^ (L / r)) := by
  by_cases h2 : 2 ≤ r
  · have hq_lt : L / r < w := (Nat.div_le_div_left h2 (by omega)).trans_lt (by omega)
    have hpow_fit : Fits w (2 ^ (L / r)) := Nat.pow_lt_pow_right one_lt_two hq_lt
    have hmask_fit : Fits w (2 ^ (L / r) - 1) := (Nat.sub_le _ 1).trans_lt hpow_fit
    have h1_fit : Fits w 1 :=
      (by decide : 1 < 2 ^ 2).trans_le (Nat.pow_le_pow_right two_pos (by omega))
    rw [pcPrefixCode]
    simp only [h2, ↓reduceDIte]
    refine WP.exists_execWithin ?_
    wram_exec [hQ, hCur, hOne, Nat.one_shiftLeft]
    refine WP.name fun d₃ hd₃ => ?_
    obtain ⟨y, hy, hyQ, hyCur, _, hyPres, hyChunks⟩ :=
      pcPrefixChunks_exec (x := x) h2 hw (r - 1) le_rfl d₃
        (by simp [hd₃, Data.set, Fin.ext_iff, hQ]) (by simp [hd₃, Data.set, Fin.ext_iff, hCur])
        (by simp [hd₃, Data.set])
    refine WP.of_execWithin hy ⟨by omega, hyQ, hyCur, fun i hi hi5 hi7 => ?_, hyChunks⟩
    exact (hyPres i hi hi5).trans (by simp [hd₃, Data.set, Fin.ext_iff, hi7])
  · have hr1 : r = 1 := by omega
    rw [pcPrefixCode]
    simp only [h2, ↓reduceDIte]
    exact ⟨d, ⟨0, Nat.zero_le _, Cslib.Program.Exec.skip⟩, hQ, by simpa [hr1] using hCur,
      fun _ _ _ _ => rfl, fun j hj => by omega⟩

private theorem pcSplitCode_exec {r L w : ℕ} {x : Fin (2 ^ L)} (hr : 1 ≤ r)
    (hw : max L (max r 2) ≤ w) {d : Data (8 + 3 * r)}
    (hd0 : d.regs ⟨0, by omega⟩ = L) (hd1 : d.regs ⟨1, by omega⟩ = x.val) :
    ∃ y, ExecWithin w (pcSplitCode r hr) d y (3 * r + 7) ∧
      y.regs ⟨0, by omega⟩ = L ∧ y.regs ⟨1, by omega⟩ = x.val ∧
      (∀ (j : Fin r), y.regs ⟨8 + j.val, by omega⟩ =
        if j.val < r - 1 then L / r else L / r + L % r) ∧
      (∀ (j : Fin r), y.regs ⟨8 + r + j.val, by omega⟩ =
        if j.val < r - 1 then (x.val / 2 ^ (j.val * (L / r))) % 2 ^ (L / r)
        else x.val / 2 ^ ((r - 1) * (L / r))) := by
  have h1_fit : Fits w 1 :=
    (by decide : 1 < 2 ^ 2).trans_le (Nat.pow_le_pow_right two_pos (by omega))
  have hr_fit : Fits w r := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right two_pos (by omega))
  have hL_fit : Fits w L := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right two_pos (by omega))
  have hQ_fit : Fits w (L / r) := (Nat.div_le_self L r).trans_lt hL_fit
  have hRem_fit : Fits w (L % r) := (Nat.mod_lt L hr).trans hr_fit
  have hx_fit : Fits w x.val := x.isLt.trans_le (Nat.pow_le_pow_right two_pos (by omega))
  have hLastK_fit : Fits w (L / r + L % r) := by
    have : L / r + L % r ≤ L := by
      have hdm := Nat.div_add_mod L r
      have : L / r ≤ r * (L / r) := Nat.le_mul_of_pos_left _ hr
      omega
    exact this.trans_lt hL_fit
  have hLastX_fit : Fits w (x.val / 2 ^ ((r - 1) * (L / r))) :=
    (Nat.div_le_self _ _).trans_lt hx_fit
  wram_exec [pcSplitCode, hd0, hd1]
  refine WP.name fun d₅ hd₅ => ?_
  obtain ⟨y₁, hy₁, hyQ, hyCur, hyPres, hyChunks⟩ := pcPrefixCode_exec (x := x) hr hw d₅
    (by simp [hd₅, Data.set, Fin.ext_iff]) (by simp [hd₅, Data.set, Fin.ext_iff])
    (by simp [hd₅, Data.set])
  refine WP.of_execWithin hy₁ ?_
  have hlt8 : ∀ (k : ℕ) (_ : k < 5), k < 8 ∧ k ≠ 5 ∧ k ≠ 7 := fun _ _ => by omega
  have hpres : ∀ (k : ℕ) (hk : k < 5), y₁.regs ⟨k, by omega⟩ = d₅.regs ⟨k, by omega⟩ :=
    fun k hk => hyPres ⟨k, by omega⟩ (Or.inl (hlt8 k hk).1) (hlt8 k hk).2.1 (hlt8 k hk).2.2
  have hRem_eq : y₁.regs ⟨4, by omega⟩ = L % r := by
    simpa [hd₅, Data.set, Fin.ext_iff] using hpres 4 (by omega)
  wram_exec [hyQ, hyCur, hRem_eq]
  have h0_eq : y₁.regs ⟨0, by omega⟩ = L :=
    (by simpa [hd₅, Data.set, Fin.ext_iff] using hpres 0 (by omega) :
      y₁.regs ⟨0, by omega⟩ = d.regs ⟨0, by omega⟩).trans hd0
  have h1_eq : y₁.regs ⟨1, by omega⟩ = x.val :=
    (by simpa [hd₅, Data.set, Fin.ext_iff] using hpres 1 (by omega) :
      y₁.regs ⟨1, by omega⟩ = d.regs ⟨1, by omega⟩).trans hd1
  refine ⟨by wram_simp [Fin.ext_iff, show (0 : ℕ) ≠ 8 + (r - 1) by omega,
      show (0 : ℕ) ≠ 8 + r + (r - 1) by omega, h0_eq],
    by wram_simp [Fin.ext_iff, show (1 : ℕ) ≠ 8 + (r - 1) by omega,
      show (1 : ℕ) ≠ 8 + r + (r - 1) by omega, h1_eq], fun j => ?_, fun j => ?_⟩
  · by_cases hj : j.val < r - 1
    · wram_simp [Fin.ext_iff, show 8 + j.val ≠ 8 + (r - 1) by omega,
        show 8 + j.val ≠ 8 + r + (r - 1) by omega, hj, (hyChunks j hj).1]
    · have hj_eq : j.val = r - 1 := by omega
      wram_simp [Fin.ext_iff, hj, hj_eq, show 8 + (r - 1) ≠ 8 + r + (r - 1) by omega]
  · by_cases hj : j.val < r - 1
    · wram_simp [Fin.ext_iff, show 8 + r + j.val ≠ 8 + (r - 1) by omega,
        show 8 + r + j.val ≠ 8 + r + (r - 1) by omega, hj, (hyChunks j hj).2]
    · have hj_eq : j.val = r - 1 := by omega
      wram_simp [Fin.ext_iff, hj, hj_eq]

private theorem popcount_chunks_eq {r L : ℕ} (x : Fin (2 ^ L)) (hr : 1 ≤ r) :
    (Finset.range r).sum (fun j =>
      if j < r - 1 then ((x.val / 2 ^ (j * (L / r))) % 2 ^ (L / r)).bitIndices.length
      else ((x.val / 2 ^ ((r - 1) * (L / r))) % 2 ^ (L / r + L % r)).bitIndices.length) =
        popcountBitOp L x := by
  have hprefix : ∀ t ≤ r - 1,
      (Finset.range t).sum (fun j =>
          ((x.val / 2 ^ (j * (L / r))) % 2 ^ (L / r)).bitIndices.length) +
        ((x.val / 2 ^ (t * (L / r))) % 2 ^ (L - t * (L / r))).bitIndices.length =
        (x.val % 2 ^ L).bitIndices.length := by
    intro t
    induction t with
    | zero =>
      intro _
      simp
    | succ m ih =>
      intro hm
      have hle_m : (m + 1) * (L / r) ≤ L := by
        have h1 : m + 1 ≤ r := by omega
        calc (m + 1) * (L / r) ≤ r * (L / r) := Nat.mul_le_mul_right _ h1
          _ ≤ L := Nat.mul_div_le L r
      have hsplit : L - m * (L / r) = L / r + (L - (m + 1) * (L / r)) := by
        have hstep : (m + 1) * (L / r) = m * (L / r) + L / r := by ring
        have hle' : m * (L / r) + L / r ≤ L := hstep ▸ hle_m
        rw [hstep]
        generalize m * (L / r) = A at hle' ⊢
        generalize L / r = B at hle' ⊢
        omega
      have hadd := popcount_mod_add (L / r) (L - (m + 1) * (L / r)) (x.val / 2 ^ (m * (L / r)))
      rw [← hsplit] at hadd
      have hdiv : (x.val / 2 ^ (m * (L / r))) / 2 ^ (L / r) = x.val / 2 ^ ((m + 1) * (L / r)) := by
        rw [Nat.div_div_eq_div_mul, ← pow_add, show m * (L / r) + L / r = (m + 1) * (L / r) by ring]
      rw [hdiv] at hadd
      rw [Finset.sum_range_succ, Nat.add_assoc, ← hadd]
      exact ih (Nat.le_of_lt hm)
  have hlast : L - (r - 1) * (L / r) = L / r + L % r := by
    refine Nat.sub_eq_of_eq_add ?_
    calc L = r * (L / r) + L % r := (Nat.div_add_mod L r).symm
      _ = ((r - 1) + 1) * (L / r) + L % r := by rw [Nat.sub_add_cancel hr]
      _ = L / r + L % r + (r - 1) * (L / r) := by ring
  nth_rw 1 [← Nat.sub_add_cancel hr]
  rw [Finset.sum_range_succ, ← hlast]
  have hpre_sum : (Finset.range (r - 1)).sum (fun j =>
      if j < r - 1 then ((x.val / 2 ^ (j * (L / r))) % 2 ^ (L / r)).bitIndices.length
      else ((x.val / 2 ^ ((r - 1) * (L / r))) % 2 ^ (L - (r - 1) * (L / r))).bitIndices.length) =
      (Finset.range (r - 1)).sum (fun j =>
        ((x.val / 2 ^ (j * (L / r))) % 2 ^ (L / r)).bitIndices.length) :=
    Finset.sum_congr rfl fun j hj => by
      split_ifs with hlt
      · rfl
      · exact absurd (Finset.mem_range.mp hj) hlt
  have htail_ite : (if r - 1 < r - 1
      then ((x.val / 2 ^ ((r - 1) * (L / r))) % 2 ^ (L / r)).bitIndices.length
      else ((x.val / 2 ^ ((r - 1) * (L / r))) % 2 ^ (L - (r - 1) * (L / r))).bitIndices.length) =
      ((x.val / 2 ^ ((r - 1) * (L / r))) % 2 ^ (L - (r - 1) * (L / r))).bitIndices.length := by
    split_ifs with hlt
    · exact absurd hlt (lt_irrefl _)
    · rfl
  rw [hpre_sum, htail_ite]
  exact (hprefix (r - 1) le_rfl).trans (by simp [popcountBitOp, Nat.mod_eq_of_lt x.isLt])

private theorem pcCombineAux_exec {r L w : ℕ} (hw : max L (max r 2) ≤ w) (f : Fin r → ℕ)
    (d : Data (8 + 3 * r))
    (hans : ∀ j : Fin r, d.regs ⟨8 + 2 * r + j.val, by omega⟩ = f j) :
    ∀ t (ht : t ≤ r),
      (Finset.range t).sum (fun j => if h : j < r then f ⟨j, h⟩ else 0) ≤ L →
      ∃ y, ExecWithin w (pcCombineAux r t ht) d y (t + 1) ∧
        y.regs ⟨2, by omega⟩ = (Finset.range t).sum (fun j => if h : j < r then f ⟨j, h⟩ else 0) ∧
        ∀ j : Fin r, y.regs ⟨8 + 2 * r + j.val, by omega⟩ = f j := by
  intro t
  induction t with
  | zero =>
    intro _ _
    have h0 : Fits w 0 := Nat.two_pow_pos _
    refine ⟨d.set ⟨2, by omega⟩ 0, ExecWithin.const (B := .standard) h0, by simp [Data.set],
      fun j => ?_⟩
    have hne : (⟨8 + 2 * r + j.val, by omega⟩ : Fin (8 + 3 * r)) ≠ ⟨2, by omega⟩ :=
      Fin.ne_of_val_ne (by dsimp; omega)
    simp [Data.set, hne, hans j]
  | succ m ih =>
    intro ht hsum_le
    have hprev_le : (Finset.range m).sum (fun j => if h : j < r then f ⟨j, h⟩ else 0) ≤ L :=
      (Finset.sum_le_sum_of_subset (Finset.range_mono m.le_succ)).trans hsum_le
    obtain ⟨y₁, hy₁, hy2, hyans⟩ := ih (Nat.le_of_lt ht) hprev_le
    let sum_prev := (Finset.range m).sum (fun j => if h : j < r then f ⟨j, h⟩ else 0)
    have hsum_step : sum_prev + f ⟨m, ht⟩ =
        (Finset.range (m + 1)).sum (fun j => if h : j < r then f ⟨j, h⟩ else 0) := by
      rw [Finset.sum_range_succ]
      split_ifs with hlt
      · rfl
      · exact absurd (Nat.lt_of_succ_le ht) hlt
    have hfit : Fits w (sum_prev + f ⟨m, ht⟩) :=
      (hsum_step ▸ hsum_le).trans_lt
        (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right two_pos (by omega)))
    have hstep : ExecWithin w (.op (Op.bin .add ⟨2, by omega⟩ ⟨2, by omega⟩
        ⟨8 + 2 * r + m, by omega⟩)) y₁ (y₁.set ⟨2, by omega⟩ (sum_prev + f ⟨m, ht⟩)) 1 := by
      have hy_ans : y₁.regs ⟨8 + 2 * r + m, by omega⟩ = f ⟨m, ht⟩ := hyans ⟨m, ht⟩
      have hv : Fits w (BinOp.add.eval (y₁.regs ⟨2, by omega⟩)
          (y₁.regs ⟨8 + 2 * r + m, by omega⟩)) := by
        dsimp only [BinOp.eval]
        rw [hy2, hy_ans]
        exact hfit
      have hex := ExecWithin.bin (w := w) (f := .add) (d := ⟨2, by omega⟩)
        (i := ⟨2, by omega⟩) (j := ⟨8 + 2 * r + m, by omega⟩) (x := y₁) hv
      dsimp only [BinOp.eval] at hex
      rwa [hy2, hy_ans] at hex
    refine ⟨y₁.set ⟨2, by omega⟩ (sum_prev + f ⟨m, ht⟩), hy₁.seq hstep,
      by simp [Data.set, hsum_step], fun j => ?_⟩
    have hne : (⟨8 + 2 * r + j.val, by omega⟩ : Fin (8 + 3 * r)) ≠ ⟨2, by omega⟩ :=
      Fin.ne_of_val_ne (by dsimp; omega)
    simp [Data.set, hne, hyans j]

private theorem pcLastChunk_lt {r L x : ℕ} (hr : 1 ≤ r) (hx : x < 2 ^ L) :
    x / 2 ^ ((r - 1) * (L / r)) < 2 ^ (L / r + L % r) := by
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add]
  have heq : L / r + L % r + (r - 1) * (L / r) = L := by
    have hdm := Nat.div_add_mod L r
    have hmul : r * (L / r) = (r - 1) * (L / r) + L / r := by
      rw [show r * (L / r) = ((r - 1) + 1) * (L / r) by rw [Nat.sub_add_cancel hr],
        add_mul, one_mul]
    rw [hmul] at hdm
    generalize (r - 1) * (L / r) = P at hdm ⊢
    omega
  rwa [heq]

private def pcChunk (L r : ℕ) (x : Fin (2 ^ L)) (j : Fin r) : ℕ :=
  if j.val < r - 1 then
    ((x.val / 2 ^ (j.val * (L / r))) % 2 ^ (L / r)).bitIndices.length
  else ((x.val / 2 ^ ((r - 1) * (L / r))) % 2 ^ (L / r + L % r)).bitIndices.length

private theorem pcChunk_le (L r : ℕ) (hr : 1 ≤ r) (x : Fin (2 ^ L)) (j : Fin r) :
    pcChunk L r x j ≤ L := by
  have hlast : L / r + L % r ≤ L := by
    have hdm := Nat.div_add_mod L r
    have : L / r ≤ r * (L / r) := Nat.le_mul_of_pos_left _ hr
    omega
  dsimp only [pcChunk]
  split_ifs
  · exact (popcount_mod_le _ _).trans (Nat.div_le_self L r)
  · exact (popcount_mod_le _ _).trans hlast

/-- `popcountBitOp` is 1-round `NonAdaptiveFriendly`. -/
theorem popcountBitOp_nonAdaptiveFriendly : NonAdaptiveFriendly popcountBitOp := by
  unfold NonAdaptiveFriendly
  refine ⟨1, 1, ![popcountBitOp], le_rfl, fun i => by
    fin_cases i
    exact popcountBitOp_lookupTableCompatible, fun r hr => ?_⟩
  let qK : Fin r → Fin (8 + 3 * r) := fun j => ⟨8 + j.val, by omega⟩
  let qX : Fin r → Fin (8 + 3 * r) := fun j => ⟨8 + r + j.val, by omega⟩
  let qAns : Fin r → Fin (8 + 3 * r) := fun j => ⟨8 + 2 * r + j.val, by omega⟩
  obtain ⟨hregS, hnwS⟩ := pcSplitCode_reg_nw r hr
  obtain ⟨hregC, hnwC⟩ := pcCombineAux_reg_nw r r le_rfl
  refine ⟨r, r - 1, 3 * r + 7, r + 1, max r 2, 8 + 3 * r, fun _ => 0,
    ⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, qK, qX, qAns,
    pcSplitCode r hr, pcCombineAux r r le_rfl, Fin.ne_of_val_ne (by dsimp; omega),
    fun j₁ j₂ h => Fin.ext (by simpa [qAns, Fin.ext_iff] using h),
    fun j => ⟨Fin.ne_of_val_ne (by dsimp [qAns]; omega),
      Fin.ne_of_val_ne (by dsimp [qAns]; omega)⟩,
    fun j₁ j₂ => ⟨Fin.ne_of_val_ne (by dsimp [qAns, qK]; omega),
      Fin.ne_of_val_ne (by dsimp [qAns, qX]; omega)⟩,
    hregS, hnwS, hregC, hnwC, fun L w x d hw _ hL hX => ?_⟩
  have hw' : max L (max r 2) ≤ w := by simpa [one_mul] using hw
  obtain ⟨y₁, hy₁, hyL, hyX, hyK, hyXchunks⟩ := pcSplitCode_exec hr hw' hL hX
  have hqueries : ∀ j : Fin r, ∃ _ : y₁.regs (qK j) ≤ L / r + (r - 1),
      ∃ hx : y₁.regs (qX j) < 2 ^ y₁.regs (qK j),
        Fits w (popcountBitOp (y₁.regs (qK j)) ⟨y₁.regs (qX j), hx⟩) := fun j => by
    have hcap : y₁.regs (qK j) ≤ L / r + (r - 1) := by
      rw [hyK j]
      split_ifs <;> have := Nat.mod_lt L hr
      · omega
      · omega
    have hlt : y₁.regs (qX j) < 2 ^ y₁.regs (qK j) := by
      rw [hyK j, hyXchunks j]
      split_ifs
      · exact Nat.mod_lt _ (Nat.two_pow_pos _)
      · exact pcLastChunk_lt hr x.isLt
    have hfit : popcountBitOp (y₁.regs (qK j)) ⟨y₁.regs (qX j), hlt⟩ ≤ L := by
      have hmod_le : (y₁.regs (qX j) % 2 ^ y₁.regs (qK j)).bitIndices.length ≤ L := by
        rw [hyK j, hyXchunks j]
        have := pcChunk_le L r hr x j
        dsimp only [pcChunk] at this
        split_ifs
        · rw [Nat.mod_mod]
          simpa [*] using this
        · simpa [*] using this
      simpa [popcountBitOp, Nat.mod_eq_of_lt hlt] using hmod_le
    exact ⟨hcap, hlt, hfit.trans_lt (Nat.lt_two_pow_self.trans_le
      (Nat.pow_le_pow_right two_pos (by omega)))⟩
  refine ⟨y₁, hy₁, hyL, hyX, hqueries, fun d₂ _ _ hd2 => ?_⟩
  have hsum_eq : (Finset.range r).sum (fun j =>
      if h : j < r then pcChunk L r x ⟨j, h⟩ else 0) = popcountBitOp L x := by
    rw [← popcount_chunks_eq x hr]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_range.mp hj, ↓reduceDIte, pcChunk]
  have hd2_ans : ∀ j : Fin r, d₂.regs (qAns j) = pcChunk L r x j := fun j => by
    obtain ⟨_, hxj, _⟩ := hqueries j
    rw [hd2 j hxj]
    simp only [Matrix.cons_val_zero, popcountBitOp]
    rw [hyXchunks j, pcChunk]
    split_ifs
    · rfl
    · rw [Nat.mod_eq_of_lt (pcLastChunk_lt hr x.isLt)]
  have hpop_le : popcountBitOp L x ≤ L := by
    rw [popcountBitOp, ← Nat.mod_eq_of_lt x.isLt]
    exact popcount_mod_le L x.val
  obtain ⟨y₂, hy₂, hy2_dst, _⟩ := pcCombineAux_exec hw' (pcChunk L r x)
    d₂ hd2_ans r le_rfl (hsum_eq ▸ hpop_le)
  exact ⟨y₂, hy₂, hy2_dst.trans hsum_eq⟩

/-- `popcountBitOp` is lookup-table friendly, deduced directly from
`popcountBitOp_nonAdaptiveFriendly`. -/
theorem popcountBitOp_lookupTableFriendly : LookupTableFriendly popcountBitOp :=
  popcountBitOp_nonAdaptiveFriendly.toLookupTableFriendly

/-- Concrete `O(2 ^ (L / 2))`-space and build-work lookup-table envelope for `popcountBitOp` via
`LookupTableFriendly.atCap`. -/
theorem popcountBitOp_atCap_half :
    ∃ (a q cMax r s T w₀ nReg C : ℕ) (ops : Fin q → BitOp)
      (srcL srcX dst : Fin nReg) (code : Code (extendBitOps .standard ops none) nReg),
      1 ≤ a ∧ 1 ≤ r ∧ srcL ≠ srcX ∧ IsRegOnlyCode code ∧ ¬code.ReadsWidth ∧
      (∀ i, CompatibleAt cMax (ops i)) ∧
      ∀ L w k (x : Fin (2 ^ k)) (d : Data nReg),
        k ≤ L → max (a * L) w₀ ≤ w → d.Bounded w → d.regs srcL = k → d.regs srcX = x.val →
        let kMax := L / r + s
        cMax * (kMax + 1) < w ∧
        ((q * 2 ^ (kMax + 1) * (cMax * (kMax + 1)) : ℕ) : ℝ) ≤
          (C : ℝ) * (2 : ℝ) ^ ((1 / 2 : ℝ) * L) ∧
        ((q * 2 ^ (kMax + 1) * 2 ^ (cMax * (kMax + 1)) : ℕ) : ℝ) ≤
          (C : ℝ) * (2 : ℝ) ^ ((1 / 2 : ℝ) * L) ∧
        ∃ y, ExecWithin w (capBitOps kMax code) d y T ∧ y.regs dst = popcountBitOp k x :=
  popcountBitOp_lookupTableFriendly.atCap (by norm_num)

/-- Concrete `O(√n)` lookup-table envelope for `popcountBitOp` on `k ≤ 2 * Nat.log 2 n` via
`LookupTableFriendly.atSize`. -/
theorem popcountBitOp_atSize_sqrt :
    ∃ (a q cMax r s T w₀ nReg C : ℕ) (ops : Fin q → BitOp)
      (srcL srcX dst : Fin nReg) (code : Code (extendBitOps .standard ops none) nReg),
      1 ≤ a ∧ 1 ≤ r ∧ srcL ≠ srcX ∧ IsRegOnlyCode code ∧ ¬code.ReadsWidth ∧
      (∀ i, CompatibleAt cMax (ops i)) ∧
      ∀ n w k (x : Fin (2 ^ k)) (d : Data nReg),
        1 ≤ n → k ≤ 2 * Nat.log 2 n → max (a * (2 * Nat.log 2 n)) w₀ ≤ w →
        d.Bounded w → d.regs srcL = k → d.regs srcX = x.val →
        let kMax := (2 * Nat.log 2 n) / r + s
        cMax * (kMax + 1) < w ∧
        ((q * 2 ^ (kMax + 1) * (cMax * (kMax + 1)) : ℕ) : ℝ) ≤ (C : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) ∧
        ((q * 2 ^ (kMax + 1) * 2 ^ (cMax * (kMax + 1)) : ℕ) : ℝ) ≤ (C : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) ∧
        ∃ y, ExecWithin w (capBitOps kMax code) d y T ∧ y.regs dst = popcountBitOp k x :=
  popcountBitOp_lookupTableFriendly.atSize 2 (by norm_num : (0 : ℝ) < 1 / 2)

/-- Concrete `O(√M)` word-width lookup-table envelope for `popcountBitOp` on `k ≤ L ≤ logWidth 1 M`
via `LookupTableFriendly.atWordWidth`. -/
theorem popcountBitOp_atWordWidth_sqrt :
    ∃ (a q cMax r s T w₀ nReg C : ℕ) (ops : Fin q → BitOp)
      (srcL srcX dst : Fin nReg) (code : Code (extendBitOps .standard ops none) nReg),
      1 ≤ a ∧ 1 ≤ r ∧ srcL ≠ srcX ∧ IsRegOnlyCode code ∧ ¬code.ReadsWidth ∧
      (∀ i, CompatibleAt cMax (ops i)) ∧
      ∀ M L w k (x : Fin (2 ^ k)) (d : Data nReg),
        1 ≤ M → L ≤ logWidth 1 M → k ≤ L → max (a * L) w₀ ≤ w →
        d.Bounded w → d.regs srcL = k → d.regs srcX = x.val →
        let kMax := L / r + s
        cMax * (kMax + 1) < w ∧
        ((q * 2 ^ (kMax + 1) * (cMax * (kMax + 1)) : ℕ) : ℝ) ≤ (C : ℝ) * (M : ℝ) ^ (1 / 2 : ℝ) ∧
        ((q * 2 ^ (kMax + 1) * 2 ^ (cMax * (kMax + 1)) : ℕ) : ℝ) ≤ (C : ℝ) * (M : ℝ) ^ (1 / 2 : ℝ) ∧
        ∃ y, ExecWithin w (capBitOps kMax code) d y T ∧ y.regs dst = popcountBitOp k x :=
  popcountBitOp_lookupTableFriendly.atWordWidth 1 (by norm_num : (0 : ℝ) < 1 / 2)

/-! ## Non-vacuity separations -/

/-- `countZerosBitOp` genuinely depends on its explicit width argument `k`, even on identical
numerical values (`1`). -/
theorem countZerosBitOp_two_ne_four :
    countZerosBitOp 2 ⟨1, by decide⟩ ≠ countZerosBitOp 4 ⟨1, by decide⟩ := by
  decide

/-- Super-exponential operations violate the polynomial-in-`2 ^ (c * (k + 1))` output envelope and
cannot be `LookupTableCompatible`. -/
theorem superexp_not_lookupTableCompatible :
    ¬LookupTableCompatible (fun k _ => 2 ^ (k * k)) := by
  intro h
  obtain ⟨c, _, hlt⟩ := h.output_lt
  have hbad := hlt (2 * c + 1) ⟨0, Nat.two_pow_pos _⟩
  have hpow : (2 * c + 1) * (2 * c + 1) < c * (2 * c + 1 + 1) :=
    (Nat.pow_lt_pow_iff_right one_lt_two).mp hbad
  nlinarith

end Cslib.WordRAM.FourRussians

end

