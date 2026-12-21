/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Catalytic.ThresholdLayer.LayerExec
public import CslibFrontier.Computability.Catalytic.TransparentProgram.ZModBitwise
public import Mathlib.Data.Nat.Log
import CslibFrontier.Tactic.NatLog
import Mathlib.Tactic.Linarith

/-!
# Flat binary catalytic tape bijection over `ZMod (2 ^ k)` and bit budgets

This module defines the mixed-radix flat binary tape layout (`bankBitAddr`, `unpackBankBitAddr`),
the bit-level round-trip (`decodeBanks`, `encodeBanks`, `writeBanks`), the abstract bit-tape
executor (`evalTopBitTape`), and the minimal power-of-two bit-width budget (`minBitWidth`,
`flatBitCount_minBitWidth_le`).

## Main definitions

* `Cslib.Catalytic.bankCellCount`, `Cslib.Catalytic.flatBitCount`,
  `Cslib.Catalytic.bankBitAddr`, `Cslib.Catalytic.BankBitCoord`,
  `Cslib.Catalytic.unpackBankBitAddr`: flat catalytic tape dimensions and mixed-radix addressing.
* `Cslib.Catalytic.decodeBanks`, `Cslib.Catalytic.encodeBanks`, `Cslib.Catalytic.writeBanks`,
  `Cslib.Catalytic.evalTopBitTape`, `Cslib.Catalytic.minBitWidth`: flat binary tape bijection,
  abstract bit-tape executor, and minimal bit-width helper.

## Main results

* `Cslib.Catalytic.unpackBankBitAddr_bankBitAddr`, `Cslib.Catalytic.bankBitAddr_unpackBankBitAddr`,
  `Cslib.Catalytic.bankBitAddr_inj`: mixed-radix address round-trips and injectivity.
* `Cslib.Catalytic.decodeBanks_encodeBanks_append`, `Cslib.Catalytic.decodeBanks_writeBanks`,
  `Cslib.Catalytic.writeBanks_decodeBanks`, `Cslib.Catalytic.evalTopBitTape_eq`: bit-for-bit
  tape bijection and functional-correctness/restoration identity.
* `Cslib.Catalytic.flatBitCount_minBitWidth_le`: explicit polynomial catalytic bit-budget bound.
-/

public section

namespace Cslib.Catalytic

/-- Total number of `ZMod (2 ^ k)` catalytic cells allocated across all levels `0..d` and gates
`0..numGates-1` (`2 ^ k + 2` cells per `(ℓ, g)`: `out`, `sum`, and `tbl[0..2^k-1]`). -/
@[expose] def bankCellCount (d numGates k : ℕ) : ℕ :=
  (d + 1) * numGates * (2 ^ k + 2)

/-- Total catalytic tape bits allocated for `LayerBankState d numGates (2 ^ k)`. -/
@[expose] def flatBitCount (d numGates k : ℕ) : ℕ :=
  bankCellCount d numGates k * k

/-- Flat bit offset `((ℓ * numGates + g) * (2 ^ k + 2) + slot) * k + b` on a binary catalytic
tape, where `slot = 0` is `out`, `slot = 1` is `sum`, and `slot = 2 + y.val` is `tbl ... y`. -/
@[expose] def bankBitAddr (numGates k ℓ g slot b : ℕ) : ℕ :=
  ((ℓ * numGates + g) * (2 ^ k + 2) + slot) * k + b

/-- Unpacked mixed-radix coordinates `(level, gate, slot, bit)` of a flat catalytic bit
tape address. -/
structure BankBitCoord where
  /-- Circuit layer level `ℓ`. -/
  level : ℕ
  /-- Gate index `g`. -/
  gate : ℕ
  /-- Cell slot (`0` for `out`, `1` for `sum`, `2 + y.val` for `tbl ... y`). -/
  slot : ℕ
  /-- Bit position `b` within the `k`-bit `ZMod (2 ^ k)` cell. -/
  bit : ℕ
  deriving DecidableEq

/-- Unpack a flat bit address `idx` into its mixed-radix coordinates
`(level, gate, slot, bit)` for `numGates` gates and `k`-bit cells. -/
@[expose] def unpackBankBitAddr (numGates k idx : ℕ) : BankBitCoord :=
  let q1 := idx / k
  let q2 := q1 / (2 ^ k + 2)
  { level := q2 / numGates
    gate := q2 % numGates
    slot := q1 % (2 ^ k + 2)
    bit := idx % k }

theorem bankBitAddr_lt {d numGates k ℓ g slot b : ℕ}
    (hℓ : ℓ < d + 1) (hg : g < numGates) (hslot : slot < 2 ^ k + 2) (hb : b < k) :
    bankBitAddr numGates k ℓ g slot b < flatBitCount d numGates k := by
  unfold bankBitAddr flatBitCount bankCellCount
  have h1 : ℓ * numGates + g < (d + 1) * numGates := by nlinarith
  have h2 : (ℓ * numGates + g) * (2 ^ k + 2) + slot < (d + 1) * numGates * (2 ^ k + 2) := by
    nlinarith
  nlinarith

theorem unpackBankBitAddr_lt {d numGates k idx : ℕ} (h : idx < flatBitCount d numGates k) :
    let c := unpackBankBitAddr numGates k idx
    c.level < d + 1 ∧ c.gate < numGates ∧ c.slot < 2 ^ k + 2 ∧ c.bit < k := by
  have hk : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    simp [flatBitCount, hk0] at h
  have hnum : 0 < numGates := by
    by_contra h0
    have hn0 : numGates = 0 := by omega
    simp [flatBitCount, bankCellCount, hn0] at h
  have hq1 : idx / k < (d + 1) * numGates * (2 ^ k + 2) :=
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h)
  have hq2 : idx / k / (2 ^ k + 2) < (d + 1) * numGates :=
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hq1)
  refine ⟨Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hq2),
    Nat.mod_lt _ hnum, Nat.mod_lt _ (Nat.succ_pos _), Nat.mod_lt _ hk⟩

theorem unpackBankBitAddr_bankBitAddr {numGates k ℓ g slot b : ℕ}
    (hg : g < numGates) (hslot : slot < 2 ^ k + 2) (hb : b < k) :
    unpackBankBitAddr numGates k (bankBitAddr numGates k ℓ g slot b) = ⟨ℓ, g, slot, b⟩ := by
  have hk : 0 < k := by omega
  have hnum : 0 < numGates := by omega
  have hspos : 0 < 2 ^ k + 2 := by omega
  have hmod_b : bankBitAddr numGates k ℓ g slot b % k = b := by
    unfold bankBitAddr
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb]
  have hdiv_b : bankBitAddr numGates k ℓ g slot b / k =
      (ℓ * numGates + g) * (2 ^ k + 2) + slot := by
    unfold bankBitAddr
    rw [Nat.mul_comm _ k, Nat.mul_add_div hk, Nat.div_eq_of_lt hb, Nat.add_zero]
  have hmod_slot : ((ℓ * numGates + g) * (2 ^ k + 2) + slot) % (2 ^ k + 2) = slot := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hslot]
  have hdiv_slot : ((ℓ * numGates + g) * (2 ^ k + 2) + slot) / (2 ^ k + 2) = ℓ * numGates + g := by
    rw [Nat.mul_comm _ (2 ^ k + 2), Nat.mul_add_div hspos, Nat.div_eq_of_lt hslot, Nat.add_zero]
  have hmod_g : (ℓ * numGates + g) % numGates = g := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hg]
  have hdiv_g : (ℓ * numGates + g) / numGates = ℓ := by
    rw [Nat.mul_comm ℓ numGates, Nat.mul_add_div hnum, Nat.div_eq_of_lt hg, Nat.add_zero]
  simp only [unpackBankBitAddr, hmod_b, hdiv_b, hmod_slot, hdiv_slot, hmod_g, hdiv_g]

theorem bankBitAddr_unpackBankBitAddr (numGates k idx : ℕ) :
    let c := unpackBankBitAddr numGates k idx
    bankBitAddr numGates k c.level c.gate c.slot c.bit = idx := by
  dsimp only [unpackBankBitAddr, bankBitAddr]
  set q1 := idx / k
  set q2 := q1 / (2 ^ k + 2)
  have hdm1 : k * q1 + idx % k = idx := Nat.div_add_mod idx k
  have hdm2 : (2 ^ k + 2) * q2 + q1 % (2 ^ k + 2) = q1 := Nat.div_add_mod q1 (2 ^ k + 2)
  have hdm3 : numGates * (q2 / numGates) + q2 % numGates = q2 := Nat.div_add_mod q2 numGates
  calc ((q2 / numGates * numGates + q2 % numGates) * (2 ^ k + 2) + q1 % (2 ^ k + 2)) * k +
        idx % k
      = ((numGates * (q2 / numGates) + q2 % numGates) * (2 ^ k + 2) + q1 % (2 ^ k + 2)) * k +
          idx % k := by rw [Nat.mul_comm (q2 / numGates) numGates]
    _ = (q2 * (2 ^ k + 2) + q1 % (2 ^ k + 2)) * k + idx % k := by rw [hdm3]
    _ = ((2 ^ k + 2) * q2 + q1 % (2 ^ k + 2)) * k + idx % k := by rw [Nat.mul_comm q2 (2 ^ k + 2)]
    _ = q1 * k + idx % k := by rw [hdm2]
    _ = k * q1 + idx % k := by rw [Nat.mul_comm q1 k]
    _ = idx := hdm1

theorem bankBitAddr_inj {numGates k ℓ₁ g₁ slot₁ b₁ ℓ₂ g₂ slot₂ b₂ : ℕ}
    (hg₁ : g₁ < numGates) (hslot₁ : slot₁ < 2 ^ k + 2) (hb₁ : b₁ < k)
    (hg₂ : g₂ < numGates) (hslot₂ : slot₂ < 2 ^ k + 2) (hb₂ : b₂ < k)
    (h : bankBitAddr numGates k ℓ₁ g₁ slot₁ b₁ = bankBitAddr numGates k ℓ₂ g₂ slot₂ b₂) :
    ℓ₁ = ℓ₂ ∧ g₁ = g₂ ∧ slot₁ = slot₂ ∧ b₁ = b₂ := by
  have hu := congrArg (unpackBankBitAddr numGates k) h
  rw [unpackBankBitAddr_bankBitAddr hg₁ hslot₁ hb₁,
    unpackBankBitAddr_bankBitAddr hg₂ hslot₂ hb₂] at hu
  cases hu
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Decode a flat catalytic bit tape `cat : List Bool` into a `LayerBankState d numGates (2 ^ k)`
via `ofBits`. -/
@[expose] def decodeBanks (d numGates k : ℕ) (cat : List Bool) :
    LayerBankState d numGates (2 ^ k) where
  out ℓ g := ofBits fun b => cat.getD (bankBitAddr numGates k ℓ.val g.val 0 b.val) false
  sum ℓ g := ofBits fun b => cat.getD (bankBitAddr numGates k ℓ.val g.val 1 b.val) false
  tbl ℓ g y := ofBits fun b => cat.getD (bankBitAddr numGates k ℓ.val g.val (2 + y.val) b.val) false

/-- Encode a `LayerBankState d numGates (2 ^ k)` into its exact flat `flatBitCount d numGates k`-bit
list via `toBits`. -/
@[expose] def encodeBanks (d numGates k : ℕ) (st : LayerBankState d numGates (2 ^ k)) :
    List Bool :=
  List.ofFn fun idx : Fin (flatBitCount d numGates k) =>
    let c := unpackBankBitAddr numGates k idx.val
    let hc := unpackBankBitAddr_lt idx.isLt
    let cell : ZMod (2 ^ k) :=
      if c.slot = 0 then st.out ⟨c.level, hc.1⟩ ⟨c.gate, hc.2.1⟩
      else if c.slot = 1 then st.sum ⟨c.level, hc.1⟩ ⟨c.gate, hc.2.1⟩
      else st.tbl ⟨c.level, hc.1⟩ ⟨c.gate, hc.2.1⟩ ((c.slot - 2 : ℕ) : ZMod (2 ^ k))
    toBits cell ⟨c.bit, hc.2.2.2⟩

/-- Overwrite the first `flatBitCount d numGates k` bits of `cat` with `encodeBanks st`, preserving
any trailing bits `cat.drop (flatBitCount d numGates k)` verbatim. -/
@[expose] def writeBanks (d numGates k : ℕ) (st : LayerBankState d numGates (2 ^ k))
    (cat : List Bool) : List Bool :=
  encodeBanks d numGates k st ++ cat.drop (flatBitCount d numGates k)

@[simp] theorem length_encodeBanks (d numGates k : ℕ)
    (st : LayerBankState d numGates (2 ^ k)) :
    (encodeBanks d numGates k st).length = flatBitCount d numGates k := by
  simp [encodeBanks]

/-- Length of `writeBanks d numGates k st cat`: equals `max (flatBitCount d numGates k) cat.length`
(and in particular `cat.length` whenever `flatBitCount d numGates k ≤ cat.length`). -/
@[simp] theorem length_writeBanks (d numGates k : ℕ) (st : LayerBankState d numGates (2 ^ k))
    (cat : List Bool) :
    (writeBanks d numGates k st cat).length = max (flatBitCount d numGates k) cat.length := by
  simp only [writeBanks, List.length_append, length_encodeBanks, List.length_drop]
  omega

/-- Bit-level specification of `encodeBanks`: reading `encodeBanks d numGates k st ++ tail` at
`bankBitAddr numGates k ℓ g slot b` yields bit `b` of the corresponding cell of `st`. -/
theorem getD_encodeBanks_append_bankBitAddr {d numGates k ℓ g slot b : ℕ}
    (st : LayerBankState d numGates (2 ^ k)) (tail : List Bool)
    (hℓ : ℓ < d + 1) (hg : g < numGates) (hslot : slot < 2 ^ k + 2) (hb : b < k) :
    (encodeBanks d numGates k st ++ tail).getD (bankBitAddr numGates k ℓ g slot b) false =
      toBits
        (if slot = 0 then st.out ⟨ℓ, hℓ⟩ ⟨g, hg⟩
         else if slot = 1 then st.sum ⟨ℓ, hℓ⟩ ⟨g, hg⟩
         else st.tbl ⟨ℓ, hℓ⟩ ⟨g, hg⟩ ((slot - 2 : ℕ) : ZMod (2 ^ k)))
        ⟨b, hb⟩ := by
  have hlt : bankBitAddr numGates k ℓ g slot b < flatBitCount d numGates k :=
    bankBitAddr_lt hℓ hg hslot hb
  have hltE : bankBitAddr numGates k ℓ g slot b < (encodeBanks d numGates k st).length := by
    rw [length_encodeBanks]
    exact hlt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_append]; omega),
    Option.getD_some, List.getElem_append_left hltE]
  simp only [encodeBanks, List.getElem_ofFn, unpackBankBitAddr_bankBitAddr hg hslot hb]

/-- Decoding `encodeBanks st ++ tail` recovers `st` identically. -/
theorem decodeBanks_encodeBanks_append (d numGates k : ℕ)
    (st : LayerBankState d numGates (2 ^ k)) (tail : List Bool) :
    decodeBanks d numGates k (encodeBanks d numGates k st ++ tail) = st := by
  have : NeZero (2 ^ k) := ⟨(Nat.two_pow_pos k).ne'⟩
  have hcell : ∀ {s : ℕ} (hs : s < 2 ^ k + 2) (ℓ : Fin (d + 1)) (g : Fin numGates)
      (v : ZMod (2 ^ k)),
      (if s = 0 then st.out ℓ g else if s = 1 then st.sum ℓ g
        else st.tbl ℓ g ((s - 2 : ℕ) : ZMod (2 ^ k))) = v →
      ofBits (fun b : Fin k =>
        (encodeBanks d numGates k st ++ tail).getD
          (bankBitAddr numGates k ℓ.val g.val s b.val) false) = v := by
    intro s hs ℓ g v hv
    have hbits : (fun b : Fin k =>
        (encodeBanks d numGates k st ++ tail).getD
          (bankBitAddr numGates k ℓ.val g.val s b.val) false) = toBits v := by
      funext b
      rw [getD_encodeBanks_append_bankBitAddr st tail ℓ.isLt g.isLt hs b.isLt, hv]
    rw [hbits, ofBits_toBits]
  ext ℓ g y
  · exact hcell (Nat.succ_pos _) ℓ g (st.out ℓ g) rfl
  · exact hcell (Nat.lt_add_left _ (by decide)) ℓ g (st.sum ℓ g) rfl
  · have hy : y.val < 2 ^ k := ZMod.val_lt y
    exact hcell (by omega) ℓ g (st.tbl ℓ g y) (by
      simp only [show 2 + y.val ≠ 0 by omega, show 2 + y.val ≠ 1 by omega, ↓reduceIte,
        Nat.add_sub_cancel_left, ZMod.natCast_zmod_val])

/-- Decoding `writeBanks d numGates k st cat` recovers `st` identically. -/
theorem decodeBanks_writeBanks (d numGates k : ℕ)
    (st : LayerBankState d numGates (2 ^ k)) (cat : List Bool) :
    decodeBanks d numGates k (writeBanks d numGates k st cat) = st :=
  decodeBanks_encodeBanks_append d numGates k st _

/-- Writing back `decodeBanks d numGates k cat` restores any catalytic bit tape `cat` of length
`≥ flatBitCount d numGates k` **bit-for-bit**. -/
theorem writeBanks_decodeBanks (d numGates k : ℕ) (cat : List Bool)
    (hcat : flatBitCount d numGates k ≤ cat.length) :
    writeBanks d numGates k (decodeBanks d numGates k cat) cat = cat := by
  have hlen : (writeBanks d numGates k (decodeBanks d numGates k cat) cat).length = cat.length := by
    rw [length_writeBanks]
    omega
  unfold writeBanks at hlen ⊢
  refine List.ext_getElem hlen fun idx h1 h2 => ?_
  by_cases hlt : idx < flatBitCount d numGates k
  · have hlt' : idx < (encodeBanks d numGates k (decodeBanks d numGates k cat)).length := by
      rw [length_encodeBanks]
      exact hlt
    rw [List.getElem_append_left hlt']
    simp only [encodeBanks, List.getElem_ofFn]
    have hidx : bankBitAddr numGates k (unpackBankBitAddr numGates k idx).level
        (unpackBankBitAddr numGates k idx).gate (unpackBankBitAddr numGates k idx).slot
        (unpackBankBitAddr numGates k idx).bit = idx :=
      bankBitAddr_unpackBankBitAddr numGates k idx
    have hslot_lt : (unpackBankBitAddr numGates k idx).slot < 2 ^ k + 2 :=
      (unpackBankBitAddr_lt hlt).2.2.1
    split_ifs with hs0 hs1
    · simp only [decodeBanks, toBits_ofBits]
      rw [← hs0, hidx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
    · simp only [decodeBanks, toBits_ofBits]
      rw [← hs1, hidx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
    · have hsub_lt : (unpackBankBitAddr numGates k idx).slot - 2 < 2 ^ k := by omega
      have hval : (((unpackBankBitAddr numGates k idx).slot - 2 : ℕ) : ZMod (2 ^ k)).val =
          (unpackBankBitAddr numGates k idx).slot - 2 :=
        ZMod.val_natCast_of_lt hsub_lt
      simp only [decodeBanks, toBits_ofBits, hval]
      rw [show 2 + ((unpackBankBitAddr numGates k idx).slot - 2) =
          (unpackBankBitAddr numGates k idx).slot by omega,
        hidx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
  · have hge : (encodeBanks d numGates k (decodeBanks d numGates k cat)).length ≤ idx := by
      rw [length_encodeBanks]
      omega
    rw [List.getElem_append_right hge, List.getElem_drop]
    congr 1
    rw [length_encodeBanks]
    omega

/-- Abstract functional executor on a flat binary catalytic tape `cat : List Bool` over
`ZMod (2 ^ k)` (decodes `cat` into `LayerBankState`, runs `evalTopBank`, and writes back); this is
a pure Lean function, not a space-bounded machine (machine compilation is tracked in `#473`). -/
@[expose] def evalTopBitTape (C : SymLayerCircuit) (k : ℕ) (x : Fin C.numInputs → Bool)
    (outGate : Fin C.numGates) (cat : List Bool) : Bool × List Bool :=
  let res := evalTopBank (N := 2 ^ k) C x outGate (decodeBanks C.maxDepth C.numGates k cat)
  (res.1, writeBanks C.maxDepth C.numGates k res.2 cat)

/-- Functional-correctness and catalytic-tape restoration identity for the abstract executor
`evalTopBitTape`: for `k ≥ 1`, `C.maxFanIn < 2 ^ k`, arbitrary input `x`, any gate `outGate`, and
any binary catalytic tape `cat` of length `≥ flatBitCount C.maxDepth C.numGates k`,
`evalTopBitTape C k x outGate cat = (C.evalGate x outGate, cat)`. Not a `CL` / catalytic-space,
time, or uniformity bound; compilation to a space-bounded machine is tracked in `#473`. -/
theorem evalTopBitTape_eq (C : SymLayerCircuit) {k : ℕ} (hk : 1 ≤ k) (hm : C.maxFanIn < 2 ^ k)
    (x : Fin C.numInputs → Bool) (outGate : Fin C.numGates) (cat : List Bool)
    (hcat : flatBitCount C.maxDepth C.numGates k ≤ cat.length) :
    evalTopBitTape C k x outGate cat = (C.evalGate x outGate, cat) := by
  have h2 : 2 ≤ 2 ^ k := by nat_log
  unfold evalTopBitTape
  rw [evalTopBank_eq C h2 hm x outGate (decodeBanks C.maxDepth C.numGates k cat)]
  exact Prod.ext rfl (writeBanks_decodeBanks C.maxDepth C.numGates k cat hcat)

/-- Minimal power-of-two bit width `k = ⌊log₂ m⌋ + 1` satisfying `1 ≤ k` and `m < 2 ^ k`. -/
@[expose] def minBitWidth (m : ℕ) : ℕ :=
  Nat.log 2 m + 1

theorem one_le_minBitWidth (m : ℕ) : 1 ≤ minBitWidth m :=
  Nat.succ_le_succ (Nat.zero_le _)

theorem lt_two_pow_minBitWidth (m : ℕ) : m < 2 ^ minBitWidth m :=
  Nat.lt_pow_succ_log_self (by decide) m

theorem two_pow_minBitWidth_le (m : ℕ) : 2 ^ minBitWidth m ≤ 2 * m + 2 := by
  unfold minBitWidth
  rcases eq_or_ne m 0 with rfl | hne
  · decide
  · nat_log

/-- Explicit catalytic bit-budget bound at `k = minBitWidth m`:
`flatBitCount d s (minBitWidth m) ≤ (d + 1) * s * (2 * m + 4) * (Nat.log 2 m + 1)`
(polynomial in `s, m` for `d = O(log n)`). -/
theorem flatBitCount_minBitWidth_le (d s m : ℕ) :
    flatBitCount d s (minBitWidth m) ≤ (d + 1) * s * (2 * m + 4) * (Nat.log 2 m + 1) := by
  unfold flatBitCount bankCellCount
  have hpow := two_pow_minBitWidth_le m
  have h1 : (d + 1) * s * (2 ^ minBitWidth m + 2) ≤ (d + 1) * s * (2 * m + 4) :=
    Nat.mul_le_mul_left _ (by omega)
  exact Nat.mul_le_mul_right _ h1

end Cslib.Catalytic
