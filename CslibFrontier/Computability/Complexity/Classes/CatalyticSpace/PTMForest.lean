/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.CPrL
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.EulerTour
public import CslibFrontier.Computability.Machines.Turing.MultiTape.OutputSummary
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Native catalytic PTM configuration forest and tree-indexed transition matrix

Connects a native `(k + 1)`-tape fair-coin catalytic machine `M : MultiTapePTM (k + 1) Bool State`
to the reversible Euler-tour framework (`LocalCatForest` in `EulerTour.lean`) and exact integer /
`ZMod (2 ^ m)` matrix powering ([KouckyMertzPyneSami2025], arXiv:2504.08444v1):

1. **Mixed-radix clean-configuration codec** (`ptmWCard`, `packW`, `wState`, `wOut`, `wInPos`,
   `wCatPos`, `wTapes`, `encodeCleanCfg`, `encodeCatTape`, `encodeVertex`): encodes all clean state,
   output summary (`Turing.OutputSummary`), input head, catalytic head position in `[-1, c]`, and
   `k` clean work tapes on `[-s, s]` into `Fin (ptmWCard k (Fintype.card State) n s c)` using pure
   integer arithmetic (`packTuple`, `unpackTuple`, `readCleanDigit`, `writeCleanDigit`) directly
   reusable inside a `CatalyticStepMachine`.
2. **Functional 0-coin forest (`ptmForest`)**: defines the `LocalCatForest` induced by coin `false`
   of `M` (mapping halted configurations to the virtual super-root `(none, τ)`), proves step
   tracking (`ptmStepCode_tracks_stepCoins`), forward-reachable containment in `treeFinset τ`
   (`encodeVertex_mem_treeFinset`), and pigeonhole halting within `< K` steps on any
   small tree `|treeFinset τ| < K` (`halted_of_small_tree`).
3. **Bounded-unwind rank oracle and exact tree matrix (`boundedRank`, `ptmTreeMatrix`)**: indexes
   the `(K + 1) × (K + 1)` `{0, 1, 2}`-valued transition matrix by Euler-tour pre-order rank using
   only `≤ 2 * K` backward `tourPrev` steps (restorable globally via `tourNext_iterate_tourPrev`
   even on unreachable rows), and proves:
   * `(ptmTreeMatrix ^ L) i_start (Fin.last K) = catalyticAcceptCoins M w τ (L - 1)` for
     `L = 2 ^ Nat.clog 2 (K + 1)` (`ptmTreeMatrix_pow_eq_catalyticAcceptCoins`),
   * `a ∈ A ↔ 2 ^ (L - 2) < (ptmTreeMatrix ^ L) i_start (Fin.last K)` under `DecidesCatalyticallyPr`
     (`mem_iff_ptmTreeMatrix_threshold`),
   * exact `ZMod (2 ^ bitW)` agreement (`zmod_ptmTreeMatrix_pow_val`) and bit-streaming threshold
     characterization (`two_pow_lt_iff_testBit`).

## References

* [M. Koucký, I. Mertz, E. Pyne, S. Sami, *Collapsing Catalytic Classes*, arXiv:2504.08444v1,
  2025][KouckyMertzPyneSami2025]
-/

public section

namespace Cslib.Complexity.CatalyticStep

open Cslib.Complexity Matrix
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeMachine

/-! ### Base-3 clean-tape and fixed-arity mixed-radix tuple codecs -/

/-- Code `Option Bool` into `{0, 1, 2}`. -/
@[expose] def optBoolNat : Option Bool → ℕ
  | none => 0
  | some false => 1
  | some true => 2

/-- Decode `{0, 1, 2}` to `Option Bool`. -/
@[expose] def natOptBool : ℕ → Option Bool
  | 0 => none
  | 1 => some false
  | _ => some true

@[simp] theorem natOptBool_optBoolNat (o : Option Bool) : natOptBool (optBoolNat o) = o := by
  rcases o with _ | _ | _ <;> rfl

theorem optBoolNat_lt_three (o : Option Bool) : optBoolNat o < 3 := by
  rcases o with _ | _ | _ <;> decide

/-- Number of base-3 clean-tape contents over window `[-s, s]` (`2 * s + 1` cells). -/
@[expose] def pow3Window (s : ℕ) : ℕ :=
  3 ^ (2 * s + 1)

/-- Radix per clean work tape: head position in `[0, 2 * s]` paired with `3 ^ (2 * s + 1)` tape
contents. -/
@[expose] def cleanTapeBase (s : ℕ) : ℕ :=
  (2 * s + 1) * pow3Window s

theorem pow3Window_pos (s : ℕ) : 0 < pow3Window s :=
  Nat.pow_pos (by decide)

theorem cleanTapeBase_pos (s : ℕ) : 0 < cleanTapeBase s :=
  Nat.mul_pos (Nat.succ_pos _) (pow3Window_pos s)

theorem two_mul_add_one_le_size_pow3Window (s : ℕ) : 2 * s + 1 < (pow3Window s).size := by
  have h1 : 2 ^ (2 * s + 1) ≤ pow3Window s := Nat.pow_le_pow_left (by decide) _
  have h2 : 2 ^ (2 * s + 1) < 2 ^ (pow3Window s).size :=
    lt_of_le_of_lt h1 (Nat.lt_size_self _)
  exact (Nat.pow_lt_pow_iff_right (by decide)).mp h2

/-- Pack `(pos, content)` of one clean tape into `Fin (cleanTapeBase s)`. -/
@[expose] def packCleanTape (s pos content : ℕ) : ℕ :=
  pos + (2 * s + 1) * content

/-- Unpack clean head position in `0 .. 2 * s`. -/
@[expose] def unpackCleanPos (s code : ℕ) : ℕ :=
  code % (2 * s + 1)

/-- Unpack base-3 tape contents. -/
@[expose] def unpackCleanContent (s code : ℕ) : ℕ :=
  code / (2 * s + 1)

theorem packCleanTape_lt {s pos content : ℕ} (hp : pos < 2 * s + 1) (hc : content < pow3Window s) :
    packCleanTape s pos content < cleanTapeBase s := by
  unfold packCleanTape cleanTapeBase
  nlinarith

theorem unpackCleanPos_pack {s pos content : ℕ} (hp : pos < 2 * s + 1) :
    unpackCleanPos s (packCleanTape s pos content) = pos := by
  unfold unpackCleanPos packCleanTape
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp]

theorem unpackCleanContent_pack {s pos content : ℕ} (hp : pos < 2 * s + 1) :
    unpackCleanContent s (packCleanTape s pos content) = content := by
  unfold unpackCleanContent packCleanTape
  rw [Nat.add_mul_div_left _ _ (Nat.succ_pos _), Nat.div_eq_of_lt hp, Nat.zero_add]

/-- Read base-3 digit at position `pos` from `content`. -/
@[expose] def readCleanDigit (content pos : ℕ) : ℕ :=
  (content / 3 ^ pos) % 3

/-- Update base-3 digit at position `pos` of `content` to `newDig` (using `3 ^ pos`). -/
@[expose] def writeCleanDigit (content pos newDig : ℕ) : ℕ :=
  content + newDig * 3 ^ pos - ((content / 3 ^ pos) % 3) * 3 ^ pos

/-- Encode tape contents `t : ℤ → Option Bool` on window `[-s, s]` into a base-3 integer. -/
@[expose] def encodeTapeContent (s : ℕ) (t : ℤ → Option Bool) : ℕ :=
  ∑ j : Fin (2 * s + 1), optBoolNat (t ((j.val : ℤ) - s)) * 3 ^ j.val

private theorem sum_base3_lt : ∀ (m : ℕ) (d : ℕ → ℕ), (∀ j < m, d j < 3) →
    ∑ j ∈ Finset.range m, d j * 3 ^ j < 3 ^ m
  | 0, _, _ => by simp
  | m + 1, d, hd => by
    rw [Finset.sum_range_succ, pow_succ]
    have h1 := sum_base3_lt m d (fun j hj => hd j (by omega))
    have h2 : d m ≤ 2 := by have := hd m (Nat.lt_succ_self m); omega
    have h3 : d m * 3 ^ m ≤ 2 * 3 ^ m := Nat.mul_le_mul_right _ h2
    omega

theorem encodeTapeContent_lt (s : ℕ) (t : ℤ → Option Bool) :
    encodeTapeContent s t < pow3Window s := by
  unfold encodeTapeContent pow3Window
  rw [Fin.sum_univ_eq_sum_range (fun j => optBoolNat (t ((j : ℤ) - s)) * 3 ^ j)]
  exact sum_base3_lt (2 * s + 1) _ fun _ _ => optBoolNat_lt_three _

private theorem readDigit_sum_base3 (m : ℕ) (d : ℕ → ℕ) (hd : ∀ j < m, d j < 3)
    {p : ℕ} (hp : p < m) :
    ((∑ j ∈ Finset.range m, d j * 3 ^ j) / 3 ^ p) % 3 = d p := by
  have hsplit : Finset.range m = Finset.range p ∪ (Finset.Ico p m) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range p) (Finset.Ico p m) :=
    Finset.disjoint_left.mpr fun j h1 h2 => by
      simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2
      omega
  have hlo : ∑ j ∈ Finset.range p, d j * 3 ^ j < 3 ^ p :=
    sum_base3_lt p d (fun j hj => hd j (by omega))
  have hhi_split : Finset.Ico p m = insert p (Finset.Ico (p + 1) m) := by
    ext j
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  have hp_not : p ∉ Finset.Ico (p + 1) m := by simp
  have hdiv_tail : 3 ^ (p + 1) ∣ ∑ j ∈ Finset.Ico (p + 1) m, d j * 3 ^ j := by
    refine Finset.dvd_sum fun j hj => ?_
    have hjge : p + 1 ≤ j := (Finset.mem_Ico.mp hj).1
    exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 3 hjge) _
  obtain ⟨q, hq⟩ := hdiv_tail
  rw [hsplit, Finset.sum_union hdisj, hhi_split, Finset.sum_insert hp_not, hq, pow_succ]
  have hre : (∑ j ∈ Finset.range p, d j * 3 ^ j) + (d p * 3 ^ p + 3 ^ p * 3 * q) =
      (∑ j ∈ Finset.range p, d j * 3 ^ j) + 3 ^ p * (d p + 3 * q) := by ring
  rw [hre, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hlo, Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hd p hp)]

theorem readCleanDigit_encodeTapeContent (s : ℕ) (t : ℤ → Option Bool) {p : ℕ}
    (hp : p < 2 * s + 1) :
    readCleanDigit (encodeTapeContent s t) p = optBoolNat (t ((p : ℤ) - s)) := by
  unfold readCleanDigit encodeTapeContent
  rw [Fin.sum_univ_eq_sum_range (fun j => optBoolNat (t ((j : ℤ) - s)) * 3 ^ j)]
  exact readDigit_sum_base3 (2 * s + 1) _ (fun _ _ => optBoolNat_lt_three _) hp

theorem writeCleanDigit_encodeTapeContent (s : ℕ) (t : ℤ → Option Bool) {p : ℕ}
    (hp : p < 2 * s + 1) (sym : Option Bool) :
    writeCleanDigit (encodeTapeContent s t) p (optBoolNat sym) =
      encodeTapeContent s (Function.update t ((p : ℤ) - s) sym) := by
  unfold writeCleanDigit
  rw [show ((encodeTapeContent s t / 3 ^ p) % 3) = optBoolNat (t ((p : ℤ) - s)) from
    readCleanDigit_encodeTapeContent s t hp]
  let fp : Fin (2 * s + 1) := ⟨p, hp⟩
  have h1 : encodeTapeContent s t =
      optBoolNat (t ((p : ℤ) - s)) * 3 ^ p +
        ∑ j ∈ Finset.univ.erase fp, optBoolNat (t ((j.val : ℤ) - s)) * 3 ^ j.val := by
    unfold encodeTapeContent
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ fp)]
  have h2 : encodeTapeContent s (Function.update t ((p : ℤ) - s) sym) =
      optBoolNat sym * 3 ^ p +
        ∑ j ∈ Finset.univ.erase fp, optBoolNat (t ((j.val : ℤ) - s)) * 3 ^ j.val := by
    unfold encodeTapeContent
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ fp)]
    simp only [fp, Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hne : ((j.val : ℤ) - s) ≠ ((p : ℤ) - s) := by
      intro heq
      exact (Finset.mem_erase.mp hj).1 (Fin.ext (by change j.val = p; omega))
    rw [Function.update_of_ne hne]
  rw [h1, h2]
  set a := optBoolNat (t ((p : ℤ) - s)) * 3 ^ p
  set b := optBoolNat sym * 3 ^ p
  set rest := ∑ j ∈ Finset.univ.erase fp, optBoolNat (t ((j.val : ℤ) - s)) * 3 ^ j.val
  omega

/-- Pack a fixed-arity `k`-tuple of natural numbers in base `base`. -/
@[expose] def packTuple (base : ℕ) : ∀ k : ℕ, (Fin k → ℕ) → ℕ
  | 0, _ => 0
  | k + 1, f => f 0 + base * packTuple base k (fun i => f i.succ)

/-- Unpack a fixed-arity `k`-tuple of natural numbers in base `base`. -/
@[expose] def unpackTuple (base : ℕ) : ∀ k : ℕ, ℕ → Fin k → ℕ
  | 0, _, i => i.elim0
  | k + 1, code, i => Fin.cases (code % base) (fun j => unpackTuple base k (code / base) j) i

theorem packTuple_lt {base : ℕ} (hbase : 0 < base) :
    ∀ {k : ℕ} {f : Fin k → ℕ}, (∀ i, f i < base) → packTuple base k f < base ^ k
  | 0, _, _ => by simp [packTuple]
  | k + 1, f, hf => by
    simp only [packTuple, pow_succ']
    have h0 := hf 0
    have ih := packTuple_lt hbase (f := fun i => f i.succ) (fun i => hf i.succ)
    nlinarith

theorem unpackTuple_packTuple {base : ℕ} (hbase : 0 < base) :
    ∀ {k : ℕ} {f : Fin k → ℕ}, (∀ i, f i < base) →
      ∀ i : Fin k, unpackTuple base k (packTuple base k f) i = f i
  | 0, _, _, i => i.elim0
  | k + 1, f, hf, i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [unpackTuple, packTuple, Fin.cases_zero, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (hf 0)]
    · simp only [unpackTuple, packTuple, Fin.cases_succ,
        Nat.add_mul_div_left _ _ hbase, Nat.div_eq_of_lt (hf 0), Nat.zero_add]
      exact unpackTuple_packTuple hbase (fun l => hf l.succ) j

theorem packTuple_ext {base : ℕ} (hbase : 0 < base) {k : ℕ} {f g : Fin k → ℕ}
    (hf : ∀ i, f i < base) (hg : ∀ i, g i < base)
    (heq : packTuple base k f = packTuple base k g) : f = g := by
  funext i
  rw [← unpackTuple_packTuple hbase hf i, heq, unpackTuple_packTuple hbase hg i]

/-! ### Full clean-configuration mixed-radix codec -/

/-- Cardinality of the mixed-radix clean-configuration space for `k` clean tapes, `cardS` control
states, input length `n`, clean window `s`, and catalytic length `c`. -/
@[expose] def ptmWCard (k cardS n s c : ℕ) : ℕ :=
  (cardS + 1) * 3 * (n + 2) * (c + 2) * (cleanTapeBase s) ^ k

theorem ptmWCard_pos (k cardS n s c : ℕ) : 0 < ptmWCard k cardS n s c := by
  unfold ptmWCard
  have hb := Nat.pow_pos (cleanTapeBase_pos s) (n := k)
  positivity

/-- Pack `(stCode, outCode, inPos, catPos, tapesCode)` LSB-first into `Fin (ptmWCard ...)`. -/
@[expose] def packW (cardS n c stCode outCode inPos catPos tapesCode : ℕ) : ℕ :=
  stCode + (cardS + 1) * (outCode + 3 * (inPos + (n + 2) * (catPos + (c + 2) * tapesCode)))

/-- Extract control state code (`0` = halted, `q + 1` = active state `q`). -/
@[expose] def wState (cardS code : ℕ) : ℕ :=
  code % (cardS + 1)

/-- Extract `OutputSummary` code in `{0, 1, 2}` (`1` = `[true]`). -/
@[expose] def wOut (cardS code : ℕ) : ℕ :=
  (code / (cardS + 1)) % 3

/-- Extract input head position in `0 .. n + 1`. -/
@[expose] def wInPos (cardS n code : ℕ) : ℕ :=
  (code / ((cardS + 1) * 3)) % (n + 2)

/-- Extract shifted catalytic head position in `0 .. c + 1` (representing
`catPos - 1 ∈ [-1, c]`). -/
@[expose] def wCatPos (cardS n c code : ℕ) : ℕ :=
  (code / ((cardS + 1) * 3 * (n + 2))) % (c + 2)

/-- Extract packed clean-tapes integer in `0 .. (cleanTapeBase s)^k - 1`. -/
@[expose] def wTapes (cardS n c code : ℕ) : ℕ :=
  code / ((cardS + 1) * 3 * (n + 2) * (c + 2))

theorem packW_lt {k cardS n s c st out ip cp tp : ℕ}
    (hst : st < cardS + 1) (hout : out < 3) (hip : ip < n + 2) (hcp : cp < c + 2)
    (htp : tp < (cleanTapeBase s) ^ k) :
    packW cardS n c st out ip cp tp < ptmWCard k cardS n s c := by
  unfold packW ptmWCard
  have h1 : cp + (c + 2) * tp < (c + 2) * (cleanTapeBase s) ^ k := by nlinarith
  have h2 : ip + (n + 2) * (cp + (c + 2) * tp) <
      (n + 2) * ((c + 2) * (cleanTapeBase s) ^ k) := by nlinarith
  have h3 : out + 3 * (ip + (n + 2) * (cp + (c + 2) * tp)) <
      3 * ((n + 2) * ((c + 2) * (cleanTapeBase s) ^ k)) := by nlinarith
  nlinarith

theorem wState_packW {cardS n c st out ip cp tp : ℕ} (hst : st < cardS + 1) :
    wState cardS (packW cardS n c st out ip cp tp) = st := by
  unfold wState packW
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hst]

theorem wOut_packW {cardS n c st out ip cp tp : ℕ} (hst : st < cardS + 1) (hout : out < 3) :
    wOut cardS (packW cardS n c st out ip cp tp) = out := by
  unfold wOut packW
  rw [Nat.add_mul_div_left _ _ (Nat.succ_pos _), Nat.div_eq_of_lt hst, Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hout]

theorem wInPos_packW {cardS n c st out ip cp tp : ℕ}
    (hst : st < cardS + 1) (hout : out < 3) (hip : ip < n + 2) :
    wInPos cardS n (packW cardS n c st out ip cp tp) = ip := by
  unfold wInPos packW
  rw [← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.succ_pos _),
    Nat.div_eq_of_lt hst, Nat.zero_add, Nat.add_mul_div_left _ _ (by decide),
    Nat.div_eq_of_lt hout, Nat.zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hip]

theorem wCatPos_packW {cardS n c st out ip cp tp : ℕ}
    (hst : st < cardS + 1) (hout : out < 3) (hip : ip < n + 2) (hcp : cp < c + 2) :
    wCatPos cardS n c (packW cardS n c st out ip cp tp) = cp := by
  unfold wCatPos packW
  rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
    Nat.add_mul_div_left _ _ (Nat.succ_pos _), Nat.div_eq_of_lt hst, Nat.zero_add,
    Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hout, Nat.zero_add,
    Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hip, Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hcp]

theorem wTapes_packW {cardS n c st out ip cp tp : ℕ}
    (hst : st < cardS + 1) (hout : out < 3) (hip : ip < n + 2) (hcp : cp < c + 2) :
    wTapes cardS n c (packW cardS n c st out ip cp tp) = tp := by
  unfold wTapes packW
  rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
    Nat.add_mul_div_left _ _ (Nat.succ_pos _), Nat.div_eq_of_lt hst, Nat.zero_add,
    Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hout, Nat.zero_add,
    Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hip, Nat.zero_add,
    Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hcp, Nat.zero_add]

/-! ### Pure one-step PTM transition function and `LocalCatForest` -/

/-- Catalytic cell index read/flipped by clean code `wCode`, or `none` when halted or on a
catalytic endmarker. -/
@[expose] def ptmCatCell (cardS n c wCode : ℕ) : Option (Fin c) :=
  if wState cardS wCode = 0 then none
  else
    let cp := wCatPos cardS n c wCode
    if h : 1 ≤ cp ∧ cp ≤ c then some ⟨cp - 1, by omega⟩ else none

/-- Input symbol at `Fin (w.length + 2)` position `ip` (matching `Cfg.inputSymbol`). -/
@[expose] def inputSymAtNat (w : List Bool) (ip : ℕ) : Option Bool :=
  if ip = 0 then none
  else if ip = w.length + 1 then none
  else w[ip - 1]?

theorem inputSymAtNat_cfg {k : ℕ} {State : Type*} {w : List Bool}
    (cfg : Cfg k Bool State w) :
    inputSymAtNat w cfg.inputPos.val = cfg.inputSymbol := by
  unfold inputSymAtNat
  by_cases h0 : cfg.inputPos.val = 0
  · simp only [h0, ↓reduceIte, inputSymbol_eq_none_of_boundary (Or.inl h0)]
  · simp only [h0, ↓reduceIte]
    by_cases h1 : cfg.inputPos.val = w.length + 1
    · simp only [h1, ↓reduceIte, inputSymbol_eq_none_of_boundary (Or.inr h1)]
    · simp only [h1, ↓reduceIte]
      have hlt : cfg.inputPos.val - 1 < w.length := by have := cfg.inputPos.isLt; omega
      rw [List.getElem?_eq_getElem hlt, inputSymbolInner (cfg.inputPos.val - 1) (by omega) hlt]

/-- Shift a `ℕ` position in `[0, maxPos]` by `SignType`, returning `none` if out of bounds. -/
@[expose] def shiftBounded (pos maxPos : ℕ) : SignType → Option ℕ
  | .neg => if pos = 0 then none else some (pos - 1)
  | .zero => some pos
  | .pos => if pos < maxPos then some (pos + 1) else none

/-- Clamp an input position `ip ∈ [0, n + 1]` under `SignType` (matching `moveInputPos`). -/
@[expose] def moveInPosNat (n ip : ℕ) : SignType → ℕ
  | .neg => if ip = 0 then 0 else ip - 1
  | .zero => ip
  | .pos => if ip < n + 1 then ip + 1 else n + 1

theorem moveInPosNat_eq {n : ℕ} (ip : Fin (n + 2)) (m : SignType) :
    moveInPosNat n ip.val m = (moveInputPos ip m).val := by
  have h := val_moveInputPos_eq ip m
  have hlt := ip.isLt
  rcases m with _ | _ | _ <;> simp only [moveInPosNat, SignType.cast] at h ⊢ <;>
    (try split_ifs) <;> omega

/-- Pure `ℕ`-encoded `OutputSummary.append` on codes `{0, 1, 2}`. -/
@[expose] def appendOutCode (outCode : ℕ) : Option Bool → ℕ
  | none => outCode
  | some true => if outCode = 0 then 1 else 2
  | some false => 2

theorem appendOutCode_eq (o : OutputSummary) (sym : Option Bool) :
    appendOutCode (OutputSummary.equivFin o).val sym =
      (OutputSummary.equivFin (o.append sym)).val := by
  cases o <;> cases sym with
  | none => rfl
  | some b => cases b <;> rfl

/-- Update one clean tape code `(pos, content)` under action `(writeOpt, move)`, capping the base-3
exponent by `pow3Size` so `3 ^ (min pos pow3Size)` runs in linear space for all inputs. -/
@[expose] def stepOneCleanTape (s pow3Size : ℕ) (tapeCode : ℕ)
    (act : Option (Option Bool) × SignType) : Option ℕ :=
  let pos := unpackCleanPos s tapeCode
  let content := unpackCleanContent s tapeCode
  let pExp := min pos pow3Size
  let content' := match act.1 with
    | none => content
    | some sym => writeCleanDigit content pExp (optBoolNat sym)
  match shiftBounded pos (2 * s) act.2 with
  | none => none
  | some pos' => some (packCleanTape s pos' content')

/-- Update all `k` packed clean tapes given per-tape actions; returns `none` if any clean head
leaves `[-s, s]`. -/
@[expose] def stepCleanTapes (s pow3Size tapeB : ℕ) :
    ∀ k : ℕ, ℕ → (Fin k → Option (Option Bool) × SignType) → Option ℕ
  | 0, _, _ => some 0
  | k + 1, code, acts =>
    match stepOneCleanTape s pow3Size (code % tapeB) (acts 0),
        stepCleanTapes s pow3Size tapeB k (code / tapeB) (fun i => acts i.succ) with
    | some c0, some rest => some (c0 + tapeB * rest)
    | _, _ => none

/-- Read the `k` clean head symbols from packed `tapesCode`, capping base-3 exponents by
`pow3Size`. -/
@[expose] def readCleanSyms (s pow3Size tapeB : ℕ) : ∀ k : ℕ, ℕ → Fin k → Option Bool
  | 0, _, i => i.elim0
  | k + 1, code, i =>
    let c0 := code % tapeB
    let pos := unpackCleanPos s c0
    let content := unpackCleanContent s c0
    let sym0 := natOptBool (readCleanDigit content (min pos pow3Size))
    Fin.cases sym0 (fun j => readCleanSyms s pow3Size tapeB k (code / tapeB) j) i

/-- Determine whether a catalytic cell is flipped (`some flip`) or violates the strictly binary
catalytic invariant (`none`), given whether the head is inside `[0, c)`, the current symbol, and
the optional write action. -/
@[expose] def catFlipOpt (onCell : Bool) (catSym : Option Bool)
    (catWrite : Option (Option Bool)) : Option Bool :=
  if onCell then
    match catSym, catWrite with
    | some _, none => some false
    | some b, some (some b') => some (b != b')
    | _, _ => none
  else
    match catWrite with
    | none => some false
    | some none => some false
    | some (some _) => none

/-- Pure one-step transition on packed clean codes `wCode`.
When `forForest = true`, halted states (`wState = 0`) step to the virtual super-root
`some (none, false)`. When `forForest = false`, halted states self-loop to
`some (some wCode, false)`. Always respects `flip_valid`: `flip = true` only occurs when
`ptmCatCell` is `some _`. -/
@[expose] def ptmStepCode {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (n s c pow3Val : ℕ) (forForest bit : Bool) (wCode : ℕ)
    (inSym catSym : Option Bool) : Option (Option ℕ × Bool) :=
  let cardS := Fintype.card State
  let st := wState cardS wCode
  if st = 0 then
    if forForest then some (none, false) else some (some wCode, false)
  else if hlt : st - 1 < cardS then
    let q := eS.symm ⟨st - 1, hlt⟩
    let outC := wOut cardS wCode
    let ip := wInPos cardS n wCode
    let cp := wCatPos cardS n c wCode
    let tp := wTapes cardS n c wCode
    let pow3Size := pow3Val.size
    let tapeB := (2 * s + 1) * pow3Val
    let cleanSyms := readCleanSyms s pow3Size tapeB k tp
    let workSyms : Fin (k + 1) → Option Bool := Fin.lastCases catSym cleanSyms
    let act := Action.emptyOracleEquiv (M.tr q inSym workSyms Empty.elim bit)
    let catAct := act.workTapes (Fin.last k)
    let onCell : Bool := decide (1 ≤ cp ∧ cp ≤ c)
    let flipOpt : Option Bool := catFlipOpt onCell catSym catAct.1
    match flipOpt, shiftBounded cp (c + 1) catAct.2,
        stepCleanTapes s pow3Size tapeB k tp (fun i => act.workTapes i.castSucc) with
    | some flip, some cp', some tp' =>
      let st' := match act.state with
        | none => 0
        | some q' => (eS q').val + 1
      let out' := appendOutCode outC act.output
      let ip' := moveInPosNat n ip act.inputTape
      some (some (packW cardS n c st' out' ip' cp' tp'), flip)
    | _, _, _ => none
  else none

private theorem ptmStepCode_flip_valid {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    {n s c pow3Val wCode : ℕ} {forForest bit : Bool} {inSym catSym : Option Bool}
    {nextOpt : Option ℕ}
    (hstep : ptmStepCode M eS n s c pow3Val forForest bit wCode inSym catSym =
      some (nextOpt, true)) :
    (ptmCatCell (Fintype.card State) n c wCode).isSome = true := by
  unfold ptmStepCode at hstep
  dsimp only at hstep
  by_cases h0 : wState (Fintype.card State) wCode = 0
  · simp only [h0, ↓reduceIte] at hstep
    cases forForest <;> simp at hstep
  · simp only [h0, ↓reduceIte] at hstep
    by_cases hlt : wState (Fintype.card State) wCode - 1 < Fintype.card State
    · simp only [hlt, ↓reduceDIte] at hstep
      unfold ptmCatCell
      simp only [h0, ↓reduceIte]
      by_cases hon : 1 ≤ wCatPos (Fintype.card State) n c wCode ∧
          wCatPos (Fintype.card State) n c wCode ≤ c
      · simp only [hon, and_self, ↓reduceDIte, Option.isSome_some]
      · exfalso
        have honf : decide (1 ≤ wCatPos (Fintype.card State) n c wCode ∧
            wCatPos (Fintype.card State) n c wCode ≤ c) = false := decide_eq_false hon
        simp only [catFlipOpt, honf, Bool.false_eq_true, ↓reduceIte] at hstep
        cases hact : ((Action.emptyOracleEquiv (M.tr
            (eS.symm ⟨wState (Fintype.card State) wCode - 1, hlt⟩) inSym
            (Fin.lastCases catSym _) Empty.elim bit)).workTapes (Fin.last k)).1 with
        | none =>
          rw [hact] at hstep
          dsimp only at hstep
          generalize shiftBounded (wCatPos (Fintype.card State) n c wCode) (c + 1) _ =
            sh at hstep
          generalize stepCleanTapes s pow3Val.size ((2 * s + 1) * pow3Val) k
            (wTapes (Fintype.card State) n c wCode) _ = tp at hstep
          cases sh <;> cases tp <;> simp at hstep
        | some o =>
          cases o with
          | none =>
            rw [hact] at hstep
            dsimp only at hstep
            generalize shiftBounded (wCatPos (Fintype.card State) n c wCode) (c + 1) _ =
            sh at hstep
            generalize stepCleanTapes s pow3Val.size ((2 * s + 1) * pow3Val) k
              (wTapes (Fintype.card State) n c wCode) _ = tp at hstep
            cases sh <;> cases tp <;> simp at hstep
          | some _ =>
            rw [hact] at hstep
            simp at hstep
    · simp only [hlt, ↓reduceDIte] at hstep
      cases hstep

/-- The `LocalCatForest` induced by the `false`-coin transitions of `M` on input `w`, clean
window `s`, and catalytic length `c`. Halted configurations point directly to the virtual
super-root `(none, τ)`. -/
@[expose] def ptmForest {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (w : List Bool) (s c : ℕ) :
    LocalCatForest (ptmWCard k (Fintype.card State) w.length s c) c where
  catCell wCode := ptmCatCell (Fintype.card State) w.length c wCode.val
  step wCode catSym :=
    let inSym := inputSymAtNat w (wInPos (Fintype.card State) w.length wCode.val)
    match ptmStepCode M eS w.length s c (pow3Window s) true false wCode.val inSym catSym with
    | none => none
    | some (none, flip) => some (none, flip)
    | some (some next, flip) =>
      if hlt : next < ptmWCard k (Fintype.card State) w.length s c then
        some (some ⟨next, hlt⟩, flip)
      else none
  flip_valid wCode catSym next hstep := by
    dsimp only at hstep
    cases hs : ptmStepCode M eS w.length s c (pow3Window s) true false wCode.val
        (inputSymAtNat w (wInPos (Fintype.card State) w.length wCode.val)) catSym with
    | none => simp [hs] at hstep
    | some p =>
      rcases p with ⟨nextOpt, flip⟩
      have hfl : flip = true := by
        cases nextOpt with
        | none =>
          rw [hs] at hstep
          exact (Prod.mk.inj (Option.some.inj hstep)).2
        | some nx =>
          rw [hs] at hstep
          dsimp only at hstep
          split_ifs at hstep
          exact (Prod.mk.inj (Option.some.inj hstep)).2
      subst hfl
      exact ptmStepCode_flip_valid M eS hs

/-! ### Configuration encoding and tracking lemmas -/

/-- All clean work tapes are blank (`none`) strictly outside `[-s, s]`. -/
@[expose] def CleanBlankOutside {k : ℕ} {State : Type*} {w : List Bool} (s : ℕ)
    (cfg : Cfg (k + 1) Bool State w) : Prop :=
  ∀ (i : Fin k) (z : ℤ), s < z.natAbs → cfg.workTapes i.castSucc z = none

theorem cleanBlankOutside_init {k : ℕ} {State : Type*} (ntm : MultiTapeNTM (k + 1) Bool State)
    (w τ : List Bool) (s : ℕ) :
    CleanBlankOutside s (catalyticInitNTM ntm w τ) := by
  intro i z _
  simp [catalyticInitNTM, Fin.castSucc_ne_last]

private theorem stepCoins_snoc {k : ℕ} {State : Type}
    (M : MultiTapePTM (k + 1) Bool State) {w : List Bool}
    (coins : List Bool) (bit : Bool) (c : Cfg (k + 1) Bool State w) :
    M.stepCoins (coins ++ [bit]) c = (M.withCoin bit).toTM.step (M.stepCoins coins c) := by
  rw [M.stepCoins_append]
  rfl

theorem cleanBlankOutside_stepCoins {k : ℕ} {State : Type}
    (M : MultiTapePTM (k + 1) Bool State) {w τ : List Bool} {s : ℕ}
    (hwin : ∀ coins : List Bool, CleanInWindow s (M.stepCoins coins (catalyticInitNTM M.toNTM w τ)))
    (coins : List Bool) :
    CleanBlankOutside s (M.stepCoins coins (catalyticInitNTM M.toNTM w τ)) := by
  induction coins using List.reverseRecOn with
  | nil => exact cleanBlankOutside_init M.toNTM w τ s
  | append_singleton pref bit ih =>
    rw [stepCoins_snoc]
    set cfg := M.stepCoins pref (catalyticInitNTM M.toNTM w τ)
    intro i z hz
    cases hst : cfg.state with
    | none =>
      rw [MultiTapeTM.step_of_halt hst]
      exact ih i z hz
    | some q =>
      rw [MultiTapeTM.step_of_state hst]
      simp only [Action.apply]
      have hpos : (cfg.workTapePos i.castSucc).natAbs ≤ s := hwin pref i
      have hne : z ≠ cfg.workTapePos i.castSucc := fun heq => by omega
      cases (((M.withCoin bit).toTM.tr q cfg.inputSymbol cfg.workTapeSymbols).workTapes
          i.castSucc).1 with
      | none => exact ih i z hz
      | some sym =>
        dsimp only
        rw [Function.update_of_ne hne]
        exact ih i z hz

/-- Extract the binary catalytic tape on `[0, c)` as `Fin c → Bool`. -/
@[expose] def encodeCatTape (c : ℕ) (tape : ℤ → Option Bool) : Fin c → Bool :=
  fun p => (tape p.val).getD false

theorem encodeCatTape_catalyticTape (τ : List Bool) :
    encodeCatTape τ.length (catalyticTape τ) = fun p => τ[p.val] := by
  funext p
  simp [encodeCatTape, catalyticTape]

theorem catalyticTape_eq_of_encodeCatTape_eq {c : ℕ} {t₁ t₂ : ℤ → Option Bool} {p₁ p₂ : ℤ}
    (h1 : IsBinaryCatalytic c t₁ p₁) (h2 : IsBinaryCatalytic c t₂ p₂)
    (heq : encodeCatTape c t₁ = encodeCatTape c t₂) : t₁ = t₂ := by
  funext z
  have hz1 := h1.2.2 z
  have hz2 := h2.2.2 z
  split_ifs at hz1 hz2 with hz
  · have hlt : z.toNat < c := by omega
    have hcast : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg hz.1
    have hget := congrFun heq ⟨z.toNat, hlt⟩
    simp only [encodeCatTape, hcast] at hget
    cases ht1 : t₁ z with
    | none => simp [ht1] at hz1
    | some b1 =>
      cases ht2 : t₂ z with
      | none => simp [ht2] at hz2
      | some b2 =>
        rw [ht1, ht2] at hget
        exact congrArg some hget
  · rw [hz1, hz2]

/-- Encode the clean part of `cfg` into `ℕ` (`< ptmWCard ...` when valid). -/
@[expose] def encodeCleanCfg {k : ℕ} {State : Type} [Fintype State]
    (eS : State ≃ Fin (Fintype.card State)) {w : List Bool} (s c : ℕ)
    (cfg : Cfg (k + 1) Bool State w) : ℕ :=
  let st := match cfg.state with | none => 0 | some q => (eS q).val + 1
  let outC := (OutputSummary.equivFin (OutputSummary.ofList cfg.output)).val
  let ip := cfg.inputPos.val
  let cp := (cfg.workTapePos (Fin.last k) + 1).toNat
  let tp := packTuple (cleanTapeBase s) k fun i =>
    packCleanTape s (cfg.workTapePos i.castSucc + s).toNat
      (encodeTapeContent s (cfg.workTapes i.castSucc))
  packW (Fintype.card State) w.length c st outC ip cp tp

theorem encodeCleanCfg_lt {k : ℕ} {State : Type} [Fintype State]
    (eS : State ≃ Fin (Fintype.card State)) {w : List Bool} {s c : ℕ}
    {cfg : Cfg (k + 1) Bool State w}
    (hwin : CleanInWindow s cfg)
    (hcat : IsBinaryCatalytic c (cfg.workTapes (Fin.last k)) (cfg.workTapePos (Fin.last k))) :
    encodeCleanCfg eS s c cfg < ptmWCard k (Fintype.card State) w.length s c := by
  refine packW_lt ?_ (OutputSummary.equivFin _).isLt cfg.inputPos.isLt ?_ ?_
  · cases cfg.state with
    | none => exact Nat.succ_pos _
    | some q => exact Nat.succ_lt_succ (eS q).isLt
  · have := hcat.1
    have := hcat.2.1
    omega
  · refine packTuple_lt (cleanTapeBase_pos s) fun i => ?_
    have hi := hwin i
    exact packCleanTape_lt (by omega) (encodeTapeContent_lt s _)

/-- Encode a valid configuration as a vertex of `ptmForest`. -/
@[expose] def encodeVertex {k : ℕ} {State : Type} [Fintype State]
    (eS : State ≃ Fin (Fintype.card State)) {w : List Bool} {s c : ℕ}
    (cfg : Cfg (k + 1) Bool State w)
    (hwin : CleanInWindow s cfg)
    (hcat : IsBinaryCatalytic c (cfg.workTapes (Fin.last k)) (cfg.workTapePos (Fin.last k))) :
    LocalCatForest.Vertex (ptmWCard k (Fintype.card State) w.length s c) c :=
  (some ⟨encodeCleanCfg eS s c cfg, encodeCleanCfg_lt eS hwin hcat⟩,
    encodeCatTape c (cfg.workTapes (Fin.last k)))

/-- Pure code of the initial catalytic configuration `catalyticInitNTM M.toNTM w τ`. -/
@[expose] def initCleanCode {k : ℕ} {State : Type} [Fintype State]
    (eS : State ≃ Fin (Fintype.card State)) (n s c : ℕ) (q₀ : State) : ℕ :=
  packW (Fintype.card State) n c ((eS q₀).val + 1) 0 1 1
    (packTuple (cleanTapeBase s) k fun _ => packCleanTape s s 0)

theorem encodeCleanCfg_init {k : ℕ} {State : Type} [Fintype State]
    (eS : State ≃ Fin (Fintype.card State)) (ntm : MultiTapeNTM (k + 1) Bool State)
    (w τ : List Bool) (s c : ℕ) :
    encodeCleanCfg eS s c (catalyticInitNTM ntm w τ) =
      initCleanCode (k := k) eS w.length s c ntm.q₀ := by
  have hblank : encodeTapeContent s (fun _ => none) = 0 := by
    simp [encodeTapeContent, optBoolNat]
  unfold encodeCleanCfg initCleanCode
  simp only [catalyticInitNTM, Fin.castSucc_ne_last, ↓reduceIte, OutputSummary.ofList_nil,
    OutputSummary.equivFin_apply, Fin.val_one, Int.zero_add, hblank]
  have h1 : (1 : ℤ).toNat = 1 := rfl
  have hs : ((s : ℤ)).toNat = s := Int.toNat_natCast s
  simp only [h1, hs]

private theorem readCleanSyms_packTuple {s : ℕ} :
    ∀ {k : ℕ} (pos : Fin k → ℕ) (tapes : Fin k → ℤ → Option Bool),
      (∀ i, pos i < 2 * s + 1) →
      readCleanSyms s (pow3Window s).size (cleanTapeBase s) k
        (packTuple (cleanTapeBase s) k fun i =>
          packCleanTape s (pos i) (encodeTapeContent s (tapes i))) =
      fun i => tapes i ((pos i : ℤ) - s)
  | 0, _, _, _ => funext fun i => i.elim0
  | k + 1, pos, tapes, hpos => by
    funext i
    have hb := cleanTapeBase_pos s
    have hp0 := hpos 0
    have hlt0 : packCleanTape s (pos 0) (encodeTapeContent s (tapes 0)) < cleanTapeBase s :=
      packCleanTape_lt hp0 (encodeTapeContent_lt s _)
    have hsize := two_mul_add_one_le_size_pow3Window s
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [readCleanSyms, packTuple, Fin.cases_zero, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hlt0, unpackCleanPos_pack hp0, unpackCleanContent_pack hp0,
        Nat.min_eq_left (show pos 0 ≤ (pow3Window s).size by omega),
        readCleanDigit_encodeTapeContent s _ hp0, natOptBool_optBoolNat]
    · simp only [readCleanSyms, packTuple, Fin.cases_succ,
        Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt hlt0, Nat.zero_add]
      exact congrFun (readCleanSyms_packTuple (fun l => pos l.succ) (fun l => tapes l.succ)
        (fun l => hpos l.succ)) j

private theorem stepOneCleanTape_tracks {s : ℕ} {z : ℤ} {t : ℤ → Option Bool}
    {act : Option (Option Bool) × SignType}
    (hz : z.natAbs ≤ s) (hz' : (z + act.2).natAbs ≤ s) :
    stepOneCleanTape s (pow3Window s).size
      (packCleanTape s (z + s).toNat (encodeTapeContent s t)) act =
    some (packCleanTape s ((z + act.2) + s).toNat
      (encodeTapeContent s (match act.1 with
        | none => t
        | some sym => Function.update t z sym))) := by
  have hp : (z + s).toNat < 2 * s + 1 := by omega
  have hcast : (((z + s).toNat : ℕ) : ℤ) - s = z := by omega
  have hsize := two_mul_add_one_le_size_pow3Window s
  have hmin : min (z + s).toNat (pow3Window s).size = (z + s).toNat :=
    Nat.min_eq_left (by omega)
  have hsh : shiftBounded (z + s).toNat (2 * s) act.2 = some ((z + act.2) + s).toNat := by
    cases hd : act.2 with
    | neg =>
      rw [hd] at hz'
      have hne : (z + s).toNat ≠ 0 := by
        simp only [SignType.cast] at hz'
        omega
      simp only [shiftBounded, hne, ↓reduceIte, SignType.cast]
      congr 1
      omega
    | zero =>
      simp only [shiftBounded, SignType.cast, add_zero]
    | pos =>
      rw [hd] at hz'
      have hlt : (z + s).toNat < 2 * s := by
        simp only [SignType.cast] at hz'
        omega
      simp only [shiftBounded, hlt, ↓reduceIte, SignType.cast]
      congr 1
      omega
  unfold stepOneCleanTape
  simp only [unpackCleanPos_pack hp, unpackCleanContent_pack hp, hmin, hsh]
  cases h1 : act.1 with
  | none => rfl
  | some sym =>
    dsimp only
    rw [writeCleanDigit_encodeTapeContent s t hp sym, hcast]

private theorem stepCleanTapes_tracks {s : ℕ} :
    ∀ {k : ℕ} (z : Fin k → ℤ) (t : Fin k → ℤ → Option Bool)
      (acts : Fin k → Option (Option Bool) × SignType),
      (∀ i, (z i).natAbs ≤ s) →
      (∀ i, (z i + (acts i).2).natAbs ≤ s) →
      stepCleanTapes s (pow3Window s).size (cleanTapeBase s) k
        (packTuple (cleanTapeBase s) k fun i =>
          packCleanTape s (z i + s).toNat (encodeTapeContent s (t i))) acts =
      some (packTuple (cleanTapeBase s) k fun i =>
        packCleanTape s ((z i + (acts i).2) + s).toNat
          (encodeTapeContent s (match (acts i).1 with
            | none => t i
            | some sym => Function.update (t i) (z i) sym)))
  | 0, _, _, _, _, _ => rfl
  | k + 1, z, t, acts, hz, hz' => by
    have hb := cleanTapeBase_pos s
    have hlt0 : packCleanTape s (z 0 + s).toNat (encodeTapeContent s (t 0)) < cleanTapeBase s :=
      packCleanTape_lt (by have := hz 0; omega) (encodeTapeContent_lt s _)
    unfold stepCleanTapes
    simp only [packTuple, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt0,
      Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt hlt0, Nat.zero_add]
    rw [stepOneCleanTape_tracks (hz 0) (hz' 0),
      stepCleanTapes_tracks (fun i => z i.succ) (fun i => t i.succ) (fun i => acts i.succ)
        (fun i => hz i.succ) (fun i => hz' i.succ)]

private theorem withCoin_toTM_tr_eq {k : ℕ} {State : Type}
    (M : MultiTapePTM (k + 1) Bool State) (bit : Bool)
    (q : State) (inSym : Option Bool) (work : Fin (k + 1) → Option Bool) :
    (M.withCoin bit).toTM.tr q inSym work =
      Action.emptyOracleEquiv (M.tr q inSym work Empty.elim bit) := by
  change (MultiTapeTM.ofTr M.initial fun q' s' w' =>
    Action.emptyOracleEquiv (M.tr q' s' w' Empty.elim bit)).tr q inSym work = _
  rw [MultiTapeTM.tr_ofTr]

/-- Helper isolating the catalytic-tape update and bit-flip tracking for one active PTM step. -/
private theorem ptmStep_cat_tracks {c : ℕ} {tape : ℤ → Option Bool} {pos : ℤ}
    {catAct : Option (Option Bool) × SignType}
    (hcat : IsBinaryCatalytic c tape pos)
    (hcat' : IsBinaryCatalytic c
      (match catAct.1 with | none => tape | some s => Function.update tape pos s)
      (pos + catAct.2)) :
    let cp := (pos + 1).toNat
    let onCell : Bool := decide (1 ≤ cp ∧ cp ≤ c)
    let catSym := tape pos
    ∃ flip : Bool,
      catFlipOpt onCell catSym catAct.1 = some flip ∧
      shiftBounded cp (c + 1) catAct.2 = some ((pos + catAct.2) + 1).toNat ∧
      encodeCatTape c
          (match catAct.1 with | none => tape | some s => Function.update tape pos s) =
        if flip then flipBitAt (encodeCatTape c tape)
          (if h : 1 ≤ cp ∧ cp ≤ c then some ⟨cp - 1, by omega⟩ else none)
        else encodeCatTape c tape := by
  intro cp onCell catSym
  have hpos1 := hcat.1
  have hpos2 := hcat.2.1
  have hpos1' := hcat'.1
  have hpos2' := hcat'.2.1
  have hsh : shiftBounded cp (c + 1) catAct.2 = some ((pos + catAct.2) + 1).toNat := by
    cases hd : catAct.2 with
    | neg =>
      rw [hd] at hpos1' hpos2'
      have hne : cp ≠ 0 := by simp only [SignType.cast] at hpos1'; omega
      simp only [shiftBounded, hne, ↓reduceIte, SignType.cast, cp]
      congr 1; omega
    | zero =>
      simp only [shiftBounded, SignType.cast, add_zero, cp]
    | pos =>
      rw [hd] at hpos1' hpos2'
      have hlt : cp < c + 1 := by simp only [SignType.cast] at hpos2'; omega
      simp only [shiftBounded, hlt, ↓reduceIte, SignType.cast, cp]
      congr 1; omega
  by_cases hon : 1 ≤ cp ∧ cp ≤ c
  · have hon_t : onCell = true := decide_eq_true hon
    have hpin : 0 ≤ pos ∧ pos < c := by omega
    have hsome : (tape pos).isSome = true := by simpa [hpin] using hcat.2.2 pos
    cases hsym : tape pos with
    | none => simp [hsym] at hsome
    | some b =>
      cases hw : catAct.1 with
      | none =>
        refine ⟨false, ?_, hsh, ?_⟩
        · simp [catFlipOpt, hon_t, catSym, hsym]
        · rfl
      | some s =>
        cases s with
        | none =>
          have hbad := hcat'.2.2 pos
          simp [hpin, hw] at hbad
        | some b' =>
          refine ⟨b != b', ?_, hsh, ?_⟩
          · simp [catFlipOpt, hon_t, catSym, hsym]
          · funext p
            have hcell_eq : ((cp - 1 : ℕ) : ℤ) = pos := by omega
            by_cases hpeq : p = ⟨cp - 1, by omega⟩
            · subst hpeq
              cases b <;> cases b' <;>
                simp [encodeCatTape, flipBitAt, hon, hcell_eq, hsym]
            · have hpne : (p.val : ℤ) ≠ pos := by
                intro heq
                exact hpeq (Fin.ext (by change p.val = cp - 1; omega))
              cases b <;> cases b' <;>
                simp [encodeCatTape, flipBitAt, hon, hpeq, hpne]
  · have hon_f : onCell = false := decide_eq_false hon
    have hpout : ¬ (0 ≤ pos ∧ pos < c) := by omega
    cases hw : catAct.1 with
    | none =>
      exact ⟨false, by simp [catFlipOpt, hon_f], hsh, rfl⟩
    | some s =>
      cases s with
      | none =>
        refine ⟨false, by simp [catFlipOpt, hon_f], hsh, ?_⟩
        funext p
        have hpne : (p.val : ℤ) ≠ pos := fun heq => hpout ⟨by omega, by have := p.isLt; omega⟩
        simp [encodeCatTape, hpne]
      | some b' =>
        have hbad := hcat'.2.2 pos
        simp [hpout, hw] at hbad

/-- **Exact one-step tracking**: on any valid non-halted configuration whose `bit`-coin successor
stays valid, `ptmStepCode` produces the exact encoded successor configuration and catalytic flip. -/
theorem ptmStepCode_tracks_stepCoins {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    {w : List Bool} {s c : ℕ} {cfg : Cfg (k + 1) Bool State w} (forForest bit : Bool)
    (hnh : ¬ cfg.Halted)
    (hwin : CleanInWindow s cfg)
    (hcat : IsBinaryCatalytic c (cfg.workTapes (Fin.last k)) (cfg.workTapePos (Fin.last k)))
    (hwin' : CleanInWindow s ((M.withCoin bit).toTM.step cfg))
    (hcat' : IsBinaryCatalytic c (((M.withCoin bit).toTM.step cfg).workTapes (Fin.last k))
      (((M.withCoin bit).toTM.step cfg).workTapePos (Fin.last k))) :
    ∃ flip : Bool,
      ptmStepCode M eS w.length s c (pow3Window s) forForest bit
        (encodeCleanCfg eS s c cfg) cfg.inputSymbol (cfg.workTapeSymbols (Fin.last k)) =
      some (some (encodeCleanCfg eS s c ((M.withCoin bit).toTM.step cfg)), flip) ∧
      encodeCatTape c (((M.withCoin bit).toTM.step cfg).workTapes (Fin.last k)) =
        if flip then
          flipBitAt (encodeCatTape c (cfg.workTapes (Fin.last k)))
            (ptmCatCell (Fintype.card State) w.length c (encodeCleanCfg eS s c cfg))
        else encodeCatTape c (cfg.workTapes (Fin.last k)) := by
  cases hq : cfg.state with
  | none => exact absurd hq hnh
  | some q =>
    have hstep_eq : (M.withCoin bit).toTM.step cfg =
        (Action.emptyOracleEquiv (M.tr q cfg.inputSymbol cfg.workTapeSymbols Empty.elim bit)).apply
          cfg := by
      rw [MultiTapeTM.step_of_state hq, withCoin_toTM_tr_eq]
    set act := Action.emptyOracleEquiv (M.tr q cfg.inputSymbol cfg.workTapeSymbols Empty.elim bit)
    have hst_lt : (eS q).val + 1 < Fintype.card State + 1 := Nat.succ_lt_succ (eS q).isLt
    have hout_lt : (OutputSummary.equivFin (OutputSummary.ofList cfg.output)).val < 3 :=
      (OutputSummary.equivFin _).isLt
    have hip_lt : cfg.inputPos.val < w.length + 2 := cfg.inputPos.isLt
    have hcp_lt : (cfg.workTapePos (Fin.last k) + 1).toNat < c + 2 := by
      have := hcat.1; have := hcat.2.1; omega
    have hws : wState (Fintype.card State) (encodeCleanCfg eS s c cfg) = (eS q).val + 1 := by
      unfold encodeCleanCfg; rw [hq]; exact wState_packW hst_lt
    have hwo : wOut (Fintype.card State) (encodeCleanCfg eS s c cfg) =
        (OutputSummary.equivFin (OutputSummary.ofList cfg.output)).val := by
      unfold encodeCleanCfg; rw [hq]; exact wOut_packW hst_lt hout_lt
    have hwi : wInPos (Fintype.card State) w.length (encodeCleanCfg eS s c cfg) =
        cfg.inputPos.val := by
      unfold encodeCleanCfg; rw [hq]; exact wInPos_packW hst_lt hout_lt hip_lt
    have hwc : wCatPos (Fintype.card State) w.length c (encodeCleanCfg eS s c cfg) =
        (cfg.workTapePos (Fin.last k) + 1).toNat := by
      unfold encodeCleanCfg; rw [hq]; exact wCatPos_packW hst_lt hout_lt hip_lt hcp_lt
    have hwt : wTapes (Fintype.card State) w.length c (encodeCleanCfg eS s c cfg) =
        packTuple (cleanTapeBase s) k (fun i =>
          packCleanTape s (cfg.workTapePos i.castSucc + s).toNat
            (encodeTapeContent s (cfg.workTapes i.castSucc))) := by
      unfold encodeCleanCfg; rw [hq]; exact wTapes_packW hst_lt hout_lt hip_lt hcp_lt
    have hsyms : Fin.lastCases (cfg.workTapeSymbols (Fin.last k))
        (readCleanSyms s (pow3Window s).size (cleanTapeBase s) k
          (wTapes (Fintype.card State) w.length c (encodeCleanCfg eS s c cfg))) =
        cfg.workTapeSymbols := by
      rw [hwt, readCleanSyms_packTuple (fun i => (cfg.workTapePos i.castSucc + s).toNat)
        (fun i => cfg.workTapes i.castSucc) (fun i => by have := hwin i; omega)]
      funext i
      induction i using Fin.lastCases with
      | last => simp
      | cast j =>
        have hj := hwin j
        have hcast : (((cfg.workTapePos j.castSucc + s).toNat : ℕ) : ℤ) - s =
            cfg.workTapePos j.castSucc := by omega
        simp only [Fin.lastCases_castSucc, hcast, Cfg.workTapeSymbols]
    have hcat'_app : IsBinaryCatalytic c
        (match (act.workTapes (Fin.last k)).1 with
          | none => cfg.workTapes (Fin.last k)
          | some sym => Function.update (cfg.workTapes (Fin.last k))
              (cfg.workTapePos (Fin.last k)) sym)
        (cfg.workTapePos (Fin.last k) + (act.workTapes (Fin.last k)).2) := by
      rw [hstep_eq] at hcat'
      cases hw : (act.workTapes (Fin.last k)).1 <;> simpa only [Action.apply, hw] using hcat'
    obtain ⟨flip, hfl, hsh, hcat_upd⟩ := ptmStep_cat_tracks hcat hcat'_app
    have htp_tr := stepCleanTapes_tracks (s := s)
      (fun i : Fin k => cfg.workTapePos i.castSucc)
      (fun i : Fin k => cfg.workTapes i.castSucc)
      (fun i : Fin k => act.workTapes i.castSucc)
      hwin (fun i => by rw [hstep_eq] at hwin'; exact hwin' i)
    refine ⟨flip, ?_, ?_⟩
    · unfold ptmStepCode
      simp only [hws, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, (eS q).isLt, ↓reduceDIte, hwo, hwi, hwc]
      have hact_eq : Action.emptyOracleEquiv
          (M.tr (eS.symm (eS q)) cfg.inputSymbol (Fin.lastCases (cfg.workTapeSymbols (Fin.last k))
            (readCleanSyms s (pow3Window s).size (cleanTapeBase s) k
              (wTapes (Fintype.card State) w.length c (encodeCleanCfg eS s c cfg))))
            Empty.elim bit) = act := by rw [Equiv.symm_apply_apply, hsyms]
      rw [show (2 * s + 1) * pow3Window s = cleanTapeBase s from rfl, hact_eq, Cfg.workTapeSymbols,
        hfl, hsh, hwt, htp_tr]
      simp only [Option.some.injEq, Prod.mk.injEq, and_true]
      rw [hstep_eq]
      unfold encodeCleanCfg
      simp only [Action.apply, OutputSummary.ofList_append, appendOutCode_eq, moveInPosNat_eq]
      congr 1
      congr 1
      funext i
      cases (act.workTapes i.castSucc).1 <;> rfl
    · rw [hstep_eq]
      have hupd_eq : encodeCatTape c ((act.apply cfg).workTapes (Fin.last k)) =
          encodeCatTape c (match (act.workTapes (Fin.last k)).1 with
            | none => cfg.workTapes (Fin.last k)
            | some s => Function.update (cfg.workTapes (Fin.last k))
                (cfg.workTapePos (Fin.last k)) s) := by
        cases hw : (act.workTapes (Fin.last k)).1 <;> simp [Action.apply, hw]
      rw [hupd_eq, hcat_upd]
      simp only [ptmCatCell, hws, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hwc]

private theorem ptmForest_catCell_map {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    {w : List Bool} {s c : ℕ} {cfg : Cfg (k + 1) Bool State w}
    (hnh : ¬ cfg.Halted)
    (hwin : CleanInWindow s cfg)
    (hcat : IsBinaryCatalytic c (cfg.workTapes (Fin.last k)) (cfg.workTapePos (Fin.last k))) :
    ((ptmForest M eS w s c).catCell
        ⟨encodeCleanCfg eS s c cfg, encodeCleanCfg_lt eS hwin hcat⟩).map
        (encodeCatTape c (cfg.workTapes (Fin.last k))) = cfg.workTapeSymbols (Fin.last k) := by
  cases hq : cfg.state with
  | none => exact absurd hq hnh
  | some q =>
    have hws : wState (Fintype.card State) (encodeCleanCfg eS s c cfg) = (eS q).val + 1 := by
      unfold encodeCleanCfg; rw [hq]; exact wState_packW (Nat.succ_lt_succ (eS q).isLt)
    have hwc : wCatPos (Fintype.card State) w.length c (encodeCleanCfg eS s c cfg) =
        (cfg.workTapePos (Fin.last k) + 1).toNat := by
      unfold encodeCleanCfg; rw [hq]
      exact wCatPos_packW (Nat.succ_lt_succ (eS q).isLt) (OutputSummary.equivFin _).isLt
        cfg.inputPos.isLt (by have := hcat.1; have := hcat.2.1; omega)
    simp only [ptmForest, ptmCatCell, hws, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ↓reduceIte, hwc]
    split_ifs with hon
    · have hpos : ((cfg.workTapePos (Fin.last k) + 1).toNat - 1 : ℕ) =
          cfg.workTapePos (Fin.last k) := by have := hcat.1; omega
      have hpin : 0 ≤ cfg.workTapePos (Fin.last k) ∧ cfg.workTapePos (Fin.last k) < c := by
        have := hcat.1; omega
      have hsome := hcat.2.2 (cfg.workTapePos (Fin.last k))
      simp only [hpin, and_self, ↓reduceIte] at hsome
      cases hsy : cfg.workTapes (Fin.last k) (cfg.workTapePos (Fin.last k)) with
      | none => simp [hsy] at hsome
      | some b => simp [encodeCatTape, hpos, Cfg.workTapeSymbols, hsy]
    · have hpout : ¬ (0 ≤ cfg.workTapePos (Fin.last k) ∧ cfg.workTapePos (Fin.last k) < c) := by
        have := hcat.1; omega
      have hnone := hcat.2.2 (cfg.workTapePos (Fin.last k))
      simp only [hpout, ↓reduceIte] at hnone
      simp [Cfg.workTapeSymbols, hnone]

/-- On any valid configuration, the `ptmForest` parent is `some (encodeVertex next)` if active, or
`some (none, encodeCatTape cfg)` if halted. -/
theorem ptmForest_parent_encodeVertex {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    {w : List Bool} {s c : ℕ} {cfg : Cfg (k + 1) Bool State w}
    (hwin : CleanInWindow s cfg)
    (hcat : IsBinaryCatalytic c (cfg.workTapes (Fin.last k)) (cfg.workTapePos (Fin.last k)))
    (hwin' : CleanInWindow s ((M.withCoin false).toTM.step cfg))
    (hcat' : IsBinaryCatalytic c (((M.withCoin false).toTM.step cfg).workTapes (Fin.last k))
      (((M.withCoin false).toTM.step cfg).workTapePos (Fin.last k))) :
    (ptmForest M eS w s c).parent (encodeVertex eS cfg hwin hcat) =
      if cfg.Halted then some (none, encodeCatTape c (cfg.workTapes (Fin.last k)))
      else some (encodeVertex eS ((M.withCoin false).toTM.step cfg) hwin' hcat') := by
  by_cases hh : cfg.Halted
  · simp only [eq_true hh, ↓reduceIte]
    have hst0 : wState (Fintype.card State) (encodeCleanCfg eS s c cfg) = 0 := by
      unfold encodeCleanCfg
      rw [hh]
      exact wState_packW (Nat.succ_pos _)
    dsimp only [LocalCatForest.parent, LocalCatForest.parentWithIdx, encodeVertex, ptmForest]
    have hstep0 : ptmStepCode M eS w.length s c (pow3Window s) true false
        (encodeCleanCfg eS s c cfg)
        (inputSymAtNat w (wInPos (Fintype.card State) w.length (encodeCleanCfg eS s c cfg)))
        ((ptmCatCell (Fintype.card State) w.length c (encodeCleanCfg eS s c cfg)).map
          (encodeCatTape c (cfg.workTapes (Fin.last k)))) = some (none, false) := by
      unfold ptmStepCode
      dsimp only
      simp only [hst0, ↓reduceIte]
    rw [hstep0]
    rfl
  · simp only [hh, ↓reduceIte]
    obtain ⟨flip, hstep, hcat_upd⟩ :=
      ptmStepCode_tracks_stepCoins M eS true false hh hwin hcat hwin' hcat'
    have hcatSym := ptmForest_catCell_map M eS hh hwin hcat
    have hwin_in : wInPos (Fintype.card State) w.length (encodeCleanCfg eS s c cfg) =
        cfg.inputPos.val := by
      unfold encodeCleanCfg
      exact wInPos_packW
        (by cases cfg.state <;> [exact Nat.succ_pos _; exact Nat.succ_lt_succ (eS _).isLt])
        (OutputSummary.equivFin _).isLt cfg.inputPos.isLt
    dsimp only [LocalCatForest.parent, LocalCatForest.parentWithIdx, encodeVertex]
    rw [hcatSym]
    dsimp only [ptmForest]
    rw [hwin_in, inputSymAtNat_cfg, hstep]
    have hlt' := encodeCleanCfg_lt eS hwin' hcat'
    simp only [hlt', ↓reduceDIte, Option.map_some, hcat_upd]

/-! ### Forward-reachable tree containment and small-tree halting -/

/-- **Forward-reachable tree containment**: under `CatalyticPTMValid M w τ s c T`,
every coin replay `M.stepCoins coins c0` encodes to a vertex inside
`(ptmForest M eS w s c).treeFinset (encodeCatTape c (catalyticTape τ))`. -/
theorem encodeVertex_mem_treeFinset {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    {w τ : List Bool} {s c T : ℕ}
    (hval : CatalyticPTMValid M w τ s c T) (coins : List Bool) :
    let c0 := catalyticInitNTM M.toNTM w τ
    encodeVertex eS (M.stepCoins coins c0) (hval.1 coins).1 (hval.1 coins).2 ∈
      (ptmForest M eS w s c).treeFinset (encodeCatTape c (catalyticTape τ)) := by
  obtain ⟨hinv, hhalt_all, hrest_all⟩ := hval
  intro c0
  rw [LocalCatForest.mem_treeFinset]
  suffices ∀ (rem : ℕ) (cs : List Bool),
      (M.stepCoins (cs ++ List.replicate rem false) c0).Halted →
      (ptmForest M eS w s c).InTree (encodeCatTape c (catalyticTape τ))
        (encodeVertex eS (M.stepCoins cs c0) (hinv cs).1 (hinv cs).2) by
    exact this T coins (hhalt_all _ (by simp))
  intro rem
  induction rem with
  | zero =>
    intro cs hhalt
    simp only [List.replicate_zero, List.append_nil] at hhalt
    have hrest : (M.stepCoins cs c0).workTapes (Fin.last k) = catalyticTape τ :=
      hrest_all cs hhalt
    have hp := ptmForest_parent_encodeVertex M eS (hinv cs).1 (hinv cs).2
      (stepCoins_snoc M cs false c0 ▸ (hinv (cs ++ [false])).1)
      (stepCoins_snoc M cs false c0 ▸ (hinv (cs ++ [false])).2)
    have hp' : (ptmForest M eS w s c).parent
        (encodeVertex eS (M.stepCoins cs c0) (hinv cs).1 (hinv cs).2) =
        some (none, encodeCatTape c (catalyticTape τ)) := by
      refine hp.trans ?_
      dsimp only [c0] at hhalt hrest
      simp only [eq_true hhalt, ↓reduceIte, hrest]
    exact (ptmForest M eS w s c).inTree_of_parent hp' ((ptmForest M eS w s c).root_inTree _)
  | succ rem ih =>
    intro cs hhalt
    by_cases hh : (M.stepCoins cs c0).Halted
    · have hrest : (M.stepCoins cs c0).workTapes (Fin.last k) = catalyticTape τ :=
        hrest_all cs hh
      have hp := ptmForest_parent_encodeVertex M eS (hinv cs).1 (hinv cs).2
        (stepCoins_snoc M cs false c0 ▸ (hinv (cs ++ [false])).1)
        (stepCoins_snoc M cs false c0 ▸ (hinv (cs ++ [false])).2)
      have hp' : (ptmForest M eS w s c).parent
          (encodeVertex eS (M.stepCoins cs c0) (hinv cs).1 (hinv cs).2) =
          some (none, encodeCatTape c (catalyticTape τ)) := by
        refine hp.trans ?_
        dsimp only [c0] at hh hrest
        simp only [eq_true hh, ↓reduceIte, hrest]
      exact (ptmForest M eS w s c).inTree_of_parent hp' ((ptmForest M eS w s c).root_inTree _)
    · have hnext_eq := stepCoins_snoc M cs false c0
      have hhalt' : (M.stepCoins ((cs ++ [false]) ++ List.replicate rem false) c0).Halted := by
        simpa [List.replicate_succ, List.append_assoc] using hhalt
      have hmem' := ih (cs ++ [false]) hhalt'
      have hp := ptmForest_parent_encodeVertex M eS (hinv cs).1 (hinv cs).2
        (hnext_eq ▸ (hinv (cs ++ [false])).1) (hnext_eq ▸ (hinv (cs ++ [false])).2)
      have hp' : (ptmForest M eS w s c).parent
          (encodeVertex eS (M.stepCoins cs c0) (hinv cs).1 (hinv cs).2) =
          some (encodeVertex eS ((M.withCoin false).toTM.step (M.stepCoins cs c0))
            (hnext_eq ▸ (hinv (cs ++ [false])).1) (hnext_eq ▸ (hinv (cs ++ [false])).2)) := by
        refine hp.trans ?_
        simp only [c0, hh, ↓reduceIte]
      exact (ptmForest M eS w s c).inTree_of_parent hp' (by simpa [hnext_eq] using hmem')

/-- Two configurations agree on everything transitions inspect (all fields except `output`). -/
private def CfgEquiv {k : ℕ} {State : Type} {w : List Bool}
    (c₁ c₂ : Cfg (k + 1) Bool State w) : Prop :=
  c₁.state = c₂.state ∧ c₁.inputPos = c₂.inputPos ∧
    c₁.workTapes = c₂.workTapes ∧ c₁.workTapePos = c₂.workTapePos

private theorem stepCoins_cfgEquiv {k : ℕ} {State : Type}
    (M : MultiTapePTM (k + 1) Bool State) {w : List Bool}
    {c₁ c₂ : Cfg (k + 1) Bool State w} (h : CfgEquiv c₁ c₂) (coins : List Bool) :
    CfgEquiv (M.stepCoins coins c₁) (M.stepCoins coins c₂) := by
  induction coins generalizing c₁ c₂ with
  | nil => exact h
  | cons bit coins ih =>
    rw [M.stepCoins_cons, M.stepCoins_cons]
    apply ih
    obtain ⟨hs, hip, hwt, hwp⟩ := h
    cases hq : c₁.state with
    | none =>
      have hq2 : c₂.state = none := hs.symm.trans hq
      rw [MultiTapeTM.step_of_halt hq, MultiTapeTM.step_of_halt hq2]
      exact ⟨hs, hip, hwt, hwp⟩
    | some q =>
      have hq2 : c₂.state = some q := hs.symm.trans hq
      rw [MultiTapeTM.step_of_state hq, MultiTapeTM.step_of_state hq2]
      have hsym : c₁.inputSymbol = c₂.inputSymbol := by simp [Cfg.inputSymbol, hip]
      have hws : c₁.workTapeSymbols = c₂.workTapeSymbols := by
        funext i; simp [Cfg.workTapeSymbols, hwt, hwp]
      rw [hsym, hws]
      exact ⟨rfl, by simp [Action.apply, hip], by funext i; simp [Action.apply, hwt, hwp],
        by funext i; simp [Action.apply, hwp]⟩

private theorem cfgEquiv_of_encodeVertex_eq {k : ℕ} {State : Type} [Fintype State]
    (eS : State ≃ Fin (Fintype.card State)) {w : List Bool} {s c : ℕ}
    {c₁ c₂ : Cfg (k + 1) Bool State w}
    (hwin1 : CleanInWindow s c₁) (hwin2 : CleanInWindow s c₂)
    (hbl1 : CleanBlankOutside s c₁) (hbl2 : CleanBlankOutside s c₂)
    (hcat1 : IsBinaryCatalytic c (c₁.workTapes (Fin.last k)) (c₁.workTapePos (Fin.last k)))
    (hcat2 : IsBinaryCatalytic c (c₂.workTapes (Fin.last k)) (c₂.workTapePos (Fin.last k)))
    (heq : encodeVertex eS c₁ hwin1 hcat1 = encodeVertex eS c₂ hwin2 hcat2) :
    CfgEquiv c₁ c₂ := by
  have hclean : encodeCleanCfg eS s c c₁ = encodeCleanCfg eS s c c₂ :=
    congrArg Fin.val (Option.some.inj (congrArg Prod.fst heq))
  have hct : encodeCatTape c (c₁.workTapes (Fin.last k)) =
      encodeCatTape c (c₂.workTapes (Fin.last k)) := congrArg Prod.snd heq
  have hlt1 : (match c₁.state with | none => 0 | some q => (eS q).val + 1) <
      Fintype.card State + 1 := by
    cases c₁.state <;> [exact Nat.succ_pos _; exact Nat.succ_lt_succ (eS _).isLt]
  have hlt2 : (match c₂.state with | none => 0 | some q => (eS q).val + 1) <
      Fintype.card State + 1 := by
    cases c₂.state <;> [exact Nat.succ_pos _; exact Nat.succ_lt_succ (eS _).isLt]
  have hst : c₁.state = c₂.state := by
    have h := congrArg (wState (Fintype.card State)) hclean
    unfold encodeCleanCfg at h
    rw [wState_packW hlt1, wState_packW hlt2] at h
    cases h1 : c₁.state with
    | none =>
      cases h2 : c₂.state with
      | none => rfl
      | some q2 => simp only [h1, h2] at h; omega
    | some q1 =>
      cases h2 : c₂.state with
      | none => simp only [h1, h2] at h; omega
      | some q2 =>
        simp only [h1, h2] at h
        exact congrArg some (eS.injective (Fin.ext (by omega)))
  have hcp1 : (c₁.workTapePos (Fin.last k) + 1).toNat < c + 2 := by
    have := hcat1.1; have := hcat1.2.1; omega
  have hcp2 : (c₂.workTapePos (Fin.last k) + 1).toNat < c + 2 := by
    have := hcat2.1; have := hcat2.2.1; omega
  have hip : c₁.inputPos = c₂.inputPos := by
    have h := congrArg (wInPos (Fintype.card State) w.length) hclean
    unfold encodeCleanCfg at h
    rw [wInPos_packW hlt1 (OutputSummary.equivFin _).isLt c₁.inputPos.isLt,
      wInPos_packW hlt2 (OutputSummary.equivFin _).isLt c₂.inputPos.isLt] at h
    exact Fin.ext h
  have hcatpos : c₁.workTapePos (Fin.last k) = c₂.workTapePos (Fin.last k) := by
    have h := congrArg (wCatPos (Fintype.card State) w.length c) hclean
    unfold encodeCleanCfg at h
    rw [wCatPos_packW hlt1 (OutputSummary.equivFin _).isLt c₁.inputPos.isLt hcp1,
      wCatPos_packW hlt2 (OutputSummary.equivFin _).isLt c₂.inputPos.isLt hcp2] at h
    have := hcat1.1; have := hcat2.1; omega
  have htp : packTuple (cleanTapeBase s) k (fun i =>
        packCleanTape s (c₁.workTapePos i.castSucc + s).toNat
          (encodeTapeContent s (c₁.workTapes i.castSucc))) =
      packTuple (cleanTapeBase s) k (fun i =>
        packCleanTape s (c₂.workTapePos i.castSucc + s).toNat
          (encodeTapeContent s (c₂.workTapes i.castSucc))) := by
    have h := congrArg (wTapes (Fintype.card State) w.length c) hclean
    unfold encodeCleanCfg at h
    rw [wTapes_packW hlt1 (OutputSummary.equivFin _).isLt c₁.inputPos.isLt hcp1,
      wTapes_packW hlt2 (OutputSummary.equivFin _).isLt c₂.inputPos.isLt hcp2] at h
    exact h
  have htp_i := packTuple_ext (cleanTapeBase_pos s)
    (fun i => packCleanTape_lt (by have := hwin1 i; omega) (encodeTapeContent_lt s _))
    (fun i => packCleanTape_lt (by have := hwin2 i; omega) (encodeTapeContent_lt s _)) htp
  refine ⟨hst, hip, funext fun i => ?_, funext fun i => ?_⟩
  · induction i using Fin.lastCases with
    | last => exact catalyticTape_eq_of_encodeCatTape_eq hcat1 hcat2 hct
    | cast j =>
      have hj := congrFun htp_i j
      have hcnt := congrArg (unpackCleanContent s) hj
      rw [unpackCleanContent_pack (by have := hwin1 j; omega),
        unpackCleanContent_pack (by have := hwin2 j; omega)] at hcnt
      funext z
      by_cases hz : z.natAbs ≤ s
      · have hp : (z + s).toNat < 2 * s + 1 := by omega
        have hd := congrArg (fun x => readCleanDigit x (z + s).toNat) hcnt
        rw [readCleanDigit_encodeTapeContent s _ hp, readCleanDigit_encodeTapeContent s _ hp] at hd
        have hcast : (((z + s).toNat : ℕ) : ℤ) - s = z := by omega
        rw [hcast] at hd
        rw [← natOptBool_optBoolNat (c₁.workTapes j.castSucc z), hd, natOptBool_optBoolNat]
      · rw [hbl1 j z (by omega), hbl2 j z (by omega)]
  · induction i using Fin.lastCases with
    | last => exact hcatpos
    | cast j =>
      have hj := congrFun htp_i j
      have hp := congrArg (unpackCleanPos s) hj
      rw [unpackCleanPos_pack (by have := hwin1 j; omega),
        unpackCleanPos_pack (by have := hwin2 j; omega)] at hp
      have := hwin1 j; have := hwin2 j; omega

/-- **Pigeonhole halting on small trees**: under `CatalyticPTMValid M w τ s c T`, if
`|(ptmForest M eS w s c).treeFinset (encodeCatTape c (catalyticTape τ))| < K`, then EVERY coin
sequence of length `≥ K` halts. -/
theorem halted_of_small_tree {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    {w τ : List Bool} {s c T K : ℕ}
    (hval : CatalyticPTMValid M w τ s c T)
    (hsmall : ((ptmForest M eS w s c).treeFinset (encodeCatTape c (catalyticTape τ))).card < K)
    (coins : List Bool) (hK : K ≤ coins.length) :
    (M.stepCoins coins (catalyticInitNTM M.toNTM w τ)).Halted := by
  by_contra hnh
  set c0 := catalyticInitNTM M.toNTM w τ
  set F := ptmForest M eS w s c
  set τFn := encodeCatTape c (catalyticTape τ)
  let f : Fin (K + 1) → F.treeFinset τFn := fun j =>
    ⟨encodeVertex eS (M.stepCoins (coins.take j.val) c0)
      (hval.1 _).1 (hval.1 _).2,
      encodeVertex_mem_treeFinset M eS hval (coins.take j.val)⟩
  have hlt : Fintype.card (F.treeFinset τFn) < Fintype.card (Fin (K + 1)) := by
    simp only [Fintype.card_coe, Fintype.card_fin]
    omega
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
  wlog hlt_ij : i.val < j.val generalizing i j
  · exact this j i hij.symm hfeq.symm (by omega)
  have hveq : encodeVertex eS (M.stepCoins (coins.take i.val) c0) (hval.1 _).1 (hval.1 _).2 =
      encodeVertex eS (M.stepCoins (coins.take j.val) c0) (hval.1 _).1 (hval.1 _).2 :=
    congrArg Subtype.val hfeq
  have heq_ij : CfgEquiv (M.stepCoins (coins.take i.val) c0) (M.stepCoins (coins.take j.val) c0) :=
    cfgEquiv_of_encodeVertex_eq eS (hval.1 _).1 (hval.1 _).1
      (cleanBlankOutside_stepCoins M (fun cs => (hval.1 cs).1) _)
      (cleanBlankOutside_stepCoins M (fun cs => (hval.1 cs).1) _)
      (hval.1 _).2 (hval.1 _).2 hveq
  let pref := coins.take i.val
  let loop := (coins.take j.val).drop i.val
  have htake_eq : coins.take j.val = pref ++ loop := by
    have hmin : min i.val j.val = i.val := Nat.min_eq_left hlt_ij.le
    have h1 := List.take_append_drop i.val (coins.take j.val)
    rw [List.take_take, hmin] at h1
    exact h1.symm
  have hloop_pos : 0 < loop.length := by
    simp only [loop, List.length_drop, List.length_take]
    omega
  have hiter : ∀ r : ℕ, CfgEquiv
      (M.stepCoins (pref ++ (List.replicate r loop).flatten) c0)
      (M.stepCoins pref c0) := by
    intro r
    induction r with
    | zero =>
      simp only [List.replicate_zero, List.flatten_nil, List.append_nil]
      exact ⟨rfl, rfl, rfl, rfl⟩
    | succ r ih =>
      have h1 : pref ++ (List.replicate (r + 1) loop).flatten =
          (pref ++ (List.replicate r loop).flatten) ++ loop := by
        rw [List.replicate_succ', List.flatten_append, List.flatten_singleton, List.append_assoc]
      rw [h1, M.stepCoins_append]
      have hstep := stepCoins_cfgEquiv M ih loop
      have hloop_eq : M.stepCoins loop (M.stepCoins pref c0) =
          M.stepCoins (coins.take j.val) c0 := by
        rw [htake_eq, M.stepCoins_append]
      rw [hloop_eq] at hstep
      exact ⟨hstep.1.trans heq_ij.1.symm, hstep.2.1.trans heq_ij.2.1.symm,
        hstep.2.2.1.trans heq_ij.2.2.1.symm, hstep.2.2.2.trans heq_ij.2.2.2.symm⟩
  have hbig_halt : (M.stepCoins (pref ++ (List.replicate T loop).flatten) c0).Halted := by
    refine hval.2.1 _ ?_
    have hlen_fl : (List.replicate T loop).flatten.length = T * loop.length := by
      simp [List.length_flatten]
    rw [List.length_append, hlen_fl]
    nlinarith
  have hi_halt : (M.stepCoins pref c0).Halted := (hiter T).1.symm.trans hbig_halt
  have hcoins_eq : coins = pref ++ coins.drop i.val := (List.take_append_drop i.val coins).symm
  rw [hcoins_eq, M.stepCoins_append, M.stepCoins_of_halted hi_halt] at hnh
  exact hnh hi_halt

/-! ### Bounded-unwind rank oracle and exact tree-indexed transition matrix -/

/-- Bounded backward Euler-tour rank probe: walks `F.tourPrev` for at most `maxSteps` steps from
`(x, true)`, returning `some (F.unwindCount (x, true) s)` at the first `s ≤ maxSteps` hitting a
root-entering state `((none, _), true)`, or `none` if none occurs within `maxSteps` steps. -/
@[expose] def boundedRankAux {W c : ℕ} (F : LocalCatForest W c) :
    ℕ → LocalCatForest.Vertex W c × Bool → ℕ → Option ℕ
  | 0, ((v, _), d), acc => if v = none ∧ d = true then some acc else none
  | rem + 1, ((v, τ), d), acc =>
    if v = none ∧ d = true then some acc
    else boundedRankAux F rem (F.tourPrev ((v, τ), d)) (acc + if d then 1 else 0)

/-- Bounded backward Euler-tour rank probe from `(v, true)` with budget `2 * K`. -/
@[expose] def boundedRank {W c : ℕ} (F : LocalCatForest W c) (K : ℕ)
    (v : LocalCatForest.Vertex W c) : Option ℕ :=
  boundedRankAux F (2 * K) (v, true) 0

/-- Exact evaluation of `boundedRankAux` when the first root-entering state along `tourPrev`
occurs at step `t ≤ rem`. -/
theorem boundedRankAux_spec {W c : ℕ} (F : LocalCatForest W c) :
    ∀ (rem : ℕ) (x : LocalCatForest.Vertex W c × Bool) (acc t : ℕ),
      t ≤ rem →
      LocalCatForest.tourCode (F.tourPrev^[t] x) = none ∧ (F.tourPrev^[t] x).2 = true →
      (∀ s < t, ¬ (LocalCatForest.tourCode (F.tourPrev^[s] x) = none ∧
        (F.tourPrev^[s] x).2 = true)) →
      boundedRankAux F rem x acc = some (acc + F.unwindCount x t)
  | rem, ((v, τ), d), acc, 0, _, hroot, _ => by
    rw [Function.iterate_zero_apply] at hroot
    dsimp only [LocalCatForest.tourCode] at hroot
    cases rem <;> simp only [boundedRankAux, hroot, and_self, ↓reduceIte,
      LocalCatForest.unwindCount, add_zero]
  | 0, _, _, _ + 1, hle, _, _ => by omega
  | rem + 1, ((v, τ), d), acc, t + 1, hle, hroot, hne => by
    have h0 : ¬ (v = none ∧ d = true) := hne 0 (Nat.succ_pos t)
    unfold boundedRankAux
    simp only [h0, ↓reduceIte]
    have hroot' : LocalCatForest.tourCode (F.tourPrev^[t] (F.tourPrev ((v, τ), d))) = none ∧
        (F.tourPrev^[t] (F.tourPrev ((v, τ), d))).2 = true := by
      simpa only [Function.iterate_succ_apply] using hroot
    have hne' : ∀ s < t, ¬ (LocalCatForest.tourCode
        (F.tourPrev^[s] (F.tourPrev ((v, τ), d))) = none ∧
        (F.tourPrev^[s] (F.tourPrev ((v, τ), d))).2 = true) := fun s hs => by
      simpa only [Function.iterate_succ_apply] using hne (s + 1) (Nat.succ_lt_succ hs)
    rw [boundedRankAux_spec F rem (F.tourPrev ((v, τ), d)) (acc + if d then 1 else 0) t (by omega)
      hroot' hne']
    congr 1
    have hunw : F.unwindCount ((v, τ), d) (t + 1) =
        (if d then 1 else 0) + F.unwindCount (F.tourPrev ((v, τ), d)) t := by
      clear hle hroot hne h0 hroot' hne'
      induction t with
      | zero =>
        simp only [LocalCatForest.unwindCount, Function.iterate_zero_apply, zero_add, add_zero]
        rfl
      | succ t ih =>
        rw [LocalCatForest.unwindCount, ih, LocalCatForest.unwindCount, Function.iterate_succ_apply]
        omega
    rw [hunw]
    omega

/-- On any small tree `|treeFinset τ| < K`, `boundedRank F K v` returns the exact pre-order rank
of every `v ∈ treeFinset τ`. -/
theorem boundedRank_eq_some_of_mem {W c : ℕ} (F : LocalCatForest W c) {τ : Fin c → Bool}
    {v : LocalCatForest.Vertex W c} {K r t : ℕ} (hsmall : (F.treeFinset τ).card < K)
    (ht : t < 2 * (F.treeFinset τ).card)
    (heq : F.tourNext^[t] ((none, τ), true) = (v, true))
    (hr : F.enterCount ((none, τ), true) t = r) :
    boundedRank F K v = some r := by
  have hle : t ≤ 2 * K := by omega
  obtain ⟨hback, hne, hunw⟩ := F.tour_unwind_spec τ ht
  rw [heq] at hback hne hunw
  unfold boundedRank
  rw [boundedRankAux_spec F (2 * K) (v, true) 0 t hle (by rw [hback]; exact ⟨rfl, rfl⟩) hne,
    Nat.zero_add, hunw, hr]

/-- The unique vertex of pre-order rank `u` in `F.treeFinset τ` (or `none` if
`u ≥ |treeFinset τ|`). -/
@[expose] noncomputable def rankVertex {W c : ℕ} (F : LocalCatForest W c) (τ : Fin c → Bool)
    (u : ℕ) : Option (LocalCatForest.Vertex W c) :=
  open scoped Classical in
  if hu : u < (F.treeFinset τ).card then
    some (F.tourNext^[Classical.choose (F.existsUnique_tourStep_of_rank τ hu).exists]
      ((none, τ), true)).1
  else none

theorem rankVertex_eq_some_of_tourStep {W c : ℕ} (F : LocalCatForest W c) {τ : Fin c → Bool}
    {u t : ℕ} (hu : u < (F.treeFinset τ).card) (ht : t < 2 * (F.treeFinset τ).card)
    (hdir : (F.tourNext^[t] ((none, τ), true)).2 = true)
    (hcnt : F.enterCount ((none, τ), true) t = u) :
    rankVertex F τ u = some (F.tourNext^[t] ((none, τ), true)).1 := by
  classical
  unfold rankVertex
  simp only [hu, ↓reduceDIte]
  have huniq := F.existsUnique_tourStep_of_rank τ hu
  have hch := Classical.choose_spec huniq.exists
  have hteq : Classical.choose huniq.exists = t :=
    huniq.unique hch ⟨ht, hdir, hcnt⟩
  rw [hteq]

/-- Test whether stepping `M` from clean vertex `x = (some wCode, σ)` with coin `bit` lands on a
vertex whose `boundedRank` equals `v`. -/
@[expose] def ptmStepHitsRank {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (w : List Bool) (s c K : ℕ) (bit : Bool)
    (x : LocalCatForest.Vertex (ptmWCard k (Fintype.card State) w.length s c) c)
    (v : ℕ) : Bool :=
  let F := ptmForest M eS w s c
  match x.1 with
  | none => false
  | some wCode =>
    let inSym := inputSymAtNat w (wInPos (Fintype.card State) w.length wCode.val)
    let catSym := (F.catCell wCode).map x.2
    match ptmStepCode M eS w.length s c (pow3Window s) false bit wCode.val inSym catSym with
    | some (some next, flip) =>
      if hlt : next < ptmWCard k (Fintype.card State) w.length s c then
        let σ' := if flip then flipBitAt x.2 (F.catCell wCode) else x.2
        decide (boundedRank F K (some ⟨next, hlt⟩, σ') = some v)
      else false
    | _ => false

/-- The `(K + 1) × (K + 1)` `{0, 1, 2}`-valued augmented matrix of `M` on `treeFinset τ`, indexed
by Euler-tour pre-order rank `0 .. K - 1` with accepting sink column `K`. -/
@[expose] noncomputable def ptmTreeMatrix {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (w : List Bool) (s c : ℕ) (τ : Fin c → Bool) (K : ℕ) :
    Matrix (Fin (K + 1)) (Fin (K + 1)) ℕ :=
  Matrix.of fun u v =>
    if u.val < K then
      match rankVertex (ptmForest M eS w s c) τ u.val with
      | none => 0
      | some x =>
        if v.val < K then
          (ptmStepHitsRank M eS w s c K false x v.val).toNat +
            (ptmStepHitsRank M eS w s c K true x v.val).toNat
        else
          match x.1 with
          | none => 0
          | some wCode =>
            if wState (Fintype.card State) wCode.val = 0 ∧
                wOut (Fintype.card State) wCode.val = 1 then 1 else 0
    else 0

theorem ptmTreeMatrix_le_two {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (w : List Bool) (s c : ℕ) (τ : Fin c → Bool) (K : ℕ) (u v : Fin (K + 1)) :
    ptmTreeMatrix M eS w s c τ K u v ≤ 2 := by
  unfold ptmTreeMatrix
  simp only [Matrix.of_apply]
  by_cases hu : u.val < K
  · simp only [hu, ↓reduceIte]
    cases rankVertex (ptmForest M eS w s c) τ u.val with
    | none => exact Nat.zero_le 2
    | some x =>
      by_cases hv : v.val < K
      · simp only [hv, ↓reduceIte]
        cases ptmStepHitsRank M eS w s c K false x v.val <;>
          cases ptmStepHitsRank M eS w s c K true x v.val <;> decide
      · simp only [hv, ↓reduceIte]
        cases x.1 with
        | none => exact Nat.zero_le 2
        | some wCode =>
          dsimp only
          split_ifs <;> decide
  · simp only [hu, ↓reduceIte]
    exact Nat.zero_le 2

/-- Block-augmented `(K + 1) × (K + 1)` matrix power: `(aug ^ L)[u, K] = (C ^ (L - 1) *ᵥ e) u`. -/
private theorem block_pow_last_col {K : ℕ} (A : Matrix (Fin (K + 1)) (Fin (K + 1)) ℕ)
    (hlast : ∀ v : Fin (K + 1), A (Fin.last K) v = 0) :
    let C : Matrix (Fin K) (Fin K) ℕ := Matrix.of fun u v => A u.castSucc v.castSucc
    let e : Fin K → ℕ := fun u => A u.castSucc (Fin.last K)
    ∀ L : ℕ, 1 ≤ L →
      (∀ u v : Fin K, (A ^ L) u.castSucc v.castSucc = (C ^ L) u v) ∧
      (∀ u : Fin K, (A ^ L) u.castSucc (Fin.last K) = (C ^ (L - 1) *ᵥ e) u) ∧
      (∀ v : Fin (K + 1), (A ^ L) (Fin.last K) v = 0) := by
  intro C e L
  induction L with
  | zero => intro hL; omega
  | succ L ih =>
    intro _
    cases L with
    | zero =>
      refine ⟨fun u v => by simp [C], fun u => by simp [e], fun v => by simpa using hlast v⟩
    | succ L =>
      obtain ⟨ihCC, ihCL, ihLast⟩ := ih (by omega)
      refine ⟨fun u v => ?_, fun u => ?_, fun v => ?_⟩
      · conv_lhs =>
          rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_castSucc, hlast, mul_zero, add_zero]
        conv_rhs => rw [pow_succ, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun w _ => by rw [ihCC u w]; rfl
      · conv_lhs =>
          rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_castSucc, hlast, mul_zero, add_zero]
        simp only [Nat.add_sub_cancel, Matrix.mulVec, dotProduct]
        exact Finset.sum_congr rfl fun w _ => by rw [ihCC u w]
      · rw [pow_succ, Matrix.mul_apply]
        exact Finset.sum_eq_zero fun w _ => by rw [ihLast w, zero_mul]

/-- Helper: on any valid configuration `cfg` whose encoded vertex lies in `treeFinset τ`,
`ptmStepHitsRank` with coin `bit` is exact (`true` iff `v` is the rank of the `bit`-successor). -/
private theorem ptmStepHitsRank_exact {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    {w τ : List Bool} {s c T K : ℕ}
    (hval : CatalyticPTMValid M w τ s c T)
    (hsmall : ((ptmForest M eS w s c).treeFinset (encodeCatTape c (catalyticTape τ))).card < K)
    (coins : List Bool) (bit : Bool) (v : ℕ) :
    let F := ptmForest M eS w s c
    let τFn := encodeCatTape c (catalyticTape τ)
    let c0 := catalyticInitNTM M.toNTM w τ
    let cfg := M.stepCoins coins c0
    let cfg' := M.stepCoins (coins ++ [bit]) c0
    let x := encodeVertex eS cfg (hval.1 coins).1 (hval.1 coins).2
    let x' := encodeVertex eS cfg' (hval.1 (coins ++ [bit])).1 (hval.1 (coins ++ [bit])).2
    ∀ r' t', t' < 2 * (F.treeFinset τFn).card →
      F.tourNext^[t'] ((none, τFn), true) = (x', true) →
      F.enterCount ((none, τFn), true) t' = r' →
      ptmStepHitsRank M eS w s c K bit x v = decide (r' = v) := by
  intro F τFn c0 cfg cfg' x x' r' t' ht' heq' hr'
  have hbr := boundedRank_eq_some_of_mem F hsmall ht' heq' hr'
  have hwin := (hval.1 coins).1
  have hcat := (hval.1 coins).2
  have hcfg'_eq : cfg' = (M.withCoin bit).toTM.step cfg := stepCoins_snoc M coins bit c0
  have hwin' : CleanInWindow s ((M.withCoin bit).toTM.step cfg) :=
    hcfg'_eq ▸ (hval.1 (coins ++ [bit])).1
  have hcat' : IsBinaryCatalytic c (((M.withCoin bit).toTM.step cfg).workTapes (Fin.last k))
      (((M.withCoin bit).toTM.step cfg).workTapePos (Fin.last k)) :=
    hcfg'_eq ▸ (hval.1 (coins ++ [bit])).2
  by_cases hh : cfg.Halted
  · have hsame : cfg' = cfg := hcfg'_eq.trans (MultiTapeTM.step_of_halt hh)
    have hx_eq : x' = x := by simp [x', x, hsame]
    have hst0 : wState (Fintype.card State) (encodeCleanCfg eS s c cfg) = 0 := by
      unfold encodeCleanCfg; rw [hh]; exact wState_packW (Nat.succ_pos _)
    have hlt_cfg := encodeCleanCfg_lt eS hwin hcat
    simp only [ptmStepHitsRank, x, encodeVertex, ptmStepCode, hst0, ↓reduceIte,
      Bool.false_eq_true]
    rw [dite_eq_left hlt_cfg]
    change decide (boundedRank F K x = some v) = decide (r' = v)
    rw [← hx_eq, hbr]
    simp
  · obtain ⟨flip, hstep, hcat_upd⟩ :=
      ptmStepCode_tracks_stepCoins M eS false bit hh hwin hcat hwin' hcat'
    have hcatSym := ptmForest_catCell_map M eS hh hwin hcat
    have hwin_in : wInPos (Fintype.card State) w.length (encodeCleanCfg eS s c cfg) =
        cfg.inputPos.val := by
      unfold encodeCleanCfg
      exact wInPos_packW
        (by cases cfg.state <;> [exact Nat.succ_pos _; exact Nat.succ_lt_succ (eS _).isLt])
        (OutputSummary.equivFin _).isLt cfg.inputPos.isLt
    unfold ptmStepHitsRank
    dsimp only [x, encodeVertex]
    rw [hwin_in, inputSymAtNat_cfg]
    change (match ptmStepCode M eS w.length s c (pow3Window s) false bit
        (encodeCleanCfg eS s c cfg) cfg.inputSymbol
        ((F.catCell ⟨encodeCleanCfg eS s c cfg, encodeCleanCfg_lt eS hwin hcat⟩).map
          (encodeCatTape c (cfg.workTapes (Fin.last k)))) with
      | some (some next, flip) =>
        if hlt : next < ptmWCard k (Fintype.card State) w.length s c then
          decide (boundedRank F K (some ⟨next, hlt⟩,
            if flip then flipBitAt (encodeCatTape c (cfg.workTapes (Fin.last k)))
              (F.catCell ⟨encodeCleanCfg eS s c cfg, encodeCleanCfg_lt eS hwin hcat⟩)
            else encodeCatTape c (cfg.workTapes (Fin.last k))) = some v)
        else false
      | _ => false) = _
    rw [hcatSym, hstep]
    have hlt_next := encodeCleanCfg_lt eS hwin' hcat'
    simp only [hlt_next, ↓reduceDIte]
    have hx'_eq : (some ⟨encodeCleanCfg eS s c ((M.withCoin bit).toTM.step cfg), hlt_next⟩,
        if flip then flipBitAt (encodeCatTape c (cfg.workTapes (Fin.last k)))
          (F.catCell ⟨encodeCleanCfg eS s c cfg, encodeCleanCfg_lt eS hwin hcat⟩)
        else encodeCatTape c (cfg.workTapes (Fin.last k))) = x' := by
      refine Prod.ext ?_ ?_
      · simp [x', encodeVertex, hcfg'_eq]
      · simpa [x', encodeVertex, hcfg'_eq, F, ptmForest] using hcat_upd.symm
    rw [hx'_eq, hbr]
    simp

/-- Helper: inductive step counting accepting `m`-coin strings from any reachable configuration. -/
private theorem ptmTreeMatrix_mulVec_accept {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    {w τ : List Bool} {s c T K : ℕ}
    (hval : CatalyticPTMValid M w τ s c T)
    (hsmall : ((ptmForest M eS w s c).treeFinset (encodeCatTape c (catalyticTape τ))).card < K) :
    let F := ptmForest M eS w s c
    let τFn := encodeCatTape c (catalyticTape τ)
    let A := ptmTreeMatrix M eS w s c τFn K
    let C : Matrix (Fin K) (Fin K) ℕ := Matrix.of fun u v => A u.castSucc v.castSucc
    let e : Fin K → ℕ := fun u => A u.castSucc (Fin.last K)
    ∀ (m : ℕ) (coins₀ : List Bool) (u : Fin K) (tu : ℕ),
      let cfg := M.stepCoins coins₀ (catalyticInitNTM M.toNTM w τ)
      tu < 2 * (F.treeFinset τFn).card →
      F.tourNext^[tu] ((none, τFn), true) =
        (encodeVertex eS cfg (hval.1 coins₀).1 (hval.1 coins₀).2, true) →
      F.enterCount ((none, τFn), true) tu = u.val →
      (C ^ m *ᵥ e) u =
        open scoped Classical in
        (Finset.univ.filter fun cs : Fin m → Bool =>
          (M.stepCoins (List.ofFn cs) cfg).Halted ∧
            (M.stepCoins (List.ofFn cs) cfg).output = [true]).card := by
  classical
  intro F τFn A C e m
  induction m with
  | zero =>
    intro coins₀ u tu cfg htu hteq hucnt
    have huN : u.val < (F.treeFinset τFn).card := by
      have hNpos : 0 < (F.treeFinset τFn).card :=
        Finset.card_pos.mpr ⟨_, F.mem_treeFinset.mpr (F.root_inTree τFn)⟩
      have hle := F.enterCount_mono ((none, τFn), true)
        (show tu ≤ 2 * (F.treeFinset τFn).card - 1 by omega)
      rw [F.enterCount_full_tree] at hle
      omega
    have hrv : rankVertex F τFn u.val =
        some (encodeVertex eS cfg (hval.1 coins₀).1 (hval.1 coins₀).2) := by
      rw [rankVertex_eq_some_of_tourStep F huN htu (by rw [hteq]) hucnt, hteq]
    have hst_iff : wState (Fintype.card State) (encodeCleanCfg eS s c cfg) = 0 ↔ cfg.Halted := by
      unfold encodeCleanCfg
      cases hq : cfg.state with
      | none =>
        rw [wState_packW (Nat.succ_pos _)]
        simp [Cfg.Halted, hq]
      | some q =>
        rw [wState_packW (Nat.succ_lt_succ (eS q).isLt)]
        simp [Cfg.Halted, hq]
    have hout_iff : wOut (Fintype.card State) (encodeCleanCfg eS s c cfg) = 1 ↔
        cfg.output = [true] := by
      unfold encodeCleanCfg
      rw [wOut_packW
        (by cases cfg.state <;> [exact Nat.succ_pos _; exact Nat.succ_lt_succ (eS _).isLt])
        (OutputSummary.equivFin _).isLt, ← OutputSummary.ofList_eq_accept_iff]
      cases OutputSummary.ofList cfg.output <;> simp
    have heu : e u = if cfg.Halted ∧ cfg.output = [true] then 1 else 0 := by
      dsimp only [e, A, ptmTreeMatrix]
      simp only [Matrix.of_apply, Fin.val_castSucc, u.isLt, ↓reduceIte, Fin.val_last,
        lt_self_iff_false]
      change (match rankVertex F τFn u.val with | _ => _) = _
      rw [hrv]
      simp only [encodeVertex, hst_iff, hout_iff]
    rw [pow_zero, Matrix.one_mulVec, heu]
    split_ifs with h
    · have hEq : (Finset.univ.filter fun cs : Fin 0 → Bool =>
          (M.stepCoins (List.ofFn cs) cfg).Halted ∧
            (M.stepCoins (List.ofFn cs) cfg).output = [true]) = Finset.univ := by
        ext cs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.ofFn_zero,
          MultiTapePTM.stepCoins_nil]
        exact ⟨fun _ => trivial, fun _ => h⟩
      rw [hEq, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero]
    · have hEq : (Finset.univ.filter fun cs : Fin 0 → Bool =>
          (M.stepCoins (List.ofFn cs) cfg).Halted ∧
            (M.stepCoins (List.ofFn cs) cfg).output = [true]) = ∅ := by
        ext cs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.ofFn_zero,
          MultiTapePTM.stepCoins_nil, Finset.notMem_empty, iff_false]
        exact h
      rw [hEq, Finset.card_empty]
  | succ m ih =>
    intro coins₀ u tu cfg htu hteq hucnt
    have huN : u.val < (F.treeFinset τFn).card := by
      have hNpos : 0 < (F.treeFinset τFn).card :=
        Finset.card_pos.mpr ⟨_, F.mem_treeFinset.mpr (F.root_inTree τFn)⟩
      have hle := F.enterCount_mono ((none, τFn), true)
        (show tu ≤ 2 * (F.treeFinset τFn).card - 1 by omega)
      rw [F.enterCount_full_tree] at hle
      omega
    have hrv : rankVertex F τFn u.val =
        some (encodeVertex eS cfg (hval.1 coins₀).1 (hval.1 coins₀).2) := by
      rw [rankVertex_eq_some_of_tourStep F huN htu (by rw [hteq]) hucnt, hteq]
    obtain ⟨rF, hrFN, tF, htF, hteqF, hcntF⟩ := F.exists_unique_rank_of_mem_treeFinset
      (encodeVertex_mem_treeFinset M eS hval (coins₀ ++ [false]))
    obtain ⟨rT, hrTN, tT, htT, hteqT, hcntT⟩ := F.exists_unique_rank_of_mem_treeFinset
      (encodeVertex_mem_treeFinset M eS hval (coins₀ ++ [true]))
    let vF : Fin K := ⟨rF, hrFN.trans hsmall⟩
    let vT : Fin K := ⟨rT, hrTN.trans hsmall⟩
    have hC_eq : ∀ v : Fin K, C u v = (if v = vF then 1 else 0) + (if v = vT then 1 else 0) := by
      intro v
      have hF := ptmStepHitsRank_exact M eS hval hsmall coins₀ false v.val rF tF htF
        hteqF hcntF
      have hT := ptmStepHitsRank_exact M eS hval hsmall coins₀ true v.val rT tT htT
        hteqT hcntT
      dsimp only [C, A, ptmTreeMatrix]
      simp only [Matrix.of_apply, Fin.val_castSucc, u.isLt, v.isLt, ↓reduceIte]
      change (match rankVertex F τFn u.val with | _ => _) = _
      rw [hrv]
      dsimp only
      rw [hF, hT]
      have h1 : (decide (rF = v.val)).toNat = if v = vF then 1 else 0 := by
        by_cases hv : v = vF
        · subst hv; simp [vF]
        · have : rF ≠ v.val := fun h => hv (Fin.ext h.symm)
          simp [hv, this]
      have h2 : (decide (rT = v.val)).toNat = if v = vT then 1 else 0 := by
        by_cases hv : v = vT
        · subst hv; simp [vT]
        · have : rT ≠ v.val := fun h => hv (Fin.ext h.symm)
          simp [hv, this]
      rw [h1, h2]
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    change ∑ v : Fin K, C u v * (C ^ m *ᵥ e) v = _
    simp only [hC_eq, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [ih (coins₀ ++ [false]) vF tF htF hteqF hcntF,
      ih (coins₀ ++ [true]) vT tT htT hteqT hcntT]
    have hsplit : (Finset.univ.filter fun cs : Fin (m + 1) → Bool =>
          (M.stepCoins (List.ofFn cs) cfg).Halted ∧
            (M.stepCoins (List.ofFn cs) cfg).output = [true]).card =
        (Finset.univ.filter fun cs : Fin m → Bool =>
          (M.stepCoins (List.ofFn cs) (M.stepCoins (coins₀ ++ [false])
              (catalyticInitNTM M.toNTM w τ))).Halted ∧
            (M.stepCoins (List.ofFn cs) (M.stepCoins (coins₀ ++ [false])
              (catalyticInitNTM M.toNTM w τ))).output = [true]).card +
        (Finset.univ.filter fun cs : Fin m → Bool =>
          (M.stepCoins (List.ofFn cs) (M.stepCoins (coins₀ ++ [true])
              (catalyticInitNTM M.toNTM w τ))).Halted ∧
            (M.stepCoins (List.ofFn cs) (M.stepCoins (coins₀ ++ [true])
              (catalyticInitNTM M.toNTM w τ))).output = [true]).card := by
      let S := Finset.univ.filter fun cs : Fin (m + 1) → Bool =>
        (M.stepCoins (List.ofFn cs) cfg).Halted ∧
          (M.stepCoins (List.ofFn cs) cfg).output = [true]
      let S0 := S.filter fun cs => cs 0 = false
      let S1 := S.filter fun cs => cs 0 = true
      have hdisj : Disjoint S0 S1 := Finset.disjoint_left.mpr fun cs h0 h1 => by
        have a := (Finset.mem_filter.mp h0).2
        have b := (Finset.mem_filter.mp h1).2
        rw [a] at b; exact Bool.false_ne_true b
      have hunion : S0 ∪ S1 = S := by
        ext cs; simp only [S0, S1, Finset.mem_union, Finset.mem_filter]
        cases cs 0 <;> simp
      have hbij (b : Bool) : (S.filter fun cs => cs 0 = b).card =
          (Finset.univ.filter fun cs : Fin m → Bool =>
            (M.stepCoins (List.ofFn cs) (M.stepCoins (coins₀ ++ [b])
              (catalyticInitNTM M.toNTM w τ))).Halted ∧
            (M.stepCoins (List.ofFn cs) (M.stepCoins (coins₀ ++ [b])
              (catalyticInitNTM M.toNTM w τ))).output = [true]).card := by
        refine Finset.card_bij (fun cs _ => fun j : Fin m => cs j.succ) ?_ ?_ ?_
        · intro cs hcs
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hcs ⊢
          have hstep : M.stepCoins (List.ofFn cs) cfg =
              M.stepCoins (List.ofFn fun j : Fin m => cs j.succ)
                (M.stepCoins (coins₀ ++ [b]) (catalyticInitNTM M.toNTM w τ)) := by
            rw [List.ofFn_succ, hcs.2, M.stepCoins_cons, stepCoins_snoc]
          rw [← hstep]
          exact hcs.1
        · intro c1 h1 c2 h2 htail
          funext j
          refine Fin.cases ?_ (fun i => congrFun htail i) j
          exact (Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm
        · intro cs hcs
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hcs
          refine ⟨Fin.cons b cs, ?_, by funext j; simp⟩
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.cons_zero, and_true]
          have hstep : M.stepCoins (List.ofFn (Fin.cons b cs)) cfg =
              M.stepCoins (List.ofFn cs)
                (M.stepCoins (coins₀ ++ [b]) (catalyticInitNTM M.toNTM w τ)) := by
            rw [List.ofFn_succ, Fin.cons_zero, M.stepCoins_cons, stepCoins_snoc]
            simp only [Fin.cons_succ]
            rfl
          rwa [hstep]
      change S.card = _
      rw [← hunion, Finset.card_union_of_disjoint hdisj, hbij false, hbij true]
    exact hsplit.symm

/-- **Exact matrix-power acceptance count**: on any small tree `|treeFinset τ| < K` with `K ≥ 4`
and `L = 2 ^ Nat.clog 2 (K + 1)`, the `(i_start, K)` entry of `ptmTreeMatrix ^ L` equals
`catalyticAcceptCoins M w τ (L - 1)`. -/
theorem ptmTreeMatrix_pow_eq_catalyticAcceptCoins {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    {w τ : List Bool} {s c T K : ℕ}
    (hval : CatalyticPTMValid M w τ s c T)
    (hsmall : ((ptmForest M eS w s c).treeFinset (encodeCatTape c (catalyticTape τ))).card < K)
    {iStart : Fin K} {tStart : ℕ}
    (htStart : tStart < 2 * ((ptmForest M eS w s c).treeFinset
      (encodeCatTape c (catalyticTape τ))).card)
    (heqStart : (ptmForest M eS w s c).tourNext^[tStart]
        ((none, encodeCatTape c (catalyticTape τ)), true) =
      (encodeVertex eS (catalyticInitNTM M.toNTM w τ) (hval.1 []).1 (hval.1 []).2, true))
    (hcntStart : (ptmForest M eS w s c).enterCount
        ((none, encodeCatTape c (catalyticTape τ)), true) tStart = iStart.val) :
    let L := 2 ^ Nat.clog 2 (K + 1)
    ((ptmTreeMatrix M eS w s c (encodeCatTape c (catalyticTape τ)) K) ^ L)
        iStart.castSucc (Fin.last K) =
      catalyticAcceptCoins M w τ (L - 1) := by
  intro L
  have hLpos : 1 ≤ L := Nat.one_le_pow _ _ (by decide)
  have hlast : ∀ v : Fin (K + 1),
      ptmTreeMatrix M eS w s c (encodeCatTape c (catalyticTape τ)) K (Fin.last K) v = 0 := by
    intro v; simp [ptmTreeMatrix]
  have hblk := (block_pow_last_col _ hlast L hLpos).2.1 iStart
  rw [hblk]
  exact ptmTreeMatrix_mulVec_accept M eS hval hsmall (L - 1) [] iStart tStart
    htStart heqStart hcntStart

/-- **Exact `CPrSPACE` decision via `ptmTreeMatrix ^ L`**: under `DecidesCatalyticallyPr M enc A s
c`, on ANY catalyst `τ` of length `c a` with `|treeFinset τ| < K` (`K ≥ 4`) and
`L = 2 ^ Nat.clog 2 (K + 1)`, membership `a ∈ A` is equivalent to
`2 ^ (L - 2) < (ptmTreeMatrix ^ L) iStart K`. -/
theorem mem_iff_ptmTreeMatrix_threshold {α : Type} {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    {enc : α ↪ List Bool} {A : Set α} {s c : α → ℕ}
    (hdec : DecidesCatalyticallyPr M enc A s c)
    (a : α) (τ : List Bool) (hlen : τ.length = c a) {K : ℕ} (hK4 : 4 ≤ K)
    (hsmall : ((ptmForest M eS (enc a) (s a) (c a)).treeFinset
      (encodeCatTape (c a) (catalyticTape τ))).card < K)
    {iStart : Fin K} {tStart : ℕ}
    (htStart : tStart < 2 * ((ptmForest M eS (enc a) (s a) (c a)).treeFinset
      (encodeCatTape (c a) (catalyticTape τ))).card)
    (heqStart : (ptmForest M eS (enc a) (s a) (c a)).tourNext^[tStart]
        ((none, encodeCatTape (c a) (catalyticTape τ)), true) =
      (encodeVertex eS (catalyticInitNTM M.toNTM (enc a) τ)
        ((hdec a τ hlen).choose_spec.1.1 []).1 ((hdec a τ hlen).choose_spec.1.1 []).2, true))
    (hcntStart : (ptmForest M eS (enc a) (s a) (c a)).enterCount
        ((none, encodeCatTape (c a) (catalyticTape τ)), true) tStart = iStart.val) :
    let L := 2 ^ Nat.clog 2 (K + 1)
    a ∈ A ↔ 2 ^ (L - 2) <
      ((ptmTreeMatrix M eS (enc a) (s a) (c a) (encodeCatTape (c a) (catalyticTape τ)) K) ^ L)
        iStart.castSucc (Fin.last K) := by
  intro L
  obtain ⟨hval, hyes, hno⟩ := (hdec a τ hlen).choose_spec
  set T := (hdec a τ hlen).choose
  have hK_le : K + 1 ≤ L := Nat.le_pow_clog (by decide) (K + 1)
  have hL_ge : 4 ≤ L := by omega
  have hhaltL : ∀ coins : List Bool, L - 1 ≤ coins.length →
      (M.stepCoins coins (catalyticInitNTM M.toNTM (enc a) τ)).Halted := fun coins hcl =>
    halted_of_small_tree M eS hval hsmall coins (by omega)
  rw [ptmTreeMatrix_pow_eq_catalyticAcceptCoins M eS hval hsmall htStart heqStart hcntStart]
  have hpow2 : 2 ^ (L - 1) = 2 * 2 ^ (L - 2) := by
    rw [show L - 1 = (L - 2) + 1 by omega, pow_succ, mul_comm]
  have hiff_T : a ∈ A ↔ 2 ^ T < 2 * catalyticAcceptCoins M (enc a) τ T := by
    constructor
    · exact hyes
    · intro hlt
      by_contra hna
      have := hno hna
      omega
  rw [hiff_T, catalyticAcceptCoins_strict_majority_iff M hval.2.1 hhaltL, hpow2]
  exact Nat.mul_lt_mul_left (by decide : 0 < 2)

/-! ### `ZMod (2 ^ bitW)` overflow bound and bit-streaming threshold test -/

/-- Sufficient bit width for exact `ZMod (2 ^ bitW)` matrix powering of `(K + 1) × (K + 1)`
`{0, 1, 2}` matrices to power `L = 2 ^ Nat.clog 2 (K + 1)`. -/
@[expose] def ptmBitWidth (K : ℕ) : ℕ :=
  let d := Nat.clog 2 (K + 1)
  let L := 2 ^ d
  L * (d + 1) + L + 2

private theorem mat_pow_le_two_pow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ)
    (hA : ∀ u v, A u v ≤ 2) :
    ∀ L : ℕ, 1 ≤ L → ∀ u v : Fin n, (A ^ L) u v ≤ 2 ^ L * n ^ (L - 1)
  | 0, hL, _, _ => by omega
  | 1, _, u, v => by simpa using hA u v
  | L + 2, _, u, v => by
    rw [pow_succ, Matrix.mul_apply]
    calc ∑ w : Fin n, (A ^ (L + 1)) u w * A w v
        ≤ ∑ _w : Fin n, (2 ^ (L + 1) * n ^ L) * 2 :=
          Finset.sum_le_sum fun w _ =>
            Nat.mul_le_mul (mat_pow_le_two_pow A hA (L + 1) (by omega) u w) (hA w v)
      _ = 2 ^ (L + 2) * n ^ (L + 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, pow_succ,
        pow_succ]
          ring

theorem ptmTreeMatrix_pow_lt_two_pow_bitWidth {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (w : List Bool) (s c : ℕ) (τ : Fin c → Bool) (K : ℕ) (u v : Fin (K + 1)) :
    let L := 2 ^ Nat.clog 2 (K + 1)
    ((ptmTreeMatrix M eS w s c τ K) ^ L) u v < 2 ^ ptmBitWidth K := by
  intro L
  set d := Nat.clog 2 (K + 1)
  have hLpos : 1 ≤ L := Nat.one_le_pow _ _ (by decide)
  have hKle : K + 1 ≤ 2 ^ d := Nat.le_pow_clog (by decide) (K + 1)
  calc ((ptmTreeMatrix M eS w s c τ K) ^ L) u v
      ≤ 2 ^ L * (K + 1) ^ (L - 1) :=
        mat_pow_le_two_pow _ (ptmTreeMatrix_le_two M eS w s c τ K) L hLpos u v
    _ ≤ 2 ^ L * (K + 1) ^ L :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos K) (by omega))
    _ ≤ 2 ^ L * (2 ^ d) ^ L := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hKle L)
    _ = 2 ^ (L * (d + 1)) := by
        rw [← pow_mul, ← pow_add]
        congr 1
        ring
    _ < 2 ^ ptmBitWidth K :=
        Nat.pow_lt_pow_right (by decide) (by dsimp only [ptmBitWidth, L, d]; omega)

theorem zmod_ptmTreeMatrix_pow_val {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (w : List Bool) (s c : ℕ) (τ : Fin c → Bool) (K : ℕ) (u v : Fin (K + 1)) :
    let L := 2 ^ Nat.clog 2 (K + 1)
    let m := ptmBitWidth K
    ((((ptmTreeMatrix M eS w s c τ K).map (Nat.cast : ℕ → ZMod (2 ^ m))) ^ L) u v).val =
      ((ptmTreeMatrix M eS w s c τ K) ^ L) u v := by
  intro L m
  have : NeZero (2 ^ m) := ⟨(Nat.two_pow_pos m).ne'⟩
  have hmap : ∀ r : ℕ, ∀ u' v' : Fin (K + 1),
      (((ptmTreeMatrix M eS w s c τ K).map (Nat.cast : ℕ → ZMod (2 ^ m))) ^ r) u' v' =
        (((ptmTreeMatrix M eS w s c τ K) ^ r) u' v' : ZMod (2 ^ m)) := by
    intro r
    induction r with
    | zero =>
      intro u' v'
      simp only [pow_zero, Matrix.one_apply]
      split_ifs <;> simp
    | succ r ih =>
      intro u' v'
      rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, Nat.cast_sum]
      refine Finset.sum_congr rfl fun w' _ => ?_
      rw [ih u' w', Nat.cast_mul]
      rfl
  rw [hmap L u v, ZMod.val_natCast,
    Nat.mod_eq_of_lt (ptmTreeMatrix_pow_lt_two_pow_bitWidth M eS w s c τ K u v)]

/-- Exact bit-level threshold criterion for `x < 2 ^ m`:
`2 ^ thr < x` iff either some bit `j > thr` is set, or bit `thr` is set together with some bit
`j < thr`. -/
theorem two_pow_lt_iff_testBit {m thr x : ℕ} (hx : x < 2 ^ m) :
    2 ^ thr < x ↔
      (∃ j < m, thr < j ∧ x.testBit j = true) ∨
        (x.testBit thr = true ∧ ∃ j < thr, x.testBit j = true) := by
  constructor
  · intro hlt
    by_cases hhi : 2 ^ (thr + 1) ≤ x
    · left
      by_contra hnone
      push Not at hnone
      have hlt_all : ∀ j ≥ thr + 1, x.testBit j = false := fun j hj => by
        by_cases hjm : j < m
        · exact Bool.eq_false_iff.mpr (hnone j hjm (by omega))
        · exact Nat.testBit_lt_two_pow
            (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
      have hmod : x % 2 ^ (thr + 1) = x := by
        refine Nat.eq_of_testBit_eq fun j => ?_
        rw [Nat.testBit_mod_two_pow]
        by_cases hj : j < thr + 1
        · simp [hj]
        · simp [hj, hlt_all j (by omega)]
      have := Nat.mod_lt x (Nat.two_pow_pos (thr + 1))
      omega
    · right
      have hdiv : x / 2 ^ thr = 1 :=
        Nat.div_eq_of_lt_le (by omega)
          (by rw [show 1 + 1 = 2 from rfl, mul_comm, ← pow_succ]; omega)
      have hbit_thr : x.testBit thr = true := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
        rfl
      refine ⟨hbit_thr, ?_⟩
      by_contra hnone
      push Not at hnone
      have hmod0 : x % 2 ^ thr = 0 := by
        refine Nat.eq_of_testBit_eq fun j => ?_
        rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
        by_cases hj : j < thr
        · simp [hj, Bool.eq_false_iff.mpr (hnone j hj)]
        · simp [hj]
      have := Nat.div_add_mod x (2 ^ thr)
      rw [hdiv, hmod0] at this
      omega
  · rintro (⟨j, _, htj, hbit⟩ | ⟨hbt, j, hjt, hbj⟩)
    · have hge := Nat.ge_two_pow_of_testBit hbit
      have hlt := Nat.pow_lt_pow_right (by decide : 1 < 2) htj
      omega
    · have h1 : x / 2 ^ thr % 2 = 1 := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow] at hbt
        rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ thr) with h0 | h1
        · simp [h0] at hbt
        · exact h1
      have hmod_pos : 0 < x % 2 ^ thr := by
        by_contra h0
        have hm0 : x % 2 ^ thr = 0 := by omega
        have htb := congrArg (fun n => n.testBit j) hm0
        rw [Nat.testBit_mod_two_pow, decide_eq_true hjt, Bool.true_and, Nat.zero_testBit] at htb
        rw [hbj] at htb
        exact Bool.false_ne_true htb.symm
      have hdm := Nat.div_add_mod x (2 ^ thr)
      have hdiv_ge : 1 ≤ x / 2 ^ thr := by
        have := Nat.mod_le (x / 2 ^ thr) 2
        omega
      nlinarith

end Cslib.Complexity.CatalyticStep
