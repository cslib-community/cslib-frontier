/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Clocked
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Kleene
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.UnboundedSearch
import CslibFrontier.Tactic.PolyTime

/-!
# Succinct bit-query descriptions for native multi-tape Turing machines

A *succinct bit-query description* (`Cslib.Complexity.MIPStar.IsSuccinctDesc deg c n x`) represents
a bit string `x : List Bool` of length at most `2 ^ n` implicitly through a native
`Turing.MultiTapeTM.Universal.Desc` `c` that answers every binary bit query `m : ℕ` with
`encSilentOption encBool x[m]?` within `(n + 1) * (m.size + 1) ^ deg` steps.

This adapts the succinct bit-query description interface (as formulated for cost-charged machines
in `vidick/MIPRE-formalization`) to `cslib-frontier`'s native `Turing.MultiTapeTM.Universal` model.
Because reading a binary query `m` charges `m.size` steps, the per-query budget includes the factor
`(m.size + 1) ^ deg` for a fixed universal degree `Cslib.Complexity.MIPStar.bitQueryDeg` derived
from `exists_unboundedSearch`.

## Main definitions

* `Cslib.Complexity.MIPStar.IsSuccinctDesc`: succinct bit-query description predicate at degree
  `deg` and scale parameter `n`.
* `Cslib.Complexity.MIPStar.bitQueryDeg`: universal query-length degree of the native bit-query
  compiler.
* `Cslib.Complexity.MIPStar.bitQueryDesc`: hardwires `(c, w)` into the universal bit-query
  controller to answer bit queries about the output of `c` on `w`.
* `Cslib.Complexity.MIPStar.collectSuccinctBits`: decodes a list of clocked bit-query responses
  into `some x` once all prefix queries have halted.
* `Cslib.Complexity.MIPStar.succinctEvalDesc`: universal evaluator compiling a succinct bit-query
  description `(c, n)` of a machine `eDesc d` into a `Universal.Desc` running `d`.

## Main results

* `Cslib.Complexity.MIPStar.IsSuccinctDesc.mono`,
  `Cslib.Complexity.MIPStar.IsSuccinctDesc.unique`: monotonicity in `(n, deg)` and uniqueness of
  the described bit string.
* `Cslib.Complexity.MIPStar.computableInPolyTime_bitQueryDesc`,
  `Cslib.Complexity.MIPStar.descLen_bitQueryDesc_le`,
  `Cslib.Complexity.MIPStar.bitQueryDesc_runWord_eq`,
  `Cslib.Complexity.MIPStar.isSuccinctDesc_bitQueryDesc`: polynomial-time compilation, quadratic
  description length, explicit clocked evaluation, and succinctness transfer for `bitQueryDesc`.
* `Cslib.Complexity.MIPStar.collectSuccinctBits_eq_some`,
  `Cslib.Complexity.MIPStar.computableInPolyTime_collectSuccinctBits`: exact reconstruction of
  strings of length `≤ n + 1` from clocked succinct bit queries in polynomial time.
* `Cslib.Complexity.MIPStar.computableInPolyTime_succinctEvalDesc`,
  `Cslib.Complexity.MIPStar.descLen_succinctEvalDesc_le`,
  `Cslib.Complexity.MIPStar.succinctEvalDesc_runWord_eq`,
  `Cslib.Complexity.MIPStar.succinctEvalDesc_runWord_iff`: polynomial-time compilation, quadratic
  description length, polynomial step transfer, and exact behavioral equivalence of
  `succinctEvalDesc`.

## References

* Succinct bit-query description interface and bit-query compiler design informed by Thomas Vidick,
  `https://github.com/vidick/MIPRE-formalization` (commit
  `5926bdff5db621f44682a101007ef2fe3ae8d970`, Apache-2.0; architectural/math reference only, no
  code copied).
* Direct `CslibFrontier` dependencies authored by Clément Trecourt (`Halting/UnboundedSearch`),
  Edward Lockhart (`Halting/UnboundedSearch`), and Karn Seth (`Complexity/PolyTime/Nat/Binary`) in
  `https://github.com/cslib-community/cslib-frontier` (Apache-2.0).
-/

public section

namespace Cslib.Complexity.MIPStar

open Turing.MultiTapeTM

/-! ### Succinct bit-query description predicate -/

/-- `(c, n)` **succinctly describes** `x : List Bool` at query-length degree `deg`:
`x.length ≤ 2 ^ n` and for every binary index `m : ℕ`, `c` returns `encSilentOption encBool x[m]?`
within `(n + 1) * (m.size + 1) ^ deg` steps. -/
@[expose] def IsSuccinctDesc (deg : ℕ) (c : Universal.Desc) (n : ℕ) (x : List Bool) : Prop :=
  x.length ≤ 2 ^ n ∧
    ∀ m : ℕ,
      Universal.runWord c (encNat m) ((n + 1) * (m.size + 1) ^ deg) =
        some (encSilentOption encBool x[m]?)

namespace IsSuccinctDesc

/-- Succinctness is monotone in both the scale parameter `n` and the query-length degree `deg`. -/
theorem mono {deg deg' n n' : ℕ} {c : Universal.Desc} {x : List Bool}
    (hn : n ≤ n') (hd : deg ≤ deg') (h : IsSuccinctDesc deg c n x) :
    IsSuccinctDesc deg' c n' x := by
  refine ⟨h.1.trans (Nat.pow_le_pow_right (by omega) hn), fun m => ?_⟩
  refine Universal.runWord_mono ?_ (h.2 m)
  exact Nat.mul_le_mul (Nat.add_le_add_right hn 1) (Nat.pow_le_pow_right (Nat.succ_pos _) hd)

/-- A succinct description uniquely determines its bit string, independently of `(n, deg)`. -/
theorem unique {deg₁ deg₂ n₁ n₂ : ℕ} {c : Universal.Desc} {x y : List Bool}
    (hx : IsSuccinctDesc deg₁ c n₁ x) (hy : IsSuccinctDesc deg₂ c n₂ y) : x = y := by
  refine List.ext_getElem? fun m => ?_
  exact (encSilentOption encBool).injective (Universal.runWord_eq_of_eq_some (hx.2 m) (hy.2 m))

end IsSuccinctDesc

/-! ### Universal bit-query compiler -/

private abbrev encBitQueryInput : (Universal.Desc × List Bool) × ℕ ↪ List Bool :=
  encProd (encProd Universal.eDesc encBits) encNat

private structure BitQuerySpec where
  ctrl : Universal.Desc
  C : ℕ
  deg : ℕ
  deg_pos : 1 ≤ deg
  runs : ∀ (c : Universal.Desc) (w y : List Bool) (t m : ℕ),
    Universal.runWord c w t = some y →
    Universal.runWord ctrl (encBitQueryInput ((c, w), m))
      (C * (t + (encBitQueryInput ((c, w), m)).length + 1) ^ deg) =
      some (encSilentOption encBool y[m]?)

private theorem getElem?_min_length (y : List Bool) (m : ℕ) : y[min m y.length]? = y[m]? := by
  by_cases h : m < y.length
  · simp [Nat.min_eq_left h.le]
  · rw [Nat.min_eq_right (Nat.le_of_not_lt h), List.getElem?_eq_none le_rfl,
      List.getElem?_eq_none (Nat.le_of_not_lt h)]

private theorem bitQuerySpec_nonempty : Nonempty BitQuerySpec := by
  classical
  let step : ((Universal.Desc × List Bool) × ℕ) → ℕ → Option (Option Bool) := fun q s =>
    (Universal.runWord q.1.1 q.1.2 s).map fun y => y[min y.length q.2]?
  have hstep : ComputableInPolyTime (fun r : (((Universal.Desc × List Bool) × ℕ) × ℕ) =>
      step r.1 r.2) (encProd encBitQueryInput encUnary)
      (encSilentOption (encSilentOption encBool)) := by
    have hrun : ComputableInPolyTime (fun r : (((Universal.Desc × List Bool) × ℕ) × ℕ) =>
        Universal.runWord r.1.1.1 r.1.1.2 r.2) (encProd encBitQueryInput encUnary)
        (encSilentOption encBits) :=
      Universal.computableInPolyTime_runWord (by polytime) (by polytime) (by polytime)
    have hbody : ComputableInPolyTime
        (fun p : (((Universal.Desc × List Bool) × ℕ) × ℕ) × List Bool =>
          p.2[min p.2.length p.1.1.2]?)
        (encProd (encProd encBitQueryInput encUnary) encBits) (encSilentOption encBool) := by
      have hidx : ComputableInPolyTime
          (fun p : (((Universal.Desc × List Bool) × ℕ) × ℕ) × List Bool =>
            min p.2.length p.1.1.2)
          (encProd (encProd encBitQueryInput encUnary) encBits) encUnary :=
        ComputableInPolyTime.binary_min_unary' (by polytime) (by polytime)
      exact ComputableInPolyTime.bitsGetElem? (by polytime) hidx
    exact hrun.optionMapWithInput hbody
  obtain ⟨k, State, _, tm, C, D, hrun, -⟩ := exists_unboundedSearch hstep
  have := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  refine ⟨⟨Universal.desc eS Universal.eBit tm, C, max 1 D, le_max_left 1 D, ?_⟩⟩
  intro c w y t m ho
  have hex : ∃ s, (step ((c, w), m) s).isSome := ⟨t, by simp [step, ho]⟩
  let t₀ := Nat.find hex
  have ht₀_le : t₀ ≤ t := Nat.find_min' hex (by simp [step, ho])
  obtain ⟨b₀, hb₀⟩ := Option.isSome_iff_exists.mp (Nat.find_spec hex)
  change step ((c, w), m) t₀ = some b₀ at hb₀
  obtain ⟨y₀, hy₀, hb⟩ := Option.map_eq_some_iff.mp hb₀
  have hy_eq : y₀ = y := Universal.runWord_eq_of_eq_some hy₀ ho
  subst hy_eq
  have hb_eq : b₀ = y₀[m]? := by
    rw [← hb, Nat.min_comm, getElem?_min_length]
  subst hb_eq
  have htm := hrun ((c, w), m) t₀ y₀[m]? (fun s hs => by simpa using Nat.find_min hex hs) hb₀
  refine Universal.runWord_mono ?_ (Universal.runWord_desc_of_computesInTimeAndSpace eS htm)
  exact (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) D)).trans
    (Nat.mul_le_mul_left C (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right 1 D)))

private noncomputable def bitQuerySpec : BitQuerySpec := Classical.choice bitQuerySpec_nonempty

/-- Universal query-length degree of the native `MultiTapeTM` bit-query compiler. -/
noncomputable def bitQueryDeg : ℕ := bitQuerySpec.deg

/-- `bitQueryDeg` is at least `1`. -/
theorem one_le_bitQueryDeg : 1 ≤ bitQueryDeg := bitQuerySpec.deg_pos

/-- Compile a machine `c` and input `w` into a bit-query description that answers binary query `m`
with the `m`-th bit of `c`'s output on `w`. -/
noncomputable def bitQueryDesc (c : Universal.Desc) (w : List Bool) : Universal.Desc :=
  Universal.hardwire bitQuerySpec.ctrl (delimit (encProd Universal.eDesc encBits (c, w)))

/-- Compiling `(c, w)` into its bit-query description `bitQueryDesc c w` is polynomial time. -/
theorem computableInPolyTime_bitQueryDesc :
    ComputableInPolyTime (fun p : Universal.Desc × List Bool => bitQueryDesc p.1 p.2)
      (encProd Universal.eDesc encBits) Universal.eDesc := by
  have h1 : ComputableInPolyTime
      (fun p : Universal.Desc × List Bool => encProd Universal.eDesc encBits p)
      (encProd Universal.eDesc encBits) encBits :=
    ComputableInPolyTime.encoding_comp ComputableInPolyTime.id'
  exact Universal.computableInPolyTime_hardwire_comp
    (ComputableInPolyTime.const bitQuerySpec.ctrl) (by polytime)

private theorem descLen_hardwire_pair_le {α : Type} (ctrl : Universal.Desc)
    (encA : α ↪ List Bool) :
    ∃ C : ℕ, ∀ (c : Universal.Desc) (a : α),
      Universal.descLen
          (Universal.hardwire ctrl (delimit (encProd Universal.eDesc encA (c, a)))) ≤
        C * (Universal.descLen c + (encA a).length + 1) ^ 2 := by
  let L := 2 * Universal.descLen ctrl + 6
  refine ⟨2500 * L ^ 2, fun c a => ?_⟩
  have hhw := Universal.Hardwire.descLen_hardwire_le ctrl
    (delimit (encProd Universal.eDesc encA (c, a)))
  have hlen : (encProd Universal.eDesc encBits
      (ctrl, delimit (encProd Universal.eDesc encA (c, a)))).length ≤
      L * (Universal.descLen c + (encA a).length + 1) := by
    simp only [length_encProd, length_delimit, Universal.descLen, encBits_apply, L]
    nlinarith
  calc Universal.descLen (Universal.hardwire ctrl (delimit (encProd Universal.eDesc encA (c, a))))
      ≤ 2500 * (encProd Universal.eDesc encBits
          (ctrl, delimit (encProd Universal.eDesc encA (c, a)))).length ^ 2 := hhw
    _ ≤ 2500 * (L * (Universal.descLen c + (encA a).length + 1)) ^ 2 :=
        Nat.mul_le_mul_left 2500 (Nat.pow_le_pow_left hlen 2)
    _ = 2500 * L ^ 2 * (Universal.descLen c + (encA a).length + 1) ^ 2 := by
        rw [Nat.mul_pow, Nat.mul_assoc]

/-- Quadratic upper bound on the encoded description length of `bitQueryDesc c w`. -/
theorem descLen_bitQueryDesc_le :
    ∃ C : ℕ, ∀ (c : Universal.Desc) (w : List Bool),
      Universal.descLen (bitQueryDesc c w) ≤ C * (Universal.descLen c + w.length + 1) ^ 2 := by
  obtain ⟨C, hC⟩ := descLen_hardwire_pair_le bitQuerySpec.ctrl encBits
  exact ⟨C, fun c w => by simpa only [bitQueryDesc, encBits_apply] using hC c w⟩

/-- Factored polynomial step bound for `bitQueryDesc c w` answering binary bit query `m`. -/
theorem bitQueryDesc_runWord_eq :
    ∃ C : ℕ, ∀ (c : Universal.Desc) (w y : List Bool) (t m : ℕ),
      Universal.runWord c w t = some y →
      Universal.runWord (bitQueryDesc c w) (encNat m)
        (C * (t + Universal.descLen c + w.length + 1) ^ bitQueryDeg *
          (m.size + 1) ^ bitQueryDeg) =
        some (encSilentOption encBool y[m]?) := by
  let D := bitQuerySpec.deg
  have hD : 1 ≤ D := bitQuerySpec.deg_pos
  let Ctot := 12 + bitQuerySpec.C * 8 ^ D
  refine ⟨Ctot, fun c w y t m ho => ?_⟩
  have hctrl := bitQuerySpec.runs c w y t m ho
  have hhw := Universal.runWord_hardwire bitQuerySpec.ctrl
    (delimit (encProd Universal.eDesc encBits (c, w))) (encNat m)
    (bitQuerySpec.C * (t + (encBitQueryInput ((c, w), m)).length + 1) ^ D)
  have hcat : delimit (encProd Universal.eDesc encBits (c, w)) ++ encNat m =
      encBitQueryInput ((c, w), m) := rfl
  rw [hcat, hctrl] at hhw
  refine Universal.runWord_mono ?_ hhw
  set A := t + Universal.descLen c + w.length + 1
  set M := m.size + 1
  have hA : 1 ≤ A := Nat.succ_pos _
  have hM : 1 ≤ M := Nat.succ_pos _
  have hlenIn : (encBitQueryInput ((c, w), m)).length =
      2 * (2 * Universal.descLen c + 1 + w.length) + 1 + m.size := by
    simp [encBitQueryInput, Universal.descLen, encNat_apply, Nat.size_eq_bits_len]
  have hprep : 2 * ((delimit (encProd Universal.eDesc encBits (c, w))).length +
      (encNat m).length) + 4 ≤ 12 * A ^ D * M ^ D := by
    have hlin : 2 * ((delimit (encProd Universal.eDesc encBits (c, w))).length +
        (encNat m).length) + 4 ≤ 12 * (A * M) := by
      simp only [length_delimit, length_encProd, Universal.descLen, encBits_apply, encNat_apply,
        ← Nat.size_eq_bits_len, A, M]
      nlinarith
    calc _ ≤ 12 * (A * M) := hlin
      _ ≤ 12 * (A * M) ^ D := Nat.mul_le_mul_left 12 (Nat.le_self_pow (by omega) _)
      _ = 12 * A ^ D * M ^ D := by rw [Nat.mul_pow, Nat.mul_assoc]
  have hsim : bitQuerySpec.C * (t + (encBitQueryInput ((c, w), m)).length + 1) ^ D ≤
      bitQuerySpec.C * 8 ^ D * A ^ D * M ^ D := by
    have hbase : t + (encBitQueryInput ((c, w), m)).length + 1 ≤ 8 * A * M := by
      rw [hlenIn]
      dsimp only [A, M]
      nlinarith
    calc _ ≤ bitQuerySpec.C * (8 * A * M) ^ D :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase D)
      _ = bitQuerySpec.C * 8 ^ D * A ^ D * M ^ D := by
          rw [Nat.mul_pow, Nat.mul_pow]
          ring
  change _ ≤ (12 + bitQuerySpec.C * 8 ^ D) * A ^ D * M ^ D
  nlinarith

/-- Whenever `c` computes `y` on `w` within `t` steps and the bit-query overhead fits inside
`n + 1`, `bitQueryDesc c w` is a succinct description of `y` at scale `n`. -/
theorem isSuccinctDesc_bitQueryDesc :
    ∃ C : ℕ, ∀ (c : Universal.Desc) (w y : List Bool) (t n : ℕ),
      Universal.runWord c w t = some y →
      y.length ≤ 2 ^ n →
      C * (t + Universal.descLen c + w.length + 1) ^ bitQueryDeg ≤ n + 1 →
      IsSuccinctDesc bitQueryDeg (bitQueryDesc c w) n y := by
  obtain ⟨C, hC⟩ := bitQueryDesc_runWord_eq
  refine ⟨C, fun c w y t n ho hlen hbd => ⟨hlen, fun m => ?_⟩⟩
  exact Universal.runWord_mono (Nat.mul_le_mul_right _ hbd) (hC c w y t m ho)

/-! ### Reconstruction from clocked succinct bit queries -/

/-- Reconstruct a bit string from a list of clocked `runWord` query responses at indices
`0, 1, ..., n`: returns `none` if any query timed out, otherwise collects the payload bits up to
the first empty out-of-bounds answer `[]`. -/
@[expose] def collectSuccinctBits (qs : List (Option (List Bool))) : Option (List Bool) :=
  if qs.all Option.isSome then
    let ws := qs.map (Option.getD · [])
    some ((ws.take (ws.idxOf [])).map fun w => w.getD 1 false)
  else none

/-- Reconstructing bits from clocked succinct bit-query responses is polynomial time. -/
theorem computableInPolyTime_collectSuccinctBits :
    ComputableInPolyTime collectSuccinctBits (encList (encSilentOption encBits))
      (encSilentOption encBits) := by
  have hall : ComputableInPolyTime (fun qs : List (Option (List Bool)) => qs.all Option.isSome)
      (encList (encSilentOption encBits)) encBool := by polytime
  have hws : ComputableInPolyTime (fun qs : List (Option (List Bool)) => qs.map (Option.getD · []))
      (encList (encSilentOption encBits)) (encList encBits) := by polytime
  have hidx : ComputableInPolyTime
      (fun qs : List (Option (List Bool)) => (qs.map (Option.getD · [])).idxOf [])
      (encList (encSilentOption encBits)) encUnary := by
    refine (ComputableInPolyTime.idxOfWithInput hws
      (ComputableInPolyTime.const [])).of_enc_eq fun qs => ?_
    congr 1
    induction qs.map (Option.getD · []) with
    | nil => rfl
    | cons a l ih =>
      simp only [List.idxOf_cons]
      have hbeq : (@BEq.beq (List Bool) instBEqOfDecidableEq a []) =
          (@BEq.beq (List Bool) List.instBEq a []) := by
        cases a <;> rfl
      rw [hbeq, ih]
  have htake : ComputableInPolyTime
      (fun qs : List (Option (List Bool)) =>
        (qs.map (Option.getD · [])).take ((qs.map (Option.getD · [])).idxOf []))
      (encList (encSilentOption encBits)) (encList encBits) :=
    ComputableInPolyTime.listTakeWithInput hws hidx
  have hbits : ComputableInPolyTime
      (fun qs : List (Option (List Bool)) =>
        ((qs.map (Option.getD · [])).take ((qs.map (Option.getD · [])).idxOf [])).map
          fun w => w.getD 1 false)
      (encList (encSilentOption encBits)) encBits :=
    ComputableInPolyTime.mapToBitsWithInput htake
      (ComputableInPolyTime.bitsGetDWithInput (by polytime) (ComputableInPolyTime.const 1) false)
  have h := ComputableInPolyTime.ite' hall ((ComputableInPolyTime.optionSome encBits).comp hbits)
    (ComputableInPolyTime.const none)
  exact h.of_enc_eq fun _ => rfl

private theorem idxOf_eq_of_lt_ne {α : Type*} [BEq α] [LawfulBEq α] (a : α) :
    ∀ (l : List α) (k : ℕ) (hle : k ≤ l.length),
      (∀ i (hi : i < k), l[i]'(hi.trans_le hle) ≠ a) →
      (∀ hk : k < l.length, l[k] = a) → l.idxOf a = k
  | [], 0, _, _, _ => rfl
  | x :: xs, 0, _, _, h => by
    have hx : x = a := h (Nat.zero_lt_succ _)
    simp [hx]
  | x :: xs, k + 1, hle, hlt, h => by
    have hne : x ≠ a := hlt 0 (Nat.zero_lt_succ k)
    have hbeq : (x == a) = false := beq_false_of_ne hne
    rw [List.idxOf_cons]
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    rw [idxOf_eq_of_lt_ne a xs k (by simpa using hle)
      (fun i hi => hlt (i + 1) (Nat.succ_lt_succ hi))
      (fun hk => h (Nat.succ_lt_succ hk))]

/-- If every bit query `m ≤ n` of `x` (with `x.length ≤ n + 1`) halts with its succinct answer
within `t` steps, then `collectSuccinctBits` recovers `some x`. -/
theorem collectSuccinctBits_eq_some {c : Universal.Desc} {n t : ℕ} {x : List Bool}
    (hlen : x.length ≤ n + 1)
    (hrun : ∀ m ≤ n,
      Universal.runWord c (encNat m) t = some (encSilentOption encBool x[m]?)) :
    collectSuccinctBits ((List.range (n + 1)).map fun m => Universal.runWord c (encNat m) t) =
      some x := by
  have hall : ((List.range (n + 1)).map fun m => Universal.runWord c (encNat m) t).all
      Option.isSome = true := by
    rw [List.all_eq_true]
    intro o ho
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ho
    rw [hrun m (Nat.lt_succ_iff.mp (List.mem_range.mp hm))]
    rfl
  set ws := ((List.range (n + 1)).map fun m => Universal.runWord c (encNat m) t).map
    (Option.getD · [])
  have hws_eq : ws = (List.range (n + 1)).map fun m => encSilentOption encBool x[m]? := by
    simp only [ws, List.map_map, Function.comp_def]
    refine List.map_congr_left fun m hm => ?_
    rw [hrun m (Nat.lt_succ_iff.mp (List.mem_range.mp hm)), Option.getD_some]
  have hidx : ws.idxOf [] = x.length := by
    rw [hws_eq]
    refine idxOf_eq_of_lt_ne [] _ x.length (by simpa using hlen) (fun i hi => ?_) (fun hk => ?_)
    · simp [List.getElem?_eq_getElem hi]
    · simp
  simp only [collectSuccinctBits, hall, ↓reduceIte, Option.some.injEq]
  change (ws.take (ws.idxOf [])).map (fun w => w.getD 1 false) = x
  rw [hidx, hws_eq]
  refine List.ext_getElem (by simp [Nat.min_eq_left hlen]) fun i hi₁ hi₂ => ?_
  have hin : i < n + 1 := lt_of_lt_of_le hi₂ hlen
  simp [List.getElem?_eq_getElem hi₂]

/-! ### Universal evaluator for succinct machine descriptions -/

private abbrev SuccinctEvalIn := (Universal.Desc × ℕ) × List Bool

private abbrev encSuccinctEvalInput : SuccinctEvalIn ↪ List Bool :=
  encProd (encProd Universal.eDesc encNat) encBits

private def succinctEvalStep (q : SuccinctEvalIn) (t : ℕ) :
    Option (List Bool) :=
  if t ≤ q.1.2 then none
  else
    let qs := (List.range (min t (q.1.2 + 1))).map fun m =>
      Universal.runWord q.1.1 (encNat m) t
    (collectSuccinctBits qs).elim none fun x =>
      Universal.runWord (Universal.decodeDesc x) q.2 t

private theorem computableInPolyTime_succinctEvalStep :
    ComputableInPolyTime (fun r : SuccinctEvalIn × ℕ => succinctEvalStep r.1 r.2)
      (encProd encSuccinctEvalInput encUnary) (encSilentOption encBits) := by
  let encA := encProd encSuccinctEvalInput encUnary
  have hcond : ComputableInPolyTime (fun r : SuccinctEvalIn × ℕ => decide (r.2 ≤ r.1.1.2))
      encA encBool :=
    ComputableInPolyTime.binary_le' (ComputableInPolyTime.unary_to_binary.comp (by polytime))
      (by polytime)
  have hrange : ComputableInPolyTime
      (fun r : SuccinctEvalIn × ℕ => List.range (min r.2 (r.1.1.2 + 1))) encA (encList encUnary) :=
    ComputableInPolyTime.range.comp (ComputableInPolyTime.binary_min_unary' (by polytime)
      (ComputableInPolyTime.binary_add' (by polytime) (ComputableInPolyTime.const 1)))
  have hqBody : ComputableInPolyTime
      (fun p : (SuccinctEvalIn × ℕ) × ℕ => Universal.runWord p.1.1.1.1 (encNat p.2) p.1.2)
      (encProd encA encUnary) (encSilentOption encBits) :=
    Universal.computableInPolyTime_runWord (by polytime)
      (ComputableInPolyTime.encoding_comp (ComputableInPolyTime.unary_to_binary.comp (by polytime)))
      (by polytime)
  have hcol : ComputableInPolyTime
      (fun r : SuccinctEvalIn × ℕ => collectSuccinctBits
        ((List.range (min r.2 (r.1.1.2 + 1))).map fun m =>
          Universal.runWord r.1.1.1 (encNat m) r.2))
      encA (encSilentOption encBits) :=
    computableInPolyTime_collectSuccinctBits.comp (ComputableInPolyTime.mapWithInput hrange hqBody)
  let bodyFn : (SuccinctEvalIn × ℕ) → List Bool → Option (List Bool) :=
    fun r x => Universal.runWord (Universal.decodeDesc x) r.1.2 r.2
  have hrunD : ComputableInPolyTime (fun p : (SuccinctEvalIn × ℕ) × List Bool => bodyFn p.1 p.2)
      (encProd encA encBits) (encSilentOption encBits) :=
    Universal.computableInPolyTime_runWord
      (Universal.computableInPolyTime_decodeDesc.comp (by polytime)) (by polytime) (by polytime)
  have hnone : ComputableInPolyTime
      (fun _ : SuccinctEvalIn × ℕ => (none : Option (List Bool))) encA (encSilentOption encBits) :=
    ComputableInPolyTime.const none
  have helim := hcol.optionElimWithInput hnone hrunD
  exact (ComputableInPolyTime.ite' hcond hnone helim).of_enc_eq fun r => by
    unfold succinctEvalStep
    simp [bodyFn]

private theorem succinctEvalStep_eq_some_of_succinct {c d : Universal.Desc} {n s : ℕ}
    {w o : List Bool} (hsucc : IsSuccinctDesc bitQueryDeg c n (Universal.eDesc d))
    (hlen : Universal.descLen d ≤ n + 1)
    (h : succinctEvalStep ((c, n), w) s = some o) :
    Universal.runWord d w s = some o := by
  by_cases hle : s ≤ n
  · simp [succinctEvalStep, hle] at h
  · simp only [succinctEvalStep, hle, ↓reduceIte] at h
    have hmin : min s (n + 1) = n + 1 := Nat.min_eq_right (by omega)
    rw [hmin] at h
    set qs := (List.range (n + 1)).map fun m => Universal.runWord c (encNat m) s
    cases hcol : collectSuccinctBits qs with
    | none => simp [hcol] at h
    | some x =>
      have hall : qs.all Option.isSome = true := by
        by_contra hfa
        simp [collectSuccinctBits, hfa] at hcol
      have hrun : ∀ m ≤ n,
          Universal.runWord c (encNat m) s =
            some (encSilentOption encBool (Universal.eDesc d)[m]?) := by
        intro m hm
        have hmem : Universal.runWord c (encNat m) s ∈ qs :=
          List.mem_map.mpr ⟨m, List.mem_range.mpr (by omega), rfl⟩
        obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp hall _ hmem)
        rw [hu, Universal.runWord_eq_of_eq_some hu (hsucc.2 m)]
      have hx : x = Universal.eDesc d :=
        Option.some.inj (hcol.symm.trans (collectSuccinctBits_eq_some hlen hrun))
      rw [hcol, hx, Option.elim_some, Universal.decodeDesc_eDesc] at h
      exact h

private structure SuccinctEvalSpec where
  ctrl : Universal.Desc
  C : ℕ
  D : ℕ
  runs : ∀ (c d : Universal.Desc) (n t : ℕ) (w o : List Bool),
    IsSuccinctDesc bitQueryDeg c n (Universal.eDesc d) →
    Universal.descLen d ≤ n + 1 →
    Universal.runWord d w t = some o →
    Universal.runWord ctrl (encSuccinctEvalInput ((c, n), w))
      (C * (max t ((n + 1) * (n.size + 1) ^ bitQueryDeg) +
        (encSuccinctEvalInput ((c, n), w)).length + 1) ^ D) = some o
  halts_iff : ∀ (c d : Universal.Desc) (n : ℕ) (w o : List Bool),
    IsSuccinctDesc bitQueryDeg c n (Universal.eDesc d) →
    Universal.descLen d ≤ n + 1 →
    ((∃ t, Universal.runWord ctrl (encSuccinctEvalInput ((c, n), w)) t = some o) ↔
      ∃ t, Universal.runWord d w t = some o)

private theorem succinctEvalSpec_nonempty : Nonempty SuccinctEvalSpec := by
  classical
  obtain ⟨k, State, _, tm, C, D, hrun, hhalts⟩ :=
    exists_unboundedSearch computableInPolyTime_succinctEvalStep
  have := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  let ctrl := Universal.desc eS Universal.eBit tm
  have hstep_at : ∀ {c d : Universal.Desc} {n t : ℕ} {w o : List Bool},
      IsSuccinctDesc bitQueryDeg c n (Universal.eDesc d) →
      Universal.descLen d ≤ n + 1 →
      Universal.runWord d w t = some o →
      succinctEvalStep ((c, n), w) (max t ((n + 1) * (n.size + 1) ^ bitQueryDeg)) = some o := by
    intro c d n t w o hsucc hlen ho
    set T := max t ((n + 1) * (n.size + 1) ^ bitQueryDeg)
    have hTge : n + 1 ≤ T :=
      (Nat.le_mul_of_pos_right (n + 1) (Nat.pow_pos (Nat.succ_pos _))).trans (le_max_right _ _)
    have hnotle : ¬ T ≤ n := by omega
    have hmin : min T (n + 1) = n + 1 := Nat.min_eq_right hTge
    have hq : ∀ m ≤ n, Universal.runWord c (encNat m) T =
        some (encSilentOption encBool (Universal.eDesc d)[m]?) := fun m hm =>
      Universal.runWord_mono ((Nat.mul_le_mul_left (n + 1)
        (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.size_le_size hm) 1) _)).trans
        (le_max_right _ _)) (hsucc.2 m)
    simp only [succinctEvalStep, hnotle, ↓reduceIte, hmin, collectSuccinctBits_eq_some hlen hq,
      Option.elim_some, Universal.decodeDesc_eDesc]
    exact Universal.runWord_mono (le_max_left _ _) ho
  have hruns : ∀ (c d : Universal.Desc) (n t : ℕ) (w o : List Bool),
      IsSuccinctDesc bitQueryDeg c n (Universal.eDesc d) → Universal.descLen d ≤ n + 1 →
      Universal.runWord d w t = some o →
      Universal.runWord ctrl (encSuccinctEvalInput ((c, n), w))
        (C * (max t ((n + 1) * (n.size + 1) ^ bitQueryDeg) +
          (encSuccinctEvalInput ((c, n), w)).length + 1) ^ D) = some o := by
    intro c d n t w o hsucc hlen ho
    have hT := hstep_at hsucc hlen ho
    have hex : ∃ s, (succinctEvalStep ((c, n), w) s).isSome :=
      ⟨_, Option.isSome_iff_exists.mpr ⟨o, hT⟩⟩
    let t₀ := Nat.find hex
    have ht₀_le : t₀ ≤ max t ((n + 1) * (n.size + 1) ^ bitQueryDeg) :=
      Nat.find_min' hex (Option.isSome_iff_exists.mpr ⟨o, hT⟩)
    obtain ⟨o₀, ho₀⟩ := Option.isSome_iff_exists.mp (Nat.find_spec hex)
    have ho_eq : o₀ = o := Universal.runWord_eq_of_eq_some
      (succinctEvalStep_eq_some_of_succinct hsucc hlen ho₀) ho
    subst ho_eq
    have htm := hrun ((c, n), w) t₀ o₀ (fun s hs => by simpa using Nat.find_min hex hs) ho₀
    exact Universal.runWord_mono (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) D))
      (Universal.runWord_desc_of_computesInTimeAndSpace eS htm)
  refine ⟨⟨ctrl, C, D, hruns, fun c d n w o hsucc hlen =>
    ⟨fun ⟨t', ht'⟩ => ?_, fun ⟨t, ht⟩ => ⟨_, hruns c d n t w o hsucc hlen ht⟩⟩⟩⟩
  have hH : tm.Halts (encSuccinctEvalInput ((c, n), w)) :=
    (Universal.Desc.halts_desc eS Universal.eBit tm _).mp
      (Universal.exists_runWord_isSome_iff_halts.mp ⟨t', Option.isSome_iff_exists.mpr ⟨o, ht'⟩⟩)
  obtain ⟨s, hs⟩ := (hhalts ((c, n), w)).mp hH
  obtain ⟨o', ho'⟩ := Option.isSome_iff_exists.mp hs
  have hdRun := succinctEvalStep_eq_some_of_succinct hsucc hlen ho'
  have hback := hruns c d n s w o' hsucc hlen hdRun
  exact ⟨s, Universal.runWord_eq_of_eq_some ht' hback ▸ hdRun⟩

private noncomputable def succinctEvalSpec : SuccinctEvalSpec :=
  Classical.choice succinctEvalSpec_nonempty

/-- Universal evaluator compiling a succinct bit-query description `(c, n)` into a `Universal.Desc`
that reconstructs the described machine `d` (`descLen d ≤ n + 1`) and executes it. -/
noncomputable def succinctEvalDesc (c : Universal.Desc) (n : ℕ) : Universal.Desc :=
  Universal.hardwire succinctEvalSpec.ctrl (delimit (encProd Universal.eDesc encNat (c, n)))

/-- Compiling `(c, n)` into `succinctEvalDesc c n` is polynomial time. -/
theorem computableInPolyTime_succinctEvalDesc :
    ComputableInPolyTime (fun p : Universal.Desc × ℕ => succinctEvalDesc p.1 p.2)
      (encProd Universal.eDesc encNat) Universal.eDesc := by
  have h1 : ComputableInPolyTime
      (fun p : Universal.Desc × ℕ => encProd Universal.eDesc encNat p)
      (encProd Universal.eDesc encNat) encBits :=
    ComputableInPolyTime.encoding_comp ComputableInPolyTime.id'
  exact Universal.computableInPolyTime_hardwire_comp
    (ComputableInPolyTime.const succinctEvalSpec.ctrl) (by polytime)

/-- Quadratic upper bound on the encoded description length of `succinctEvalDesc c n`. -/
theorem descLen_succinctEvalDesc_le :
    ∃ C : ℕ, ∀ (c : Universal.Desc) (n : ℕ),
      Universal.descLen (succinctEvalDesc c n) ≤ C * (Universal.descLen c + n.size + 1) ^ 2 := by
  obtain ⟨C, hC⟩ := descLen_hardwire_pair_le succinctEvalSpec.ctrl encNat
  exact ⟨C, fun c n => by
    simpa only [succinctEvalDesc, encNat_apply, Nat.size_eq_bits_len] using hC c n⟩

/-- Polynomial step-count transfer for `succinctEvalDesc c n` executing a succinctly described
machine `d` (`descLen d ≤ n + 1`). -/
theorem succinctEvalDesc_runWord_eq :
    ∃ C D : ℕ, ∀ (c d : Universal.Desc) (n t : ℕ) (w o : List Bool),
      IsSuccinctDesc bitQueryDeg c n (Universal.eDesc d) →
      Universal.descLen d ≤ n + 1 →
      Universal.runWord d w t = some o →
      Universal.runWord (succinctEvalDesc c n) w
        (C * (t + (n + 1) * (n.size + 1) ^ bitQueryDeg + Universal.descLen c + w.length + 1) ^ D) =
        some o := by
  let D := max 1 succinctEvalSpec.D
  refine ⟨12 + succinctEvalSpec.C * 8 ^ succinctEvalSpec.D, D, fun c d n t w o hsucc hlen ho => ?_⟩
  have hctrl := succinctEvalSpec.runs c d n t w o hsucc hlen ho
  have hhw := Universal.runWord_hardwire succinctEvalSpec.ctrl
    (delimit (encProd Universal.eDesc encNat (c, n))) w
    (succinctEvalSpec.C * (max t ((n + 1) * (n.size + 1) ^ bitQueryDeg) +
      (encSuccinctEvalInput ((c, n), w)).length + 1) ^ succinctEvalSpec.D)
  have hcat : delimit (encProd Universal.eDesc encNat (c, n)) ++ w =
      encSuccinctEvalInput ((c, n), w) := rfl
  rw [hcat, hctrl] at hhw
  refine Universal.runWord_mono ?_ hhw
  set B := t + (n + 1) * (n.size + 1) ^ bitQueryDeg + Universal.descLen c + w.length + 1
  have hB : 1 ≤ B := Nat.succ_pos _
  have hns : n.size ≤ (n + 1) * (n.size + 1) ^ bitQueryDeg := by
    have h1 : 1 ≤ n + 1 := Nat.succ_pos n
    have h2 : n.size ≤ (n.size + 1) ^ bitQueryDeg :=
      (Nat.le_succ _).trans (Nat.le_self_pow (Nat.ne_of_gt one_le_bitQueryDeg) _)
    nlinarith
  have hprep : 2 * ((delimit (encProd Universal.eDesc encNat (c, n))).length + w.length) + 4 ≤
      12 * B ^ D := by
    have hlin : 2 * ((delimit (encProd Universal.eDesc encNat (c, n))).length + w.length) + 4 ≤
        12 * B := by
      have hlenP : (delimit (encProd Universal.eDesc encNat (c, n))).length =
          2 * (2 * Universal.descLen c + 1 + n.size) + 1 := by
        simp [Universal.descLen, encNat_apply, Nat.size_eq_bits_len]
      rw [hlenP]
      dsimp only [B]
      nlinarith [hns]
    exact hlin.trans (Nat.mul_le_mul_left 12
      (by simpa only [pow_one] using Nat.pow_le_pow_right hB (le_max_left 1 succinctEvalSpec.D)))
  have hsim : succinctEvalSpec.C * (max t ((n + 1) * (n.size + 1) ^ bitQueryDeg) +
      (encSuccinctEvalInput ((c, n), w)).length + 1) ^ succinctEvalSpec.D ≤
      succinctEvalSpec.C * 8 ^ succinctEvalSpec.D * B ^ D := by
    have hbase : max t ((n + 1) * (n.size + 1) ^ bitQueryDeg) +
        (encSuccinctEvalInput ((c, n), w)).length + 1 ≤ 8 * B := by
      have hmax : max t ((n + 1) * (n.size + 1) ^ bitQueryDeg) ≤
          t + (n + 1) * (n.size + 1) ^ bitQueryDeg := by omega
      have hlenIn : (encSuccinctEvalInput ((c, n), w)).length =
          2 * (2 * Universal.descLen c + 1 + n.size) + 1 + w.length := by
        simp [encSuccinctEvalInput, Universal.descLen, encNat_apply, Nat.size_eq_bits_len]
      rw [hlenIn]
      dsimp only [B]
      nlinarith [hns, hmax]
    calc _ ≤ succinctEvalSpec.C * (8 * B) ^ succinctEvalSpec.D :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase _)
      _ = succinctEvalSpec.C * 8 ^ succinctEvalSpec.D * B ^ succinctEvalSpec.D := by
          rw [Nat.mul_pow, Nat.mul_assoc]
      _ ≤ succinctEvalSpec.C * 8 ^ succinctEvalSpec.D * B ^ D :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB (le_max_right 1 succinctEvalSpec.D))
  exact (Nat.add_le_add hprep hsim).trans_eq (Nat.add_mul _ _ _).symm

/-- Exact input-output equivalence between `succinctEvalDesc c n` and the described machine `d`. -/
theorem succinctEvalDesc_runWord_iff {c d : Universal.Desc} {n : ℕ} {w o : List Bool}
    (hsucc : IsSuccinctDesc bitQueryDeg c n (Universal.eDesc d))
    (hlen : Universal.descLen d ≤ n + 1) :
    (∃ t, Universal.runWord (succinctEvalDesc c n) w t = some o) ↔
      ∃ t, Universal.runWord d w t = some o := by
  rw [← succinctEvalSpec.halts_iff c d n w o hsucc hlen]
  have hcat : delimit (encProd Universal.eDesc encNat (c, n)) ++ w =
      encSuccinctEvalInput ((c, n), w) := rfl
  constructor
  · rintro ⟨t, ht⟩
    have h1 := Universal.runWord_mono (Nat.le_add_left t
      (2 * ((delimit (encProd Universal.eDesc encNat (c, n))).length + w.length) + 4)) ht
    rw [succinctEvalDesc, Universal.runWord_hardwire, hcat] at h1
    exact ⟨t, h1⟩
  · rintro ⟨t, ht⟩
    refine ⟨2 * ((delimit (encProd Universal.eDesc encNat (c, n))).length + w.length) + 4 + t, ?_⟩
    rw [succinctEvalDesc, Universal.runWord_hardwire, hcat]
    exact ht

/-! ### Non-vacuity and boundary witnesses -/

-- Empty-word and 1-bit `IsSuccinctDesc` witnesses plus exact `collectSuccinctBits` recovery.
private example :
    ∃ (c : Universal.Desc) (n : ℕ),
      IsSuccinctDesc bitQueryDeg c n [] ∧
      collectSuccinctBits ((List.range (n + 1)).map fun m =>
        Universal.runWord c (encNat m) ((n + 1) * (n.size + 1) ^ bitQueryDeg)) = some [] := by
  obtain ⟨d, Cd, Kd, hd⟩ := Universal.exists_desc_of_polyTime (enc := encBits)
    (ComputableInPolyTime.const [])
  obtain ⟨Cbq, hbq⟩ := isSuccinctDesc_bitQueryDesc
  let n := Cbq * (Cd * 1 ^ Kd + Universal.descLen d + 0 + 1) ^ bitQueryDeg
  have hsucc : IsSuccinctDesc bitQueryDeg (bitQueryDesc d []) n [] :=
    hbq d [] [] (Cd * 1 ^ Kd) n (hd []) (Nat.zero_le _) (Nat.le_succ _)
  refine ⟨bitQueryDesc d [], n, hsucc, collectSuccinctBits_eq_some (Nat.zero_le _) fun m hm => ?_⟩
  exact Universal.runWord_mono
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.size_le_size hm) 1) _))
    (hsucc.2 m)

private example :
    ∃ (c : Universal.Desc) (n : ℕ),
      IsSuccinctDesc bitQueryDeg c n [true] ∧
      collectSuccinctBits ((List.range (n + 1)).map fun m =>
        Universal.runWord c (encNat m) ((n + 1) * (n.size + 1) ^ bitQueryDeg)) = some [true] := by
  obtain ⟨Cbq, hbq⟩ := isSuccinctDesc_bitQueryDesc
  let d := Universal.constBitDesc true
  let n := Cbq * (1 + Universal.descLen d + 0 + 1) ^ bitQueryDeg
  have hsucc : IsSuccinctDesc bitQueryDeg (bitQueryDesc d []) n [true] :=
    hbq d [] [true] 1 n (Universal.runWord_constBitDesc true [] le_rfl)
      (Nat.one_le_pow n 2 (by omega)) (Nat.le_succ _)
  refine ⟨bitQueryDesc d [], n, hsucc, collectSuccinctBits_eq_some (by simp) fun m hm => ?_⟩
  exact Universal.runWord_mono
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.size_le_size hm) 1) _))
    (hsucc.2 m)

-- `collectSuccinctBits` truncates at the first empty terminator `[]` and rejects timed-out `none`.
private example :
    collectSuccinctBits [some [true, true], some [], some [true, false]] = some [true] ∧
    collectSuccinctBits [some [true, true], none, some []] = none :=
  ⟨rfl, rfl⟩

-- A constant word `x = [true, false, true]` admits a succinct bit-query description via
-- `bitQueryDesc` that reconstructs `x` exactly via `collectSuccinctBits`.
private example :
    ∃ (c : Universal.Desc) (n : ℕ),
      IsSuccinctDesc bitQueryDeg c n [true, false, true] ∧
      collectSuccinctBits ((List.range (n + 1)).map fun m =>
        Universal.runWord c (encNat m) ((n + 1) * (n.size + 1) ^ bitQueryDeg)) =
        some [true, false, true] := by
  obtain ⟨d, Cd, Kd, hd⟩ := Universal.exists_desc_of_polyTime (enc := encBits)
    (ComputableInPolyTime.const [true, false, true])
  obtain ⟨Cbq, hbq⟩ := isSuccinctDesc_bitQueryDesc
  let n := max 2 (Cbq * (Cd * 1 ^ Kd + Universal.descLen d + 0 + 1) ^ bitQueryDeg)
  have hsucc : IsSuccinctDesc bitQueryDeg (bitQueryDesc d []) n [true, false, true] :=
    hbq d [] [true, false, true] (Cd * 1 ^ Kd) n (hd [])
      (le_trans (by decide : 3 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
      (le_trans (le_max_right _ _) (Nat.le_succ _))
  have hlen3 : [true, false, true].length ≤ n + 1 := by
    have : 2 ≤ n := le_max_left _ _
    simp only [List.length_cons, List.length_nil]
    omega
  refine ⟨bitQueryDesc d [], n, hsucc, collectSuccinctBits_eq_some hlen3 fun m hm => ?_⟩
  exact Universal.runWord_mono
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.size_le_size hm) 1) _))
    (hsucc.2 m)

end Cslib.Complexity.MIPStar
