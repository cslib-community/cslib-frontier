/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.SymCircuitValue.Encoding

/-!
# Bit-level validation predicate and instance reconstruction

This module formalizes the structural bit-level validity predicate
`Cslib.Complexity.SymCircuitValue.ValidWord` on arbitrary binary words `w : List Bool` with parsed
header `(d, s, m, n, out)` and proves its exact correspondence with encoded
`SymCircuitValueInstance` values satisfying the logarithmic depth cap.

## Main definitions

* `Cslib.Complexity.SymCircuitValue.isLeafBit`, `Cslib.Complexity.SymCircuitValue.isInternalBit`:
  bit-level leaf vs. internal-gate classification from the thermometer depth table.
* `Cslib.Complexity.SymCircuitValue.ValidLeafCA`,
  `Cslib.Complexity.SymCircuitValue.ValidInternalCA`,
  `Cslib.Complexity.SymCircuitValue.ValidCAAt`: gate-level child and accepting-weight validity
  structures checked by the counter program's `valCABlock`.
* `Cslib.Complexity.SymCircuitValue.ValidWord`: full bit-level structural validity predicate for
  candidate encodings of depth at most `c * (Nat.log2 w.length + 1)`.

## Main results

* `Cslib.Complexity.SymCircuitValue.exists_instance_of_validWord`: every bitstring satisfying
  `ValidWord c w d s m n out` is the exact encoding of a reconstructed `SymCircuitValueInstance`.
* `Cslib.Complexity.SymCircuitValue.validWord_of_instance`: every depth-bounded
  `SymCircuitValueInstance` encodes to a word satisfying `ValidWord`.
* `Cslib.Complexity.SymCircuitValue.validWord_header_unique`: prefix-freeness of `headerBits`
  forces any two valid parses of the same word to agree on `(d, s, m, n, out)`.

## Implementation notes

Per-gate child and accepting-weight obligations are structured as named `Prop`-valued records
(`ValidLeafCA`, `ValidInternalCA`, `ValidCAAt`) rather than nested conjunctions so both the
verification proofs and the top-level membership theorem access individual invariants by field
name. Thermometer-code decoding and one-hot table verification use local `List.range` and
row-major index helpers (`mul_add_lt`, `length_filter_range_le_one_iff`).
-/

public section

namespace Cslib.Complexity.SymCircuitValue

open Cslib.Catalytic
open SymCircuitValueInstance

/-! ### Shared arithmetic and `List.range` helpers -/

/-- A 2D row-major index `g * k + t` lies strictly below `s * k` whenever `g < s` and `t < k`. -/
theorem mul_add_lt {g s t k : ℕ} (hg : g < s) (ht : t < k) :
    g * k + t < s * k := by
  calc g * k + t < g * k + k := Nat.add_lt_add_left ht _
    _ = (g + 1) * k := by rw [Nat.succ_mul]
    _ ≤ s * k := Nat.mul_le_mul_right k hg

private theorem section_decomp {idx off s k : ℕ} (hk : 0 < k) (hlo : off ≤ idx)
    (hhi : idx < off + s * k) : ∃ g t, g < s ∧ t < k ∧ off + g * k + t = idx := by
  refine ⟨(idx - off) / k, (idx - off) % k, ?_, Nat.mod_lt _ hk, ?_⟩
  · exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
  · have hdm := Nat.div_add_mod (idx - off) k
    rw [Nat.mul_comm] at hdm
    omega

private theorem filter_range_of_lt {n k : ℕ} {f : ℕ → Bool} (hk : k ≤ n)
    (ht : ∀ j < k, f j = true) (hf : ∀ j, k ≤ j → j < n → f j = false) :
    (List.range n).filter f = List.range k := by
  have hsplit : List.range n = List.range k ++ (List.range (n - k)).map (· + k) := by
    refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
    by_cases hik : i < k
    · rw [List.getElem_append_left (by simp; omega)]
      simp
    · rw [List.getElem_append_right (by simp; omega)]
      simp
      omega
  rw [hsplit, List.filter_append, List.filter_eq_self.mpr, List.filter_eq_nil_iff.mpr]
  · simp
  · intro x hx
    rw [List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [List.mem_range] at hy
    simp [hf (y + k) (by omega) (by omega)]
  · intro x hx
    rw [List.mem_range] at hx
    exact ht x hx

private theorem filter_range_eq_singleton {n t0 : ℕ} (ht0 : t0 < n) :
    (List.range n).filter (fun t => decide (t0 = t)) = [t0] := by
  have hsub : ∀ x, x ∈ (List.range n).filter (fun t => decide (t0 = t)) ↔ x = t0 := by
    intro x
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨fun h => h.2.symm, fun h => ⟨h ▸ ht0, h.symm⟩⟩
  cases hfl : (List.range n).filter (fun t => decide (t0 = t)) with
  | nil =>
    have hmem : t0 ∈ (List.range n).filter (fun t => decide (t0 = t)) := (hsub t0).mpr rfl
    rw [hfl] at hmem
    cases hmem
  | cons a rest =>
    have ha : a = t0 := (hsub a).mp (by simp [hfl])
    rw [ha] at hfl ⊢
    cases rest with
    | nil => rfl
    | cons b rest' =>
      have hb : b = t0 := (hsub b).mp (by simp [hfl])
      rw [hb] at hfl
      have hnd : (t0 :: t0 :: rest').Nodup := hfl ▸ List.nodup_range.filter _
      simp at hnd

/-- Filtering `List.range n` leaves at most one element iff the predicate holds at most once. -/
theorem length_filter_range_le_one_iff {n : ℕ} {p : ℕ → Bool} :
    ((List.range n).filter p).length ≤ 1 ↔
      ∀ a < n, ∀ b < n, p a = true → p b = true → a = b := by
  constructor
  · intro hle a ha b hb hpa hpb
    have hmemA : a ∈ (List.range n).filter p :=
      List.mem_filter.mpr ⟨List.mem_range.mpr ha, hpa⟩
    have hmemB : b ∈ (List.range n).filter p :=
      List.mem_filter.mpr ⟨List.mem_range.mpr hb, hpb⟩
    cases hfl : (List.range n).filter p with
    | nil =>
      rw [hfl] at hmemA
      cases hmemA
    | cons x rest =>
      cases rest with
      | nil =>
        rw [hfl, List.mem_singleton] at hmemA hmemB
        exact hmemA.trans hmemB.symm
      | cons y rest' =>
        rw [hfl] at hle
        simp at hle
  · intro huniq
    cases hfl : (List.range n).filter p with
    | nil => simp
    | cons a rest =>
      cases rest with
      | nil => simp
      | cons b rest' =>
        have ha := List.mem_filter.mp (show a ∈ (List.range n).filter p by simp [hfl])
        have hb := List.mem_filter.mp (show b ∈ (List.range n).filter p by simp [hfl])
        have hab : a = b :=
          huniq a (List.mem_range.mp ha.1) b (List.mem_range.mp hb.1) ha.2 hb.2
        have hnd : (a :: b :: rest').Nodup := hfl ▸ List.nodup_range.filter _
        subst hab
        simp at hnd

/-! ### Bit-level table predicates and gate-level validity structures -/

/-- Bit-level predicate asserting that gate `g` has thermometer depth `0` (a leaf gate). -/
abbrev isLeafBit (w : List Bool) (d s m n out g : ℕ) : Prop :=
  d = 0 ∨ w.getD (depthOffset d s m n out + g * d) false = false

/-- Bit-level predicate asserting that gate `g` has positive thermometer depth (internal gate). -/
abbrev isInternalBit (w : List Bool) (d s m n out g : ℕ) : Prop :=
  0 < d ∧ w.getD (depthOffset d s m n out + g * d) false = true

theorem isInternalBit_iff_not_isLeafBit {w : List Bool} {d s m n out g : ℕ} :
    isInternalBit w d s m n out g ↔ ¬ isLeafBit w d s m n out g := by
  unfold isInternalBit isLeafBit
  cases hb : w.getD (depthOffset d s m n out + g * d) false with
  | false =>
    simp
  | true =>
    simp only [Bool.true_eq_false, or_false, and_true]
    omega

/-- Whether child slot `p` of gate `g` has at least one `true` entry in `childBits`. -/
abbrev childSlotActive (w : List Bool) (d s m n out g p : ℕ) : Bool :=
  (List.range s).any fun h => w.getD (childOffset d s m n out + (g * m + p) * s + h) false

/-- Number of active child slots (fan-in) of gate `g` in `childBits`. -/
abbrev gateDegree (w : List Bool) (d s m n out g : ℕ) : ℕ :=
  ((List.range m).filter (childSlotActive w d s m n out g)).length

/-- Thermometer monotonicity of `depthBits` across all `s` gates. -/
abbrev DepthMono (w : List Bool) (d s m n out : ℕ) : Prop :=
  ∀ g < s, ∀ j, j + 1 < d →
    w.getD (depthOffset d s m n out + g * d + (j + 1)) false = true →
    w.getD (depthOffset d s m n out + g * d + j) false = true

/-- One-hot leaf-table count invariant across all `s` gates (`1` on leaves, `0` on internal
gates). -/
abbrev LeafCountValid (w : List Bool) (d s m n out : ℕ) : Prop :=
  ∀ g < s,
    ((List.range (n + 2)).filter fun t =>
        w.getD (leafOffset d s m n out + g * (n + 2) + t) false).length =
      if isLeafBit w d s m n out g then 1 else 0

/-- Child-table and accepting-weight-table validity for a depth-`0` (leaf) gate `g`. -/
structure ValidLeafCA (w : List Bool) (d s m n out g : ℕ) : Prop where
  /-- All `m * s` child bits of a leaf gate are `false`. -/
  child_zero : ∀ p < m, ∀ h < s,
    w.getD (childOffset d s m n out + (g * m + p) * s + h) false = false
  /-- All `m + 1` accepting-weight bits of a leaf gate are `false`. -/
  acc_zero : ∀ a < m + 1,
    w.getD (acceptOffset d s m n out + g * (m + 1) + a) false = false

/-- Child-table and accepting-weight-table validity for a positive-depth (internal) gate `g`. -/
structure ValidInternalCA (w : List Bool) (d s m n out g : ℕ) : Prop where
  /-- Each child slot `p < m` sets at most one target gate bit. -/
  child_unique : ∀ p < m,
    ((List.range s).filter fun h =>
      w.getD (childOffset d s m n out + (g * m + p) * s + h) false).length ≤ 1
  /-- Active child slots form a contiguous prefix of `0 .. m - 1`. -/
  child_prefix : ∀ p, p + 1 < m →
    (∃ h < s, w.getD (childOffset d s m n out + (g * m + (p + 1)) * s + h) false = true) →
    ∃ h < s, w.getD (childOffset d s m n out + (g * m + p) * s + h) false = true
  /-- Every referenced child gate `h` has strictly smaller thermometer depth than `g`. -/
  child_depth : ∀ p < m, ∀ h < s,
    w.getD (childOffset d s m n out + (g * m + p) * s + h) false = true →
    ∀ j < d, w.getD (depthOffset d s m n out + h * d + j) false = true →
      j + 1 < d ∧ w.getD (depthOffset d s m n out + g * d + (j + 1)) false = true
  /-- Accepting weights strictly above the gate's active fan-in are `false`. -/
  acc_le : ∀ a < m + 1, gateDegree w d s m n out g < a →
    w.getD (acceptOffset d s m n out + g * (m + 1) + a) false = false

/-- Gate-level validity predicate checked by `valCABlock` for gate `g < s`. -/
structure ValidCAAt (w : List Bool) (d s m n out g : ℕ) : Prop where
  /-- Leaf-gate child and accepting-weight zero checks. -/
  leaf_valid : isLeafBit w d s m n out g → ValidLeafCA w d s m n out g
  /-- Internal-gate child uniqueness, contiguity, DAG depth, and accepting-weight bound checks. -/
  internal_valid : isInternalBit w d s m n out g → ValidInternalCA w d s m n out g

/-- Structural bit-level validity predicate on an arbitrary binary word `w` with parsed header
`(d, s, m, n, out)`. Holds iff `w` is the exact encoding of some `SymCircuitValueInstance` with
depth at most `c * (Nat.log2 w.length + 1)`. -/
structure ValidWord (c : ℕ) (w : List Bool) (d s m n out : ℕ) : Prop where
  /-- Designated output gate index lies in `Fin s`. -/
  out_lt : out < s
  /-- Total bit length matches `encodedLength d s m n out`. -/
  len_eq : w.length = encodedLength d s m n out
  /-- Leading prefix matches the unary header `headerBits d s m n out`. -/
  hdr_eq : w.take (depthOffset d s m n out) = headerBits d s m n out
  /-- Circuit depth satisfies the logarithmic depth cap `c * (Nat.log2 w.length + 1)`. -/
  depth_cap : d ≤ c * (Nat.log2 w.length + 1)
  /-- Thermometer gate-depth rows are monotone non-increasing. -/
  depth_mono : DepthMono w d s m n out
  /-- One-hot leaf-source counts match gate leaf/internal status. -/
  leaf_count : LeafCountValid w d s m n out
  /-- Leaf gates have all-zero child tables. -/
  child_zero : ∀ g < s, isLeafBit w d s m n out g →
    ∀ p < m, ∀ h < s, w.getD (childOffset d s m n out + (g * m + p) * s + h) false = false
  /-- Internal gates have at most one target gate per child slot. -/
  child_pos_unique : ∀ g < s, isInternalBit w d s m n out g →
    ∀ p < m,
      ((List.range s).filter fun h =>
        w.getD (childOffset d s m n out + (g * m + p) * s + h) false).length ≤ 1
  /-- Internal gates occupy a contiguous prefix of child slots. -/
  child_pos_prefix : ∀ g < s, isInternalBit w d s m n out g →
    ∀ p, p + 1 < m →
      (∃ h < s, w.getD (childOffset d s m n out + (g * m + (p + 1)) * s + h) false = true) →
      ∃ h < s, w.getD (childOffset d s m n out + (g * m + p) * s + h) false = true
  /-- Internal gates strictly dominate the thermometer depths of all their children. -/
  child_pos_depth : ∀ g < s, isInternalBit w d s m n out g →
    ∀ p < m, ∀ h < s, w.getD (childOffset d s m n out + (g * m + p) * s + h) false = true →
      ∀ j < d, w.getD (depthOffset d s m n out + h * d + j) false = true →
        j + 1 < d ∧ w.getD (depthOffset d s m n out + g * d + (j + 1)) false = true
  /-- Leaf gates have all-zero accepting-weight rows. -/
  acc_zero : ∀ g < s, isLeafBit w d s m n out g →
    ∀ a < m + 1, w.getD (acceptOffset d s m n out + g * (m + 1) + a) false = false
  /-- Internal gates reject Hamming weights exceeding their active fan-in. -/
  acc_pos_le : ∀ g < s, isInternalBit w d s m n out g →
    ∀ a < m + 1, gateDegree w d s m n out g < a →
      w.getD (acceptOffset d s m n out + g * (m + 1) + a) false = false

section ValidWordHelpers

variable {c d s m n out : ℕ} {w : List Bool}

/-- Every `ValidWord` satisfies the per-gate `ValidCAAt` contract at every gate `g < s`. -/
theorem ValidWord.validCAAt (hv : ValidWord c w d s m n out) {g : ℕ} (hg : g < s) :
    ValidCAAt w d s m n out g where
  leaf_valid h0 :=
    { child_zero := hv.child_zero g hg h0
      acc_zero := hv.acc_zero g hg h0 }
  internal_valid hpos :=
    { child_unique := hv.child_pos_unique g hg hpos
      child_prefix := hv.child_pos_prefix g hg hpos
      child_depth := hv.child_pos_depth g hg hpos
      acc_le := hv.acc_pos_le g hg hpos }

/-- Any `ValidWord` on a word whose prefix equals `headerBits d s m n out` must have the exact
same five header parameters `(d, s, m, n, out)`. -/
theorem validWord_header_unique {d' s' m' n' out' : ℕ}
    (hhdr : w.take (depthOffset d s m n out) = headerBits d s m n out)
    (hv : ValidWord c w d' s' m' n' out') :
    d' = d ∧ s' = s ∧ m' = m ∧ n' = n ∧ out' = out := by
  have h1 : w = headerBits d s m n out ++ w.drop (depthOffset d s m n out) := by
    rw [← hhdr, List.take_append_drop]
  have h2 : w = headerBits d' s' m' n' out' ++ w.drop (depthOffset d' s' m' n' out') := by
    rw [← hv.hdr_eq, List.take_append_drop]
  obtain ⟨hd, hs, hm, hn, ho, _⟩ := headerBits_prefix_inj (h2.symm.trans h1)
  exact ⟨hd, hs, hm, hn, ho⟩

end ValidWordHelpers

/-! ### Thermometer decoding and instance reconstruction -/

private theorem monotone_thermometer_eq {d : ℕ} (f : ℕ → Bool)
    (hmono : ∀ j, j + 1 < d → f (j + 1) = true → f j = true) :
    ((List.range d).filter f).length ≤ d ∧
      ∀ j < d, f j = decide (j < ((List.range d).filter f).length) := by
  have hpref : ∀ a b, a ≤ b → b < d → f b = true → f a = true := by
    intro a b hab hb hfb
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction k with
    | zero => simpa using hfb
    | succ k ih => exact ih (by omega) (by omega) (hmono (a + k) (by omega) hfb)
  by_cases hall : ∀ j < d, f j = true
  · have hv : ((List.range d).filter f).length = d := by
      rw [filter_range_of_lt le_rfl hall fun _ h1 h2 => absurd h1 (not_le_of_gt h2),
        List.length_range]
    refine ⟨by omega, fun j hj => by simp [hv, hj, hall j hj]⟩
  · push Not at hall
    let k := Nat.find hall
    have hk_spec : k < d ∧ f k ≠ true := Nat.find_spec hall
    have hkt : ∀ j < k, f j = true := fun j hj => by
      by_contra hne
      exact Nat.find_min hall hj ⟨by omega, hne⟩
    have hkf : ∀ j, k ≤ j → j < d → f j = false := fun j hkj hjd => by
      cases hfj : f j with
      | false => rfl
      | true => exact absurd (hpref k j hkj hjd hfj) hk_spec.2
    have hv : ((List.range d).filter f).length = k := by
      rw [filter_range_of_lt hk_spec.1.le hkt hkf, List.length_range]
    refine ⟨by omega, fun j hj => ?_⟩
    by_cases hjk : j < k
    · simp [hv, hjk, hkt j hjk]
    · simp [hv, hjk, hkf j (by omega) hj]

private theorem encode_eq_of_section_getElem? {d s m n out : ℕ} {enc w : List Bool}
    (hspos : 0 < s) (hlen : enc.length = w.length)
    (hlenW : w.length = encodedLength d s m n out)
    (hHdr : ∀ idx < depthOffset d s m n out, enc[idx]? = w[idx]?)
    (hD : ∀ g < s, ∀ j < d,
      enc[depthOffset d s m n out + g * d + j]? = w[depthOffset d s m n out + g * d + j]?)
    (hL : ∀ g < s, ∀ t < n + 2,
      enc[leafOffset d s m n out + g * (n + 2) + t]? =
        w[leafOffset d s m n out + g * (n + 2) + t]?)
    (hC : ∀ g < s, ∀ p < m, ∀ h < s,
      enc[childOffset d s m n out + (g * m + p) * s + h]? =
        w[childOffset d s m n out + (g * m + p) * s + h]?)
    (hA : ∀ g < s, ∀ a < m + 1,
      enc[acceptOffset d s m n out + g * (m + 1) + a]? =
        w[acceptOffset d s m n out + g * (m + 1) + a]?)
    (hI : ∀ i < n,
      enc[inputOffset d s m n out + i]? = w[inputOffset d s m n out + i]?) :
    enc = w := by
  let offD := depthOffset d s m n out
  let offL := leafOffset d s m n out
  let offC := childOffset d s m n out
  let offA := acceptOffset d s m n out
  let offI := inputOffset d s m n out
  refine List.ext_getElem hlen fun idx h1 h2 => ?_
  have hget : enc[idx]? = w[idx]? := by
    by_cases hcA : idx < offD
    · exact hHdr idx hcA
    · by_cases hcB : idx < offL
      · have hdpos : 0 < d := by
          rcases eq_or_ne d 0 with rfl | hd
          · simp only [offL, leafOffset, Nat.mul_zero, Nat.add_zero] at hcB
            exact absurd hcB hcA
          · exact Nat.pos_of_ne_zero hd
        obtain ⟨g, j, hg, hj, hidx⟩ := section_decomp hdpos (by omega) hcB
        rw [← hidx]
        exact hD g hg j hj
      · by_cases hcC : idx < offC
        · obtain ⟨g, t, hg, ht, hidx⟩ := section_decomp (by omega) (by omega) hcC
          rw [← hidx]
          exact hL g hg t ht
        · by_cases hcD : idx < offA
          · have hmpos : 0 < m := by
              rcases eq_or_ne m 0 with rfl | hm
              · simp only [offA, acceptOffset, Nat.mul_zero, Nat.zero_mul, Nat.add_zero] at hcD
                exact absurd hcD hcC
              · exact Nat.pos_of_ne_zero hm
            let rel := idx - offC
            let h := rel % s
            let q := rel / s
            let p := q % m
            let g := q / m
            have hh : h < s := Nat.mod_lt _ hspos
            have hrel_lt : rel < s * m * s := by
              simp only [offA, acceptOffset] at hcD
              omega
            have hq : q < s * m := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hrel_lt)
            have hp : p < m := Nat.mod_lt _ hmpos
            have hg : g < s := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
            have hidx : offC + (g * m + p) * s + h = idx := by
              have h1' : q * s + h = rel := by
                rw [Nat.mul_comm]
                exact Nat.div_add_mod rel s
              have h2' : g * m + p = q := by
                rw [Nat.mul_comm]
                exact Nat.div_add_mod q m
              rw [h2', Nat.add_assoc, h1']
              omega
            rw [← hidx]
            exact hC g hg p hp h hh
          · by_cases hcE : idx < offI
            · obtain ⟨g, a, hg, ha, hidx⟩ := section_decomp (by omega) (by omega) hcE
              rw [← hidx]
              exact hA g hg a ha
            · let i := idx - offI
              have hi : i < n := by
                simp only [encodedLength] at hlenW
                omega
              have hidx : offI + i = idx := by omega
              rw [← hidx]
              exact hI i hi
  simpa only [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
    Option.some.injEq] using hget

private theorem validWord_reconstruct_encode_eq {c d s m n out : ℕ} {w : List Bool}
    (hv : ValidWord c w d s m n out) (I : SymCircuitValueInstance)
    (hd_eq : I.circuit.maxDepth = d) (hs_eq : I.circuit.numGates = s)
    (hm_eq : I.circuit.maxFanIn = m) (hn_eq : I.circuit.numInputs = n)
    (ho_eq : I.outGate.val = out)
    (hgd_bit : ∀ (g : ℕ) (hg : g < s) (j : ℕ), j < d →
      w.getD (depthOffset d s m n out + g * d + j) false =
        decide (j < I.circuit.gateDepth ⟨g, hs_eq.symm ▸ hg⟩))
    (hls_bit : ∀ (g : ℕ) (hg : g < s) (t : ℕ), t < n + 2 →
      w.getD (leafOffset d s m n out + g * (n + 2) + t) false =
        if I.circuit.gateDepth ⟨g, hs_eq.symm ▸ hg⟩ = 0 then
          decide (leafCode (I.circuit.leafSpec ⟨g, hs_eq.symm ▸ hg⟩) = t)
        else false)
    (hch_bit : ∀ (g : ℕ) (hg : g < s) (p : ℕ) (h : ℕ) (hh : h < s), p < m →
      w.getD (childOffset d s m n out + (g * m + p) * s + h) false =
        decide ((I.circuit.children ⟨g, hs_eq.symm ▸ hg⟩)[p]? = some ⟨h, hs_eq.symm ▸ hh⟩))
    (hacc_bit : ∀ (g : ℕ) (hg : g < s) (a : ℕ), a < m + 1 →
      ((a ∈ I.circuit.acceptSet ⟨g, hs_eq.symm ▸ hg⟩) ↔
        w.getD (acceptOffset d s m n out + g * (m + 1) + a) false = true))
    (hin_eq : ∀ (i : ℕ) (hi : i < n),
      I.input ⟨i, hn_eq.symm ▸ hi⟩ = w.getD (inputOffset d s m n out + i) false) :
    I.encode = w := by
  have hlen : I.encode.length = w.length := by
    rw [I.length_encode, ho_eq, hd_eq, hs_eq, hm_eq, hn_eq, hv.len_eq]
  -- Header bits agree.
  have hI_hdr : ∀ idx < depthOffset d s m n out, I.encode[idx]? = w[idx]? := by
    intro idx hA
    have h1' : idx < (headerBits d s m n out).length := by
      rw [length_headerBits]
      exact hA
    have h1_eq : I.encode = headerBits d s m n out ++
        (I.depthBits ++ I.leafBits ++ I.childBits ++ I.acceptBits ++ I.inputBits) := by
      simp only [encode, hd_eq, hs_eq, hm_eq, hn_eq, ho_eq, List.append_assoc]
    rw [h1_eq, List.getElem?_append_left h1', ← hv.hdr_eq, List.getElem?_take_of_lt hA]
  -- Depth bits agree.
  have hI_d : ∀ g < s, ∀ j < d,
      I.encode[depthOffset d s m n out + g * d + j]? = w[depthOffset d s m n out + g * d + j]? := by
    intro g hg j hj
    have he := I.getElem?_encode_depth (hs_eq.symm ▸ hg) (hd_eq.symm ▸ hj)
    simp only [hd_eq, hs_eq, hm_eq, hn_eq, ho_eq] at he
    have hlt : depthOffset d s m n out + g * d + j < w.length := by
      rw [hv.len_eq]
      simp only [encodedLength, inputOffset, acceptOffset, childOffset, leafOffset]
      have := mul_add_lt hg hj
      omega
    have hspec := hgd_bit g hg j hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at hspec
    rw [he, ← hspec, List.getElem?_eq_getElem hlt]
  -- Leaf bits agree.
  have hI_l : ∀ g < s, ∀ t < n + 2,
      I.encode[leafOffset d s m n out + g * (n + 2) + t]? =
        w[leafOffset d s m n out + g * (n + 2) + t]? := by
    intro g hg t ht
    have he := I.getElem?_encode_leaf (hs_eq.symm ▸ hg) (hn_eq.symm ▸ ht)
    simp only [hd_eq, hs_eq, hm_eq, hn_eq, ho_eq] at he
    have hlt : leafOffset d s m n out + g * (n + 2) + t < w.length := by
      rw [hv.len_eq]
      simp only [encodedLength, inputOffset, acceptOffset, childOffset]
      have := mul_add_lt hg ht
      omega
    have hspec := hls_bit g hg t ht
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at hspec
    rw [he, ← hspec, List.getElem?_eq_getElem hlt]
  -- Child bits agree.
  have hI_c : ∀ g < s, ∀ p < m, ∀ h < s,
      I.encode[childOffset d s m n out + (g * m + p) * s + h]? =
        w[childOffset d s m n out + (g * m + p) * s + h]? := by
    intro g hg p hp h hh
    have he := I.getElem?_encode_child (hs_eq.symm ▸ hg) (hm_eq.symm ▸ hp) (hs_eq.symm ▸ hh)
    simp only [hd_eq, hs_eq, hm_eq, hn_eq, ho_eq] at he
    have hlt : childOffset d s m n out + (g * m + p) * s + h < w.length := by
      rw [hv.len_eq]
      simp only [encodedLength, inputOffset, acceptOffset]
      have := mul_add_lt (mul_add_lt hg hp) hh
      omega
    have hspec := hch_bit g hg p h hh hp
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at hspec
    rw [he, List.getElem?_eq_getElem hlt, hspec]
  -- Accepting-weight bits agree.
  have hI_a : ∀ g < s, ∀ a < m + 1,
      I.encode[acceptOffset d s m n out + g * (m + 1) + a]? =
        w[acceptOffset d s m n out + g * (m + 1) + a]? := by
    intro g hg a ha
    have he := I.getElem?_encode_accept (hs_eq.symm ▸ hg) (hm_eq.symm ▸ ha)
    simp only [hd_eq, hs_eq, hm_eq, hn_eq, ho_eq] at he
    have hlt : acceptOffset d s m n out + g * (m + 1) + a < w.length := by
      rw [hv.len_eq]
      simp only [encodedLength, inputOffset]
      have := mul_add_lt hg ha
      omega
    rw [he, List.getElem?_eq_getElem hlt]
    congr 1
    have hbit : w.getD (acceptOffset d s m n out + g * (m + 1) + a) false =
        w[acceptOffset d s m n out + g * (m + 1) + a]'hlt := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    by_cases hmem : a ∈ I.circuit.acceptSet ⟨g, hs_eq.symm ▸ hg⟩
    · have ht := (hacc_bit g hg a ha).mp hmem
      rw [hbit] at ht
      simp only [hmem, decide_true, ht]
    · have hf : w[acceptOffset d s m n out + g * (m + 1) + a]'hlt = false := by
        cases hb : w[acceptOffset d s m n out + g * (m + 1) + a]'hlt with
        | false => rfl
        | true => exact absurd ((hacc_bit g hg a ha).mpr (hbit.trans hb)) hmem
      simp only [hmem, decide_false, hf]
  -- Input bits agree.
  have hI_i : ∀ i < n,
      I.encode[inputOffset d s m n out + i]? = w[inputOffset d s m n out + i]? := by
    intro i hi
    have he := I.getElem?_encode_input (hn_eq.symm ▸ hi)
    simp only [hd_eq, hs_eq, hm_eq, hn_eq, ho_eq] at he
    have hlt : inputOffset d s m n out + i < w.length := by
      rw [hv.len_eq]
      simp only [encodedLength]
      omega
    rw [he, hin_eq i hi, List.getElem?_eq_getElem hlt]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  exact encode_eq_of_section_getElem? (by have := hv.out_lt; omega) hlen hv.len_eq
    hI_hdr hI_d hI_l hI_c hI_a hI_i

/-- Reconstruct a normalized `SymCircuitValueInstance` from any bitstring satisfying
`ValidWord c w d s m n out`. -/
theorem exists_instance_of_validWord {c d s m n out : ℕ} {w : List Bool}
    (hv : ValidWord c w d s m n out) :
    ∃ I : SymCircuitValueInstance,
      encSymCircuitValue I = w ∧
      I.circuit.maxDepth ≤ c * (Nat.log2 w.length + 1) := by
  let offD := depthOffset d s m n out
  let offL := leafOffset d s m n out
  let offC := childOffset d s m n out
  let offA := acceptOffset d s m n out
  let offI := inputOffset d s m n out
  -- Phase 1: decode thermometer gate depths and characterize leaf vs. internal gates.
  let gd : Fin s → ℕ := fun g =>
    ((List.range d).filter fun j => w.getD (offD + g.val * d + j) false).length
  have hgd_spec : ∀ g : Fin s, gd g ≤ d ∧
      ∀ j < d, w.getD (offD + g.val * d + j) false = decide (j < gd g) := fun g =>
    monotone_thermometer_eq (fun j => w.getD (offD + g.val * d + j) false)
      (hv.depth_mono g.val g.isLt)
  have hgd_zero_iff : ∀ g : Fin s, gd g = 0 ↔ isLeafBit w d s m n out g.val := fun g => by
    rcases eq_or_ne d 0 with rfl | hdpos
    · have := (hgd_spec g).1
      simp [isLeafBit, show gd g = 0 by omega]
    · have h0 := (hgd_spec g).2 0 (Nat.pos_of_ne_zero hdpos)
      simp only [Nat.add_zero] at h0
      simp only [isLeafBit, hdpos, false_or]
      change gd g = 0 ↔ w.getD (offD + g.val * d) false = false
      rw [h0]
      simp
  have hgd_pos_iff : ∀ g : Fin s, 1 ≤ gd g ↔ isInternalBit w d s m n out g.val := fun g => by
    rw [isInternalBit_iff_not_isLeafBit, ← hgd_zero_iff g]
    omega
  -- Phase 2: decode one-hot leaf specifications on leaf gates.
  let decodeLeaf : ℕ → LeafSource n := fun t =>
    if t = 0 then .const false
    else if t = 1 then .const true
    else if h : t - 2 < n then .input ⟨t - 2, h⟩ else .const false
  have hdecodeLeaf_code : ∀ t < n + 2, leafCode (decodeLeaf t) = t := by
    intro t ht
    rcases t with _ | _ | t'
    · rfl
    · rfl
    · dsimp only [decodeLeaf]
      simp only [show ¬ (t' + 2 = 0) by omega, show ¬ (t' + 2 = 1) by omega,
        show t' + 2 - 2 < n by omega, ↓reduceIte, ↓reduceDIte, leafCode]
      omega
  let ls : Fin s → LeafSource n := fun g =>
    if gd g = 0 then
      match ((List.range (n + 2)).filter fun t => w.getD (offL + g.val * (n + 2) + t) false) with
      | t :: _ => decodeLeaf t
      | [] => .const false
    else .const false
  have hls_bit : ∀ (g : Fin s) (t : ℕ), t < n + 2 →
      w.getD (offL + g.val * (n + 2) + t) false =
        if gd g = 0 then decide (leafCode (ls g) = t) else false := by
    intro g t ht
    have hcnt := hv.leaf_count g.val g.isLt
    by_cases hg0 : gd g = 0
    · have his : isLeafBit w d s m n out g.val := (hgd_zero_iff g).mp hg0
      simp only [his, ↓reduceIte] at hcnt
      set fl := (List.range (n + 2)).filter fun t' => w.getD (offL + g.val * (n + 2) + t') false
      rcases List.length_eq_one_iff.mp hcnt with ⟨t0, hfl⟩
      have ht0_mem : t0 ∈ fl := by
        rw [hfl]
        simp
      have ht0_spec := List.mem_filter.mp ht0_mem
      have ht0_lt : t0 < n + 2 := List.mem_range.mp ht0_spec.1
      have hlsg : ls g = decodeLeaf t0 := by
        dsimp only [ls]
        simp only [hg0, ↓reduceIte]
        change (match fl with | t :: _ => decodeLeaf t | [] => .const false) = _
        rw [hfl]
      simp only [hg0, ↓reduceIte, hlsg, hdecodeLeaf_code t0 ht0_lt]
      by_cases heq : t0 = t
      · subst heq
        simp only [decide_true]
        exact ht0_spec.2
      · simp only [heq, decide_false]
        by_contra htrue
        have hmem : t ∈ fl := List.mem_filter.mpr ⟨List.mem_range.mpr ht, by
          cases h : w.getD (offL + g.val * (n + 2) + t) false <;> simp_all⟩
        rw [hfl, List.mem_singleton] at hmem
        exact heq hmem.symm
    · have his : ¬ isLeafBit w d s m n out g.val := fun h => hg0 ((hgd_zero_iff g).mpr h)
      simp only [his, ↓reduceIte, List.length_eq_zero_iff, List.filter_eq_nil_iff,
        List.mem_range] at hcnt
      simp only [hg0, ↓reduceIte]
      have hnt := hcnt t ht
      cases h : w.getD (offL + g.val * (n + 2) + t) false <;> simp_all [offL]
  -- Phase 3: decode contiguous slot-indexed child lists.
  let slotHas (g : Fin s) (p : ℕ) : Bool := childSlotActive w d s m n out g.val p
  let deg (g : Fin s) : ℕ := gateDegree w d s m n out g.val
  have hslot_spec : ∀ (g : Fin s), 1 ≤ gd g →
      deg g ≤ m ∧ ∀ p < m, slotHas g p = decide (p < deg g) := fun g hg =>
    monotone_thermometer_eq (slotHas g) fun p hp hnext => by
      simp only [slotHas, childSlotActive, List.any_eq_true, List.mem_range] at hnext ⊢
      exact hv.child_pos_prefix g.val g.isLt ((hgd_pos_iff g).mp hg) p hp hnext
  let slotChild (g : Fin s) (p : ℕ) : Fin s :=
    match (List.range s).filter fun h => w.getD (offC + (g.val * m + p) * s + h) false with
    | h :: _ => if hh : h < s then ⟨h, hh⟩ else ⟨out, hv.out_lt⟩
    | [] => ⟨out, hv.out_lt⟩
  let ch : Fin s → List (Fin s) := fun g =>
    if gd g = 0 then [] else (List.range (deg g)).map (slotChild g)
  have hch_len : ∀ g, 1 ≤ gd g → (ch g).length = deg g := fun g hg => by
    simp [ch, show ¬ gd g = 0 by omega]
  have hch_bit : ∀ (g : Fin s) (p : ℕ) (h : Fin s), p < m →
      w.getD (offC + (g.val * m + p) * s + h.val) false = decide ((ch g)[p]? = some h) := by
    intro g p h hp
    by_cases hg0 : gd g = 0
    · have h0 : w.getD (offC + (g.val * m + p) * s + h.val) false = false :=
        hv.child_zero g.val g.isLt ((hgd_zero_iff g).mp hg0) p hp h.val h.isLt
      simp only [ch, hg0, ↓reduceIte, List.getElem?_nil, reduceCtorEq, decide_false]
      exact h0
    · have hgpos : 1 ≤ gd g := by omega
      have hss := (hslot_spec g hgpos).2 p hp
      have huniq : ((List.range s).filter fun h' =>
          w.getD (offC + (g.val * m + p) * s + h') false).length ≤ 1 :=
        hv.child_pos_unique g.val g.isLt ((hgd_pos_iff g).mp hgpos) p hp
      set fl := (List.range s).filter fun h' => w.getD (offC + (g.val * m + p) * s + h') false
      by_cases hpd : p < deg g
      · have hany : slotHas g p = true := by
          rw [hss]
          simp [hpd]
        simp only [slotHas, childSlotActive, List.any_eq_true, List.mem_range] at hany
        obtain ⟨h0, hh0s, hh0t⟩ := hany
        have hfl_ne : fl ≠ [] := fun he => by
          have : h0 ∈ fl := List.mem_filter.mpr ⟨List.mem_range.mpr hh0s, hh0t⟩
          rw [he] at this
          cases this
        have hfl_len : fl.length = 1 := by
          have hpos : 0 < fl.length := List.length_pos_iff.mpr hfl_ne
          omega
        rcases List.length_eq_one_iff.mp hfl_len with ⟨h1, hfl1⟩
        have hh1_spec := List.mem_filter.mp (show h1 ∈ fl by rw [hfl1]; simp)
        have hh1_lt : h1 < s := List.mem_range.mp hh1_spec.1
        have hsc : slotChild g p = ⟨h1, hh1_lt⟩ := by
          simp only [slotChild]
          change (match fl with | h :: _ => _ | [] => _) = _
          rw [hfl1]
          simp [hh1_lt]
        have hget : (ch g)[p]? = some ⟨h1, hh1_lt⟩ := by
          simp only [ch, hg0, ↓reduceIte, List.getElem?_map, List.getElem?_range hpd,
            Option.map_some, hsc]
        rw [hget]
        by_cases heq : (⟨h1, hh1_lt⟩ : Fin s) = h
        · subst heq
          simp only [decide_true]
          exact hh1_spec.2
        · simp only [Option.some.injEq, heq, decide_false]
          by_contra htr
          have hmem : h.val ∈ fl := List.mem_filter.mpr ⟨List.mem_range.mpr h.isLt, by
            cases hb : w.getD (offC + (g.val * m + p) * s + h.val) false <;> simp_all⟩
          rw [hfl1, List.mem_singleton] at hmem
          exact heq (Fin.ext hmem.symm)
      · have hany : slotHas g p = false := by
          rw [hss]
          simp [hpd]
        have hget : (ch g)[p]? = none := by
          rw [List.getElem?_eq_none (by rw [hch_len g hgpos]; omega)]
        rw [hget]
        simp only [reduceCtorEq, decide_false]
        cases hb : w.getD (offC + (g.val * m + p) * s + h.val) false with
        | false => rfl
        | true =>
          have : slotHas g p = true := List.any_eq_true.mpr ⟨h.val, List.mem_range.mpr h.isLt, hb⟩
          rw [hany] at this
          cases this
  -- Phase 4: assemble the `SymLayerCircuit` and `SymCircuitValueInstance`, then verify encoding.
  let acc : Fin s → Finset ℕ := fun g =>
    (Finset.range (m + 1)).filter fun a => w.getD (offA + g.val * (m + 1) + a) false = true
  let C : SymLayerCircuit :=
    { numInputs := n
      numGates := s
      maxDepth := d
      maxFanIn := m
      gateDepth := gd
      leafSpec := ls
      children := ch
      acceptSet := acc
      gateDepth_le := fun g => (hgd_spec g).1
      child_depth_lt := fun g hg h hh => by
        have hg0 : ¬ gd g = 0 := by omega
        simp only [ch, hg0, ↓reduceIte, List.mem_map, List.mem_range] at hh
        obtain ⟨p, hpd, rfl⟩ := hh
        have hpm : p < m := lt_of_lt_of_le hpd (hslot_spec g hg).1
        have hbit : w.getD (offC + (g.val * m + p) * s + (slotChild g p).val) false = true := by
          rw [hch_bit g p (slotChild g p) hpm]
          simp [ch, hg0, hpd]
        have hdep := hv.child_pos_depth g.val g.isLt ((hgd_pos_iff g).mp hg) p hpm
          (slotChild g p).val (slotChild g p).isLt hbit
        rcases eq_or_ne (gd (slotChild g p)) 0 with h0 | hpos
        · omega
        · have hjlt : gd (slotChild g p) - 1 < d := by
            have := (hgd_spec (slotChild g p)).1
            omega
          have hjb : w.getD (offD + (slotChild g p).val * d + (gd (slotChild g p) - 1)) false =
              true := by
            rw [(hgd_spec (slotChild g p)).2 _ hjlt]
            simp
            omega
          have ⟨h1, h2⟩ := hdep (gd (slotChild g p) - 1) hjlt hjb
          rw [(hgd_spec g).2 _ h1] at h2
          simp only [decide_eq_true_eq] at h2
          omega
      children_length_le := fun g hg => by
        rw [hch_len g hg]
        exact (hslot_spec g hg).1
      acceptSet_le := fun g hg a ha => by
        rw [hch_len g hg]
        simp only [acc, Finset.mem_filter, Finset.mem_range] at ha
        by_contra hgt
        have hlt_a : gateDegree w d s m n out g.val < a := by
          change deg g < a
          omega
        have h0 : w.getD (offA + g.val * (m + 1) + a) false = false :=
          hv.acc_pos_le g.val g.isLt ((hgd_pos_iff g).mp hg) a ha.1 hlt_a
        rw [ha.2] at h0
        cases h0 }
  let I : SymCircuitValueInstance :=
    { circuit := C
      input := fun i => w.getD (offI + i.val) false
      outGate := ⟨out, hv.out_lt⟩
      leafSpec_of_pos := fun g hg => by
        dsimp only [C] at hg ⊢
        simp [ls, show ¬ gd g = 0 by omega]
      children_of_zero := fun g hg => by
        dsimp only [C] at hg ⊢
        simp [ch, hg]
      acceptSet_of_zero := fun g hg => by
        dsimp only [C] at hg ⊢
        ext a
        simp only [acc, Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false,
          not_and]
        intro ha htr
        have h0 : w.getD (offA + g.val * (m + 1) + a) false = false :=
          hv.acc_zero g.val g.isLt ((hgd_zero_iff g).mp hg) a ha
        rw [htr] at h0
        cases h0 }
  refine ⟨I, ?_, hv.depth_cap⟩
  exact validWord_reconstruct_encode_eq hv I rfl rfl rfl rfl rfl
    (fun g hg j hj => (hgd_spec ⟨g, hg⟩).2 j hj)
    (fun g hg t ht => hls_bit ⟨g, hg⟩ t ht)
    (fun g hg p h hh hp => hch_bit ⟨g, hg⟩ p ⟨h, hh⟩ hp)
    (fun g hg a ha => by
      simp only [I, C, acc, Finset.mem_filter, Finset.mem_range, ha, true_and]
      exact Iff.rfl)
    (fun _ _ => rfl)

/-- Every depth-bounded `SymCircuitValueInstance` encodes to a word satisfying `ValidWord`. -/
theorem validWord_of_instance {c : ℕ} (I : SymCircuitValueInstance)
    (hdepth : I.circuit.maxDepth ≤ c * (Nat.log2 I.encode.length + 1)) :
    ValidWord c I.encode I.circuit.maxDepth I.circuit.numGates I.circuit.maxFanIn
      I.circuit.numInputs I.outGate.val := by
  let d := I.circuit.maxDepth
  let s := I.circuit.numGates
  let m := I.circuit.maxFanIn
  let n := I.circuit.numInputs
  let out := I.outGate.val
  let offD := depthOffset d s m n out
  let offL := leafOffset d s m n out
  let offC := childOffset d s m n out
  let offA := acceptOffset d s m n out
  -- Phase 1: `getD` accessors for each encoded section and leaf/internal classification.
  have hgetD_depth : ∀ (g : ℕ) (hg : g < s) (j : ℕ), j < d →
      I.encode.getD (offD + g * d + j) false = decide (j < I.circuit.gateDepth ⟨g, hg⟩) := by
    intro g hg j hj
    rw [List.getD_eq_getElem?_getD, I.getElem?_encode_depth hg hj]
    rfl
  have hgetD_leaf : ∀ (g : ℕ) (hg : g < s) (t : ℕ), t < n + 2 →
      I.encode.getD (offL + g * (n + 2) + t) false =
        if I.circuit.gateDepth ⟨g, hg⟩ = 0 then
          decide (leafCode (I.circuit.leafSpec ⟨g, hg⟩) = t)
        else false := by
    intro g hg t ht
    rw [List.getD_eq_getElem?_getD, I.getElem?_encode_leaf hg ht]
    rfl
  have hgetD_child : ∀ (g : ℕ) (hg : g < s) (p : ℕ), p < m → ∀ (h : ℕ) (hh : h < s),
      I.encode.getD (offC + (g * m + p) * s + h) false =
        decide ((I.circuit.children ⟨g, hg⟩)[p]? = some ⟨h, hh⟩) := by
    intro g hg p hp h hh
    rw [List.getD_eq_getElem?_getD, I.getElem?_encode_child hg hp hh]
    rfl
  have hgetD_acc : ∀ (g : ℕ) (hg : g < s) (a : ℕ), a < m + 1 →
      I.encode.getD (offA + g * (m + 1) + a) false =
        decide (a ∈ I.circuit.acceptSet ⟨g, hg⟩) := by
    intro g hg a ha
    rw [List.getD_eq_getElem?_getD, I.getElem?_encode_accept hg ha]
    rfl
  have hisLeaf : ∀ (g : ℕ) (hg : g < s),
      isLeafBit I.encode d s m n out g ↔ I.circuit.gateDepth ⟨g, hg⟩ = 0 := fun g hg => by
    rcases eq_or_ne d 0 with hd0 | hdpos
    · have := I.circuit.gateDepth_le ⟨g, hg⟩
      simp [isLeafBit, hd0, show I.circuit.gateDepth ⟨g, hg⟩ = 0 by omega]
    · have h0 := hgetD_depth g hg 0 (Nat.pos_of_ne_zero hdpos)
      simp only [Nat.add_zero] at h0
      simp only [isLeafBit, hdpos, false_or]
      change I.encode.getD (offD + g * d) false = false ↔ _
      rw [h0]
      simp
  have hisPos : ∀ (g : ℕ) (hg : g < s),
      isInternalBit I.encode d s m n out g ↔ 1 ≤ I.circuit.gateDepth ⟨g, hg⟩ := fun g hg => by
    rw [isInternalBit_iff_not_isLeafBit, hisLeaf g hg]
    omega
  -- Phase 2: discharge all twelve `ValidWord` fields directly from the encoded tables.
  refine
    { out_lt := I.outGate.isLt
      len_eq := I.length_encode
      hdr_eq := by
        simp only [encode, List.append_assoc]
        rw [List.take_left' (length_headerBits d s m n out)]
      depth_cap := hdepth
      depth_mono := fun g hg j hj h1 => by
        rw [hgetD_depth g hg (j + 1) hj, decide_eq_true_eq] at h1
        rw [hgetD_depth g hg j (by omega), decide_eq_true_eq]
        omega
      leaf_count := fun g hg => by
        rw [if_congr (hisLeaf g hg) rfl rfl]
        by_cases hg0 : I.circuit.gateDepth ⟨g, hg⟩ = 0
        · simp only [hg0, ↓reduceIte]
          let t0 := leafCode (I.circuit.leafSpec ⟨g, hg⟩)
          have h1 : ((List.range (n + 2)).filter fun t =>
              I.encode.getD (offL + g * (n + 2) + t) false) =
              (List.range (n + 2)).filter (fun t => decide (t0 = t)) := by
            refine List.filter_congr fun t ht => ?_
            rw [hgetD_leaf g hg t (List.mem_range.mp ht)]
            simp only [hg0, ↓reduceIte]
            rfl
          change ((List.range (n + 2)).filter fun t =>
            I.encode.getD (offL + g * (n + 2) + t) false).length = 1
          rw [h1, filter_range_eq_singleton (leafCode_lt _)]
          rfl
        · simp only [hg0, ↓reduceIte, List.length_eq_zero_iff, List.filter_eq_nil_iff,
            List.mem_range]
          intro t ht
          rw [hgetD_leaf g hg t ht, ite_eq_right_iff.mpr fun h => absurd h hg0]
          decide
      child_zero := fun g hg h0 p hp h hh => by
        rw [hgetD_child g hg p hp h hh, I.children_of_zero ⟨g, hg⟩ ((hisLeaf g hg).mp h0)]
        rfl
      child_pos_unique := fun g hg _ p hp => by
        rw [length_filter_range_le_one_iff]
        intro a ha b hb hta htb
        rw [hgetD_child g hg p hp a ha, decide_eq_true_eq] at hta
        rw [hgetD_child g hg p hp b hb, decide_eq_true_eq] at htb
        exact congrArg Fin.val (Option.some.inj (hta.symm.trans htb))
      child_pos_prefix := fun g hg _ p hp ⟨h, hh, htr⟩ => by
        rw [hgetD_child g hg (p + 1) hp h hh, decide_eq_true_eq] at htr
        have hlen : p + 1 < (I.circuit.children ⟨g, hg⟩).length := by
          by_contra hge
          rw [List.getElem?_eq_none (by omega)] at htr
          cases htr
        let v := (I.circuit.children ⟨g, hg⟩)[p]'(by omega)
        refine ⟨v.val, v.isLt, ?_⟩
        rw [hgetD_child g hg p (by omega) v.val v.isLt, List.getElem?_eq_getElem (by omega)]
        simp [v]
      child_pos_depth := fun g hg hpos p hp h hh htr j hj hjb => by
        rw [hgetD_child g hg p hp h hh, decide_eq_true_eq] at htr
        have hmem : (⟨h, hh⟩ : Fin s) ∈ I.circuit.children ⟨g, hg⟩ := List.mem_of_getElem? htr
        have hlt := I.circuit.child_depth_lt ⟨g, hg⟩ ((hisPos g hg).mp hpos) ⟨h, hh⟩ hmem
        rw [hgetD_depth h hh j hj, decide_eq_true_eq] at hjb
        have hle := I.circuit.gateDepth_le ⟨g, hg⟩
        refine ⟨by omega, ?_⟩
        rw [hgetD_depth g hg (j + 1) (by omega), decide_eq_true_eq]
        omega
      acc_zero := fun g hg h0 a ha => by
        rw [hgetD_acc g hg a ha, I.acceptSet_of_zero ⟨g, hg⟩ ((hisLeaf g hg).mp h0)]
        rfl
      acc_pos_le := fun g hg hpos a ha hgt => by
        have hdeg : gateDegree I.encode d s m n out g = (I.circuit.children ⟨g, hg⟩).length := by
          have hcl := I.circuit.children_length_le ⟨g, hg⟩ ((hisPos g hg).mp hpos)
          have hany : ∀ p < m,
              childSlotActive I.encode d s m n out g p =
                decide (p < (I.circuit.children ⟨g, hg⟩).length) := fun p hp => by
            by_cases hpl : p < (I.circuit.children ⟨g, hg⟩).length
            · simp only [childSlotActive, hpl, decide_true, List.any_eq_true, List.mem_range]
              let v := (I.circuit.children ⟨g, hg⟩)[p]'hpl
              refine ⟨v.val, v.isLt, ?_⟩
              rw [hgetD_child g hg p hp v.val v.isLt, List.getElem?_eq_getElem hpl]
              simp [v]
            · simp only [childSlotActive, hpl, decide_false]
              cases hres : (List.range s).any fun h =>
                  I.encode.getD (offC + (g * m + p) * s + h) false with
              | false => rfl
              | true =>
                obtain ⟨h, hh, htr⟩ := List.any_eq_true.mp hres
                rw [hgetD_child g hg p hp h (List.mem_range.mp hh),
                  List.getElem?_eq_none (by omega)] at htr
                simp at htr
          rw [gateDegree, filter_range_of_lt hcl
            (fun p hp => by
              rw [hany p (lt_of_lt_of_le hp hcl)]
              simp [hp])
            (fun p hge hp => by
              rw [hany p hp]
              simp [show ¬ p < (I.circuit.children ⟨g, hg⟩).length by omega]),
            List.length_range]
        rw [hdeg] at hgt
        rw [hgetD_acc g hg a ha, decide_eq_false_iff_not]
        intro hmem
        exact absurd (I.circuit.acceptSet_le ⟨g, hg⟩ ((hisPos g hg).mp hpos) a hmem) (by omega) }

end Cslib.Complexity.SymCircuitValue
