/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.ModGates
public import CslibFrontier.Foundations.Data.BitString.Weight
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Foundations.Data.BitString.Binary
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Davenport Constant `D(ℤ / m ℤ) = m` and `AND_6` Modular-Gate Sharpness

Formalizes the exact Davenport-constant boundary `D(ℤ / m ℤ) = m` for computing `AND_m` with a
single weighted modular gate, contrasted with `k < m` and paired with a period-`m` obstruction for
symmetric `MOD_2 ∘ MOD_m` circuits and an explicit `29`-gate `{0, 1}`-weight subset `MOD_2 ∘ MOD_6`
circuit for `AND_6`, bridged directly to canonical `Cslib.Circuits.Boolean.modGate`
[ChattopadhyayGoyalPudlakTherien2006]:

1. **Davenport constant `D(ℤ / m ℤ) = m` (proved universally for all `m ≥ 1`):**
   * Pigeonhole on prefix sums `0, s₁, …, s_m ∈ ZMod m` yields a non-empty zero-sum subset
     `S ⊆ Fin m` for every `w : Fin m → ZMod m` (`davenport_exists_zero_sum_subseq`).
   * The all-ones sequence `1 ^ (m - 1)` has no non-empty zero-sum subset mod `m`
     (`davenport_ones_no_zero_sum`).
   * **Impossibility for `AND_m`:** no single `WeightedModGate m m` (arbitrary weights in `ZMod m`
     and arbitrary accepting set `accept : Finset (ZMod m)`) computes `AND_m`
     (`no_single_weightedModGate_computes_and`).
   * **Contrast (`k < m`):** a single shifted `modGate m` gate computes `AND_k` identically
     (`single_shifted_modGate_computes_and`).
   * **Symmetric `MOD_2 ∘ MOD_m` period-`m` barrier:** every unit-weight symmetric `MOD_2 ∘ MOD_m`
     circuit on `m ≥ 1` bits satisfies `f 0ᵐ = f 1ᵐ`, so cannot compute `AND_m` at any size
     (`symmetric_mod2_mod_period`).
2. **Explicit `29`-gate `{0, 1}`-weight subset `MOD_2 ∘ MOD_6` circuit for `AND_6`:** built directly
   from canonical `modGate 2` and `modGate 6` and verified exact on all `64` inputs `BitString 6`
   (`eval_and6SubsetMod2Mod6_eq_and`).

## Main definitions

* `Cslib.Circuits.Boolean.Mod6.WeightedModGate`: weighted modular gate over `ZMod m` with arbitrary
  accepting set `accept : Finset (ZMod m)`.
* `Cslib.Circuits.Boolean.Mod6.WeightedModGate.eval`: evaluation of a `WeightedModGate` on
  `BitString n`.
* `Cslib.Circuits.Boolean.Mod6.shiftedSubsetMod6`: `{0, 1}`-weight subset gate expressed directly
  via canonical `Cslib.Circuits.Boolean.modGate`.
* `Cslib.Circuits.Boolean.Mod6.and6SubsetGates`: explicit `29`-gate `{0, 1}`-weight
  `MOD_2 ∘ MOD_6` circuit for `AND_6`.
* `Cslib.Circuits.Boolean.Mod6.evalAnd6SubsetMod2Mod6`: evaluator using canonical `modGate 2` over
  `shiftedSubsetMod6`.

## Main results

* `Cslib.Circuits.Boolean.Mod6.weightedModGate_unit_eq_modGate`: unit-weight nonzero-residue
  `WeightedModGate` agrees with canonical `modGate`.
* `Cslib.Circuits.Boolean.Mod6.davenport_exists_zero_sum_subseq`,
  `Cslib.Circuits.Boolean.Mod6.davenport_ones_no_zero_sum`: exact Davenport constant
  `D(ℤ / m ℤ) = m`.
* `Cslib.Circuits.Boolean.Mod6.no_single_weightedModGate_computes_and`: single weighted `MOD_m` gate
  impossibility for `AND_m`.
* `Cslib.Circuits.Boolean.Mod6.single_shifted_modGate_computes_and`: positive contrast for `k < m`.
* `Cslib.Circuits.Boolean.Mod6.symmetric_mod2_mod_period`: period-`m` obstruction `f 0ᵐ = f 1ᵐ`.
* `Cslib.Circuits.Boolean.Mod6.shiftedSubsetMod6_eq`: arithmetic characterization of
  `shiftedSubsetMod6`.
* `Cslib.Circuits.Boolean.Mod6.length_and6SubsetGates`,
  `Cslib.Circuits.Boolean.Mod6.eval_and6SubsetMod2Mod6_eq_and`: exact `64 / 64` verification of the
  `29`-gate `{0, 1}`-weight `MOD_2 ∘ MOD_6` circuit for `AND_6`.

## References

* [A. Chattopadhyay, N. Goyal, P. Pudlák, D. Thérien, *Lower Bounds for Circuits with `MOD_m`
  Gates*][ChattopadhyayGoyalPudlakTherien2006]
-/

public section

namespace Cslib.Circuits.Boolean.Mod6

open Finset Cslib.Circuits.Boolean

/-! ### Part 1: Davenport constant `D(ℤ / m ℤ) = m` and `AND_m` impossibility -/

/-- Weighted modular gate over `ZMod m` with arbitrary weight vector `weight : Fin n → ZMod m` and
arbitrary accepting set `accept : Finset (ZMod m)`. -/
structure WeightedModGate (m n : ℕ) where
  /-- Weight assigned to each input coordinate in `ZMod m`. -/
  weight : Fin n → ZMod m
  /-- Accepting residues in `ZMod m`. -/
  accept : Finset (ZMod m)

/-- Evaluate a `WeightedModGate m n` on `x : BitString n`. -/
@[expose] def WeightedModGate.eval {m n : ℕ} (g : WeightedModGate m n)
    (x : BitString n) : Bool :=
  decide ((∑ i : Fin n, if x i then g.weight i else 0) ∈ g.accept)

/-- Bridge to canonical `Cslib.Circuits.Boolean.modGate`: a unit-weight gate accepting all nonzero
residues modulo `m` equals `modGate m n` identically. -/
theorem weightedModGate_unit_eq_modGate {m n : ℕ} [NeZero m] (x : BitString n) :
    (WeightedModGate.mk (fun _ : Fin n => (1 : ZMod m))
      (Finset.univ.filter fun r : ZMod m => r ≠ 0)).eval x = modGate m n x := by
  unfold WeightedModGate.eval modGate
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  have hsum : (∑ i : Fin n, if x i = true then (1 : ZMod m) else 0) =
      (((Finset.univ.filter fun i : Fin n => x i = true).card : ℕ) : ZMod m) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsum, ZMod.natCast_eq_zero_iff]
  exact Nat.dvd_iff_mod_eq_zero.not

/-- **Davenport upper bound `D(ℤ / m ℤ) ≤ m`** (pigeonhole on prefix sums `0, s₁, …, s_m`):
for every `m ≥ 1` and every sequence `w : Fin m → ZMod m`, there exists a **non-empty** subset
`S : Finset (Fin m)` whose weights sum to `0 : ZMod m`. -/
theorem davenport_exists_zero_sum_subseq {m : ℕ} [NeZero m] (w : Fin m → ZMod m) :
    ∃ S : Finset (Fin m), S.Nonempty ∧ ∑ i ∈ S, w i = 0 := by
  let pref : Fin (m + 1) → ZMod m := fun k =>
    ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < k.val), w i
  have hcard : Fintype.card (ZMod m) < Fintype.card (Fin (m + 1)) := by
    rw [ZMod.card, Fintype.card_fin]
    omega
  obtain ⟨a, b, hab, hpref⟩ := Fintype.exists_ne_map_eq_of_card_lt pref hcard
  wlog hlt : a.val < b.val generalizing a b
  · exact this b a hab.symm hpref.symm (by
      have : a.val ≠ b.val := fun h => hab (Fin.ext h)
      omega)
  let S : Finset (Fin m) := Finset.univ.filter fun i : Fin m => a.val ≤ i.val ∧ i.val < b.val
  have hne : S.Nonempty := ⟨⟨a.val, by omega⟩, by simp [S, hlt]⟩
  have hdisj : Disjoint
      (Finset.univ.filter fun i : Fin m => i.val < a.val) S := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2
    omega
  have hunion : (Finset.univ.filter fun i : Fin m => i.val < a.val) ∪ S =
      Finset.univ.filter fun i : Fin m => i.val < b.val := by
    ext i
    simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hsum : pref b = pref a + ∑ i ∈ S, w i := by
    dsimp only [pref]
    rw [← hunion, Finset.sum_union hdisj]
  refine ⟨S, hne, ?_⟩
  rw [hpref] at hsum
  exact add_left_cancel (hsum.symm.trans (add_zero (pref b)).symm)

/-- **Davenport lower bound `D(ℤ / m ℤ) ≥ m`**: the sequence of `m - 1` ones in `ZMod m` has no
non-empty zero-sum subsequence. -/
theorem davenport_ones_no_zero_sum {m : ℕ} [NeZero m] (S : Finset (Fin (m - 1)))
    (hS : S.Nonempty) : ∑ _i ∈ S, (1 : ZMod m) ≠ 0 := by
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, ne_eq, ZMod.natCast_eq_zero_iff]
  have hpos : 0 < S.card := hS.card_pos
  have hle : S.card ≤ m - 1 := by
    simpa [Fintype.card_fin] using Finset.card_le_univ S
  have hm_pos : 0 < m := NeZero.pos m
  intro hdvd
  have := Nat.le_of_dvd hpos hdvd
  omega

/-- **Universal impossibility of `AND_m` by a single weighted `MOD_m` gate**:
for every `m ≥ 1`, no `WeightedModGate m m` (arbitrary weights in `ZMod m`, arbitrary accepting set
`accept ⊆ ZMod m`) computes `AND_m(x) = decide (∀ i, x i = true)`. -/
theorem no_single_weightedModGate_computes_and {m : ℕ} [NeZero m] (g : WeightedModGate m m) :
    ∃ x : BitString m, g.eval x ≠ decide (∀ i : Fin m, x i = true) := by
  obtain ⟨S, hSne, hSsum⟩ := davenport_exists_zero_sum_subseq g.weight
  let xAll : BitString m := fun _ => true
  let xDrop : BitString m := fun i => decide (i ∉ S)
  have hx_ne_all : ¬ ∀ i : Fin m, xDrop i = true := by
    obtain ⟨i₀, hi₀⟩ := hSne
    intro hall
    have := hall i₀
    simp [xDrop, hi₀] at this
  have hsum_eq : (∑ i : Fin m, if xDrop i then g.weight i else 0) =
      ∑ i : Fin m, if xAll i then g.weight i else 0 := by
    have hsplit : (∑ i : Fin m, g.weight i) =
        (∑ i ∈ Finset.univ.filter (fun i : Fin m => i ∈ S), g.weight i) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin m => i ∉ S), g.weight i) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hfiltS : Finset.univ.filter (fun i : Fin m => i ∈ S) = S := by
      ext i
      simp
    have hdrop : (∑ i : Fin m, if xDrop i then g.weight i else 0) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin m => i ∉ S), g.weight i := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => by simp [xDrop]
    simp only [xAll, ↓reduceIte]
    rw [hdrop, hsplit, hfiltS, hSsum, zero_add]
  have heval_eq : g.eval xDrop = g.eval xAll := by
    unfold WeightedModGate.eval
    rw [hsum_eq]
  cases hall_val : g.eval xAll
  · exact ⟨xAll, by simp [xAll, hall_val]⟩
  · refine ⟨xDrop, ?_⟩
    rw [heval_eq, hall_val, decide_eq_false hx_ne_all]
    decide

private theorem weight_append {a b : ℕ} (u : BitString a) (v : BitString b) :
    BitString.weight (Fin.append u v) = BitString.weight u + BitString.weight v := by
  rw [BitString.weight_eq_sum_toNat, BitString.weight_eq_sum_toNat, BitString.weight_eq_sum_toNat,
    Fin.sum_univ_add]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by rw [Fin.append_left]
  · exact Finset.sum_congr rfl fun j _ => by rw [Fin.append_right]

/-- Positive contrast for `k < m`: a single shifted `modGate m` gate (padding `x` with `m - k`
copies of `true`, then negating) computes `AND_k` identically. -/
theorem single_shifted_modGate_computes_and {m k : ℕ} (hk : k < m) (x : BitString k) :
    (!modGate m (k + (m - k)) (Fin.append x (fun _ => true))) =
      decide (∀ i : Fin k, x i = true) := by
  unfold modGate
  change (!decide (BitString.weight (Fin.append x (fun _ : Fin (m - k) => true)) % m ≠ 0)) = _
  have hcard :
      BitString.weight (Fin.append x (fun _ : Fin (m - k) => true)) =
        BitString.weight x + (m - k) := by
    rw [weight_append]
    simp [BitString.weight]
  rw [hcard, Bool.eq_iff_iff, Bool.not_eq_true', decide_eq_false_iff_not, not_ne_iff,
    decide_eq_true_iff]
  have hw_le : BitString.weight x ≤ k := BitString.weight_le_length x
  constructor
  · intro hmod
    have hge : m ≤ BitString.weight x + (m - k) :=
      Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hmod)
    have hw1 : BitString.weight (fun _ : Fin k => true) = k := by simp [BitString.weight]
    have hweq : BitString.weight x = BitString.weight (fun _ : Fin k => true) := by omega
    have hx : x = fun _ => true := BitString.eq_of_le_of_weight_eq (fun _ => Bool.le_true _) hweq
    intro i
    exact congrFun hx i
  · intro hall
    have hweq : BitString.weight x = k := by
      unfold BitString.weight
      have hf : (Finset.univ.filter fun j : Fin k => x j = true) = Finset.univ := by
        ext j
        simp [hall j]
      rw [hf, Finset.card_univ, Fintype.card_fin]
    rw [hweq, Nat.add_sub_cancel' hk.le, Nat.mod_self]

/-- **Symmetric unit-weight `MOD_2 ∘ MOD_m` period-`m` barrier**: for every `m ≥ 1`, every shifted
unit-weight `MOD_m` gate on `m` bits takes the same value on `0ᵐ` and `1ᵐ`, so any XOR of
arbitrarily many such gates satisfies `f 0ᵐ = f 1ᵐ` and cannot compute `AND_m`. -/
theorem symmetric_mod2_mod_period {m : ℕ} [NeZero m] (shifts : List ℕ) :
    let eval (x : BitString m) : Bool :=
      shifts.foldl (fun acc c => acc ^^ decide ((BitString.weight x + c) % m ≠ 0)) false
    eval (fun _ => false) = eval (fun _ => true) ∧
    ∃ x : BitString m, eval x ≠ decide (∀ i : Fin m, x i = true) := by
  intro eval
  have hw0 : BitString.weight (fun _ : Fin m => false) = 0 := by simp [BitString.weight]
  have hw1 : BitString.weight (fun _ : Fin m => true) = m := by simp [BitString.weight]
  have hper : eval (fun _ => false) = eval (fun _ => true) := by
    dsimp only [eval]
    simp only [hw0, hw1, zero_add, Nat.add_mod_left]
  refine ⟨hper, ?_⟩
  cases h0 : eval (fun _ => false)
  · refine ⟨fun _ => true, ?_⟩
    rw [← hper, h0]
    simp
  · refine ⟨fun _ => false, ?_⟩
    rw [h0]
    simp

/-! ### Part 2: Explicit `29`-gate `{0, 1}`-weight subset `MOD_2 ∘ MOD_6` circuit for `AND_6` -/

/-- `{0, 1}`-weight subset `MOD_6` gate with constant shift `c`, defined directly via canonical
`Cslib.Circuits.Boolean.modGate 6`. -/
@[expose] def shiftedSubsetMod6 (mask : BitString 6) (c : ℕ) (x : BitString 6) : Bool :=
  modGate 6 (6 + c) (Fin.append (fun i => mask i && x i) (fun _ => true))

/-- Equivalent arithmetic form of `shiftedSubsetMod6`. -/
theorem shiftedSubsetMod6_eq (mask : BitString 6) (c : ℕ) (x : BitString 6) :
    shiftedSubsetMod6 mask c x =
      decide (((Finset.univ.filter fun i : Fin 6 =>
        mask i = true ∧ x i = true).card + c) % 6 ≠ 0) := by
  unfold shiftedSubsetMod6 modGate
  change decide (BitString.weight (Fin.append (fun i => mask i && x i) (fun _ => true)) % 6 ≠ 0) = _
  rw [weight_append]
  simp [BitString.weight, Bool.and_eq_true]

/-- Exact `29`-gate `{0, 1}`-weight subset `MOD_2 ∘ MOD_6` circuit computing `AND_6`:
* `6` singletons (`c = 0`),
* `1` shifted singleton `(0,0,0,0,0,1)` (`c = 1`, always `true`),
* `15 = C(6, 4)` four-element subsets (`c = 0`),
* `6 = C(6, 5)` five-element subsets (`c = 0`),
* `1` full six-element subset `(1,1,1,1,1,1)` (`c = 2`). -/
@[expose] def and6SubsetGates : List (BitString 6 × ℕ) :=
  let allMasks : List (BitString 6) := (List.finRange 64).map fun m => fun i : Fin 6 =>
    m.val.testBit i.val
  let singles := (allMasks.filter fun m => BitString.weight m == 1).map fun m => (m, 0)
  let constOne := [(fun i : Fin 6 => decide (i.val = 5), 1)]
  let fours := (allMasks.filter fun m => BitString.weight m == 4).map fun m => (m, 0)
  let fives := (allMasks.filter fun m => BitString.weight m == 5).map fun m => (m, 0)
  let full := [(fun _ : Fin 6 => true, 2)]
  singles ++ constOne ++ fours ++ fives ++ full

/-- Evaluate the `29`-gate `MOD_2 ∘ MOD_6` circuit using canonical `modGate 2` over
`shiftedSubsetMod6` (`modGate 6`). -/
@[expose] def evalAnd6SubsetMod2Mod6 (x : BitString 6) : Bool :=
  modGate 2 and6SubsetGates.length fun idx : Fin and6SubsetGates.length =>
    let g := and6SubsetGates.get idx
    shiftedSubsetMod6 g.1 g.2 x

/-- `and6SubsetGates` has exact gate count `29`. -/
theorem length_and6SubsetGates : and6SubsetGates.length = 29 := by
  decide

/-- **Exact `64 / 64` verification**: `evalAnd6SubsetMod2Mod6` computes `AND_6` identically on all
`2 ^ 6 = 64` inputs `x : BitString 6`, using `29` `{0, 1}`-weight `modGate 6` gates under a single
`modGate 2` output gate. -/
theorem eval_and6SubsetMod2Mod6_eq_and (x : BitString 6) :
    evalAnd6SubsetMod2Mod6 x = decide (∀ i : Fin 6, x i = true) := by
  have hall : ∀ m : Fin 64,
      evalAnd6SubsetMod2Mod6 (fun i : Fin 6 => m.val.testBit i.val) =
        decide (∀ i : Fin 6, m.val.testBit i.val = true) := by
    decide
  have hx : x = fun i : Fin 6 => (BitString.equivFin 6 x : ℕ).testBit i.val :=
    funext fun i => (BitString.testBit_equivFin x i).symm
  rw [hx]
  exact hall (BitString.equivFin 6 x)

end Cslib.Circuits.Boolean.Mod6
