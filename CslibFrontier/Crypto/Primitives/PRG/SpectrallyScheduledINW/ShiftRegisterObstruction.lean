/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.BranchingProgram.Regular
public import CslibFrontier.Crypto.Primitives.PRG.SpectrallyScheduledINW.SpectralComposition
import CslibFrontier.Crypto.Primitives.PRG.SpectrallyScheduledINW.DoublyExpSchedule
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.List.FoldlIdx
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Regular non-permutation `w / 2` transpose-energy blowup obstruction

While every regular read-once branching program (`ReadOnceProgram.IsRegular`) preserves forward
`ℓ²` energy in expectation (`expect_normSq_fnMat_mulVec_of_isRegular`), this module exhibits an
explicit regular non-permutation ROBP whose transpose transition matrices blow up `ℓ²` energy on
`1^⊥` by `w / 2` on **every** input string:

* `shiftRegisterROBP k` (`k ≥ 2`) is the `(k - 1)`-step binary shift register on `w = 2 ^ k`
  states (`s ↦ (2 * s + b) mod 2 ^ k`), which is regular (`shiftRegisterROBP_isRegular`).
* For the canonical mean-zero unit vector `parityUnitVec k` (`s ↦ (-1)^(s mod 2) / √(2 ^ k)`,
  `sum_parityUnitVec`, `sum_sq_parityUnitVec`), every input `z : BitString (k - 1)` satisfies
  `‖M(z)ᵀ (parityUnitVec k)‖₂² = 2 ^ k / 2` (`shiftRegisterROBP_transpose_energy_eq`).

This obstructs extending the width-free permutation spectral-composition lemma
(`bilinearBound_inwStepMat_sub_expectMat_perm`) directly to general regular non-permutation ROBPs.

## Main definitions

* `Cslib.Crypto.PRG.INW.shiftRegisterROBP`: `(k - 1)`-step binary shift register on `2 ^ k` states.
* `Cslib.Crypto.PRG.INW.parityUnitVec`: alternating mean-zero unit vector on `Fin (2 ^ k)`.

## Main results

* `Cslib.Crypto.PRG.INW.expect_normSq_fnMat_mulVec_of_isRegular`: forward `ℓ²`-energy conservation
  in expectation for all regular ROBPs.
* `Cslib.Crypto.PRG.INW.shiftRegisterROBP_isRegular`: regularity of `shiftRegisterROBP k` for
  every `k ≥ 1`.
* `Cslib.Crypto.PRG.INW.sum_parityUnitVec`, `Cslib.Crypto.PRG.INW.sum_sq_parityUnitVec`:
  `parityUnitVec k` is a unit vector in `1^⊥`.
* `Cslib.Crypto.PRG.INW.shiftRegisterROBP_transpose_energy_eq`: exact `2 ^ k / 2` transpose
  `ℓ²`-energy blowup on every input `z : BitString (k - 1)` for `k ≥ 2`.

## Implementation notes

* The transpose-energy witness vector is factored into the named definition `parityUnitVec` with
  standalone mean-zero and unit-norm lemmas (`sum_parityUnitVec`, `sum_sq_parityUnitVec`),
  eliminating inline `let`-bindings and 3-conjunct conclusions from
  `shiftRegisterROBP_transpose_energy_eq`.
* Multi-step shift-register evaluation is characterized arithmetically via `bitValNat` in
  `shiftRegister_foldlIdx_val`, reducing the full `(k - 1)`-step map to a two-valued parity
  projection onto `{bitValNat z, bitValNat z + 2 ^ (k - 1)}`.

## References

* [M. Braverman, A. Rao, R. Raz, A. Yehudayoff, *Pseudorandom Generators for Regular Branching
  Programs*][BRRY2014]
-/

public section

namespace Cslib.Crypto.PRG.INW

open Cslib Cslib.BitString Cslib.BranchingPrograms Finset
open scoped BigOperators

section RegularForwardEnergy

variable {L w : ℕ}

private theorem sum_uniBitMat_col_of_isRegular {P : ReadOnceProgram L (Fin w) Bool}
    (hreg : P.IsRegular) :
    ∀ (m t : ℕ) (j : Fin w), ∑ i, uniBitMat P.stepAt t m i j = 1
  | 0, t, j => by
    simp [uniBitMat, uniSymMat, fnMat]
  | m + 1, t, j => by
    have h1 (s' : Fin w) : ∑ s, uniBitMat P.stepAt t 1 s s' = 1 := by
      by_cases ht : t < L
      · rw [uniBitMat, uniSymMat_one_eq_stepAvgMat P ht]
        simp only [stepAvgMat]
        rw [← expect_sum_comm, Fintype.expect_bool]
        simp only [fnMat, sum_boole]
        have hr := hreg ⟨t, ht⟩ s'
        have hr' : (#{u : Fin w | P.step ⟨t, ht⟩ u false = s'} : ℝ) +
            (#{u : Fin w | P.step ⟨t, ht⟩ u true = s'} : ℝ) = 2 := by exact_mod_cast hr
        linarith
      · simp only [uniBitMat, uniSymMat]
        rw [← expect_sum_comm]
        have heq (u : Fin 1 → Bool) :
            ∑ x : Fin w, fnMat (fun r => (List.ofFn u).foldlIdx P.stepAt r t) x s' = 1 := by
          simp [fnMat, List.ofFn_succ, ReadOnceProgram.stepAt, ht]
        exact (expect_congr rfl fun u _ => heq u).trans (Fintype.expect_const _)
    have hsplit : uniBitMat P.stepAt t (1 + m) =
        matMul (uniBitMat P.stepAt t 1) (uniBitMat P.stepAt (t + 1) m) :=
      uniSymMat_add P.stepAt t 1 m
    rw [Nat.add_comm m 1, hsplit]
    simp only [matMul]
    rw [sum_comm]
    simp only [← sum_mul, h1, one_mul]
    exact sum_uniBitMat_col_of_isRegular hreg m (t + 1) j

/-- **Forward `ℓ²`-energy conservation for all regular ROBPs**:
for every regular ROBP `P : ReadOnceProgram L (Fin w) Bool` and every vector `v : Fin w → ℝ`,
`𝔼 y, ‖M_P(y) v‖₂² = ‖v‖₂²`. -/
theorem expect_normSq_fnMat_mulVec_of_isRegular {P : ReadOnceProgram L (Fin w) Bool}
    (hreg : P.IsRegular) (v : Fin w → ℝ) :
    𝔼 y : BitString L,
        ∑ s, (∑ t, fnMat (fun u => (List.ofFn y).foldlIdx P.stepAt u 0) s t * v t) ^ 2 =
      ∑ s, v s ^ 2 := by
  have hterm (y : BitString L) (s : Fin w) :
      (∑ t, fnMat (fun u => (List.ofFn y).foldlIdx P.stepAt u 0) s t * v t) ^ 2 =
        ∑ t, fnMat (fun u => (List.ofFn y).foldlIdx P.stepAt u 0) s t * v t ^ 2 := by
    simp [fnMat]
  simp_rw [hterm]
  rw [expect_sum_comm]
  calc ∑ s, 𝔼 y : BitString L,
          ∑ t, fnMat (fun u => (List.ofFn y).foldlIdx P.stepAt u 0) s t * v t ^ 2
      = ∑ s, ∑ t, uniBitMat P.stepAt 0 L s t * v t ^ 2 := by
        refine sum_congr rfl fun s _ => ?_
        rw [expect_sum_comm]
        exact sum_congr rfl fun t _ => (expect_mul ..).symm
    _ = ∑ t, (∑ s, uniBitMat P.stepAt 0 L s t) * v t ^ 2 := by sum_ring
    _ = ∑ t, v t ^ 2 := by
        simp [sum_uniBitMat_col_of_isRegular hreg L 0]

end RegularForwardEnergy

section ShiftRegister

/-- The `(k - 1)`-step binary shift register on `2 ^ k` states
(`step _ s b = (2 * s + b) mod 2 ^ k`). -/
@[expose] def shiftRegisterROBP (k : ℕ) : ReadOnceProgram (k - 1) (Fin (2 ^ k)) Bool where
  start := ⟨0, by positivity⟩
  step _ s b := ⟨(2 * s.val + if b then 1 else 0) % 2 ^ k, Nat.mod_lt _ (by positivity)⟩
  accept _ := false

/-- The alternating parity unit vector `s ↦ (-1)^(s mod 2) / √(2 ^ k)` in `1^⊥` on
`Fin (2 ^ k)`. -/
@[expose] noncomputable def parityUnitVec (k : ℕ) : Fin (2 ^ k) → ℝ :=
  fun s => (if s.val % 2 = 0 then (1 : ℝ) else -1) / Real.sqrt (2 ^ k)

/-- For every `k ≥ 1`, the binary shift register on `2 ^ k` states is a regular ROBP. -/
theorem shiftRegisterROBP_isRegular {k : ℕ} (hk : 1 ≤ k) :
    (shiftRegisterROBP k).IsRegular := by
  intro t v
  have hpow : 2 * 2 ^ (k - 1) = 2 ^ k := by rw [← pow_succ', Nat.sub_add_cancel hk]
  let u₀ : Fin (2 ^ k) := ⟨v.val / 2, by omega⟩
  let u₁ : Fin (2 ^ k) := ⟨v.val / 2 + 2 ^ (k - 1), by omega⟩
  have hu_ne : u₀ ≠ u₁ := by
    intro h
    have hv := congrArg Fin.val h
    dsimp only [u₀, u₁] at hv
    have : 0 < 2 ^ (k - 1) := by positivity
    omega
  -- Preimage of `v` under bit `b`: two states on matching parity, empty otherwise.
  have hset_eq (b : Bool) :
      ({u : Fin (2 ^ k) | (shiftRegisterROBP k).step t u b = v} : Finset (Fin (2 ^ k))) =
        if (v.val % 2 = 1) ↔ (b = true) then {u₀, u₁} else ∅ := by
    split_ifs with hb
    · ext u
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, shiftRegisterROBP,
        Fin.ext_iff, u₀, u₁]
      have hbit : (if b = true then 1 else 0) = v.val % 2 := by
        cases b <;> simp only [Bool.false_eq_true, iff_false, iff_true] at hb <;> simp <;> omega
      rw [hbit]
      constructor
      · intro hmod
        have hlt : 2 * u.val + v.val % 2 < 2 * 2 ^ k := by omega
        by_cases h1 : 2 * u.val + v.val % 2 < 2 ^ k
        · rw [Nat.mod_eq_of_lt h1] at hmod
          left
          omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
          right
          omega
      · rintro (hu | hu) <;> rw [hu]
        · have : 2 * (v.val / 2) + v.val % 2 = v.val := Nat.div_add_mod v.val 2
          rw [this, Nat.mod_eq_of_lt v.isLt]
        · have : 2 * (v.val / 2 + 2 ^ (k - 1)) + v.val % 2 = v.val + 2 ^ k := by
            have := Nat.div_add_mod v.val 2
            omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt v.isLt]
    · ext u
      simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, shiftRegisterROBP,
        Fin.ext_iff]
      intro hmod
      have heven : 2 ∣ 2 ^ k := ⟨2 ^ (k - 1), hpow.symm⟩
      have hpar : ((2 * u.val + if b then 1 else 0) % 2 ^ k) % 2 = v.val % 2 :=
        congrArg (· % 2) hmod
      rw [Nat.mod_mod_of_dvd _ heven] at hpar
      cases b <;> simp only [Bool.false_eq_true, iff_false, iff_true] at hb <;>
        simp at hpar <;> omega
  -- Exactly one of `b = false` or `b = true` matches the parity of `v`, giving in-degree `2`.
  have hf_eq := hset_eq false
  have ht_eq := hset_eq true
  by_cases hv : v.val % 2 = 1
  · simp only [hv, Bool.false_eq_true, iff_false, not_true_eq_false, ↓reduceIte] at hf_eq
    simp only [hv, iff_self, ↓reduceIte] at ht_eq
    rw [hf_eq, ht_eq, Finset.card_empty, Finset.card_pair hu_ne]
  · simp only [hv, Bool.false_eq_true, iff_self, ↓reduceIte] at hf_eq
    simp only [hv, iff_true, ↓reduceIte] at ht_eq
    rw [hf_eq, ht_eq, Finset.card_pair hu_ne, Finset.card_empty]

private theorem card_even_fin_two_pow {k : ℕ} (hk : 1 ≤ k) :
    #{s : Fin (2 ^ k) | s.val % 2 = 0} = 2 ^ (k - 1) := by
  have hpow : 2 * 2 ^ (k - 1) = 2 ^ k := by rw [← pow_succ', Nat.sub_add_cancel hk]
  let e : Fin (2 ^ (k - 1)) ↪ Fin (2 ^ k) :=
    ⟨fun i => ⟨2 * i.val, by omega⟩, fun i j h => Fin.ext (by
      have hval := congrArg Fin.val h
      dsimp only at hval
      omega)⟩
  have hmap : ({s : Fin (2 ^ k) | s.val % 2 = 0} : Finset (Fin (2 ^ k))) = univ.map e := by
    ext s
    simp only [mem_filter, mem_univ, true_and, mem_map]
    constructor
    · intro hs
      refine ⟨⟨s.val / 2, by omega⟩, Fin.ext ?_⟩
      change 2 * (s.val / 2) = s.val
      omega
    · rintro ⟨i, rfl⟩
      change (2 * i.val) % 2 = 0
      omega
  rw [hmap, card_map, card_univ, Fintype.card_fin]

private theorem card_odd_fin_two_pow {k : ℕ} (hk : 1 ≤ k) :
    #{s : Fin (2 ^ k) | s.val % 2 ≠ 0} = 2 ^ (k - 1) := by
  have hpow : 2 * 2 ^ (k - 1) = 2 ^ k := by rw [← pow_succ', Nat.sub_add_cancel hk]
  have hadd := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 ^ k))))
    (p := fun s : Fin (2 ^ k) => s.val % 2 = 0)
  rw [card_univ, Fintype.card_fin, card_even_fin_two_pow hk] at hadd
  simp only [ne_eq]
  omega

/-- The alternating parity vector `parityUnitVec k` has mean zero for every `k ≥ 1`. -/
theorem sum_parityUnitVec {k : ℕ} (hk : 1 ≤ k) :
    ∑ s, parityUnitVec k s = 0 := by
  have h1 : ∑ s : Fin (2 ^ k), parityUnitVec k s =
      (∑ s : Fin (2 ^ k), (if s.val % 2 = 0 then (1 : ℝ) else -1)) / Real.sqrt (2 ^ k) := by
    simp only [parityUnitVec, sum_div]
  rw [h1]
  have hsplit : ∑ s : Fin (2 ^ k), (if s.val % 2 = 0 then (1 : ℝ) else -1) =
      (#{s : Fin (2 ^ k) | s.val % 2 = 0} : ℝ) -
        (#{s : Fin (2 ^ k) | s.val % 2 ≠ 0} : ℝ) := by
    rw [← sum_filter_add_sum_filter_not univ (fun s : Fin (2 ^ k) => s.val % 2 = 0)]
    have ha : ∑ s ∈ univ.filter (fun s : Fin (2 ^ k) => s.val % 2 = 0),
        (if s.val % 2 = 0 then (1 : ℝ) else -1) =
        (#{s : Fin (2 ^ k) | s.val % 2 = 0} : ℝ) := by
      rw [sum_congr rfl fun s hs => ite_eq_left (mem_filter.mp hs).2, sum_const, nsmul_eq_mul,
        mul_one]
    have hb : ∑ s ∈ univ.filter (fun s : Fin (2 ^ k) => ¬ s.val % 2 = 0),
        (if s.val % 2 = 0 then (1 : ℝ) else -1) =
        -(#{s : Fin (2 ^ k) | s.val % 2 ≠ 0} : ℝ) := by
      rw [sum_congr rfl fun s hs => ite_eq_right (mem_filter.mp hs).2, sum_const, nsmul_eq_mul]
      ring
    rw [ha, hb]
    ring
  rw [hsplit, card_even_fin_two_pow hk, card_odd_fin_two_pow hk, sub_self, zero_div]

/-- The alternating parity vector `parityUnitVec k` has unit `ℓ²` norm. -/
theorem sum_sq_parityUnitVec (k : ℕ) :
    ∑ s, parityUnitVec k s ^ 2 = 1 := by
  have hw_pos : (0 : ℝ) < 2 ^ k := by positivity
  have hterm (s : Fin (2 ^ k)) : parityUnitVec k s ^ 2 = 1 / (2 ^ k : ℝ) := by
    dsimp only [parityUnitVec]
    rw [div_pow, Real.sq_sqrt hw_pos.le]
    split_ifs <;> norm_num
  simp_rw [hterm, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp

private def bitValNat : {m : ℕ} → BitString m → ℕ
  | 0, _ => 0
  | m + 1, z => 2 * bitValNat (Fin.init z) + if z (Fin.last m) then 1 else 0

private theorem bitValNat_lt : ∀ {m : ℕ} (z : BitString m), bitValNat z < 2 ^ m
  | 0, _ => Nat.zero_lt_one
  | m + 1, z => by
    have ih := bitValNat_lt (Fin.init z)
    dsimp only [bitValNat]
    rw [pow_succ']
    split_ifs <;> omega

private theorem shiftRegister_foldlIdx_val {k : ℕ} :
    ∀ (m : ℕ), m ≤ k - 1 → ∀ (z : BitString m) (s : Fin (2 ^ k)),
      ((List.ofFn z).foldlIdx (shiftRegisterROBP k).stepAt s 0).val =
        (2 ^ m * s.val + bitValNat z) % 2 ^ k
  | 0, _, _, s => by simp [bitValNat, Nat.mod_eq_of_lt s.isLt]
  | m + 1, hm, z, s => by
    have hinit : List.ofFn z = List.ofFn (Fin.init z) ++ [z (Fin.last m)] := by
      rw [List.ofFn_succ', List.concat_eq_append]
      rfl
    rw [hinit, List.foldlIdx_append, List.length_ofFn, Nat.zero_add, List.foldlIdx_cons,
      List.foldlIdx_nil]
    have hprev := shiftRegister_foldlIdx_val m (by omega) (Fin.init z) s
    have hmlt : m < k - 1 := by omega
    dsimp only [ReadOnceProgram.stepAt]
    rw [dite_eq_left hmlt]
    change (2 * ((List.ofFn (Fin.init z)).foldlIdx (shiftRegisterROBP k).stepAt s 0).val +
        if z (Fin.last m) then 1 else 0) % 2 ^ k =
      (2 ^ (m + 1) * s.val + (2 * bitValNat (Fin.init z) +
        if z (Fin.last m) then 1 else 0)) % 2 ^ k
    rw [hprev]
    have h1 : (2 * ((2 ^ m * s.val + bitValNat (Fin.init z)) % 2 ^ k)) % 2 ^ k =
        (2 * (2 ^ m * s.val + bitValNat (Fin.init z))) % 2 ^ k := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    rw [Nat.add_mod, h1, ← Nat.add_mod]
    congr 1
    rw [pow_succ']
    ring

/-- After all `k - 1` steps on input `z`, `shiftRegisterROBP k` maps every even state to `t₀`
(with value `bitValNat z`) and every odd state to `t₁` (with value `bitValNat z + 2 ^ (k - 1)`). -/
private theorem shiftRegister_foldlIdx_full {k : ℕ} (hk : 2 ≤ k) (z : BitString (k - 1))
    {t₀ t₁ : Fin (2 ^ k)} (ht₀ : t₀.val = bitValNat z)
    (ht₁ : t₁.val = bitValNat z + 2 ^ (k - 1)) (s : Fin (2 ^ k)) :
    (List.ofFn z).foldlIdx (shiftRegisterROBP k).stepAt s 0 =
      if s.val % 2 = 0 then t₀ else t₁ := by
  have hpow : 2 * 2 ^ (k - 1) = 2 ^ k := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hZlt : bitValNat z < 2 ^ (k - 1) := bitValNat_lt z
  apply Fin.ext
  rw [shiftRegister_foldlIdx_val (k - 1) le_rfl z s]
  by_cases hs : s.val % 2 = 0
  · rw [ite_eq_left hs, ht₀]
    set q := s.val / 2
    have hq : s.val = 2 * q := by omega
    have hdiv : 2 ^ (k - 1) * s.val = q * 2 ^ k :=
      calc 2 ^ (k - 1) * s.val = 2 ^ (k - 1) * (2 * q) := by rw [hq]
        _ = q * (2 * 2 ^ (k - 1)) := by ring
        _ = q * 2 ^ k := by rw [hpow]
    rw [hdiv, Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt (by omega)]
  · rw [ite_eq_right hs, ht₁]
    set q := s.val / 2
    have hq : s.val = 2 * q + 1 := by omega
    have hdiv : 2 ^ (k - 1) * s.val = q * 2 ^ k + 2 ^ (k - 1) :=
      calc 2 ^ (k - 1) * s.val = 2 ^ (k - 1) * (2 * q + 1) := by rw [hq]
        _ = q * (2 * 2 ^ (k - 1)) + 2 ^ (k - 1) := by ring
        _ = q * 2 ^ k + 2 ^ (k - 1) := by rw [hpow]
    have hreassoc : q * 2 ^ k + 2 ^ (k - 1) + bitValNat z =
        q * 2 ^ k + (bitValNat z + 2 ^ (k - 1)) := by omega
    rw [hdiv, hreassoc, Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt (by omega)]

/-- **Exact `w / 2` regular non-permutation transpose-energy blowup**:
for every `k ≥ 2` (`w = 2 ^ k ≥ 4`) and every input `z : BitString (k - 1)` to the regular shift
register `shiftRegisterROBP k`, the transpose transition matrix maps the mean-zero unit vector
`parityUnitVec k` (`sum_parityUnitVec`, `sum_sq_parityUnitVec`) to a vector of squared `ℓ²` norm
`2 ^ k / 2`. -/
theorem shiftRegisterROBP_transpose_energy_eq {k : ℕ} (hk : 2 ≤ k) (z : BitString (k - 1)) :
    ∑ t, (∑ s, fnMat (fun r => (List.ofFn z).foldlIdx (shiftRegisterROBP k).stepAt r 0) s t *
        parityUnitVec k s) ^ 2 = (2 ^ k : ℝ) / 2 := by
  have hk1 : 1 ≤ k := by omega
  have hpow : 2 * 2 ^ (k - 1) = 2 ^ k := by rw [← pow_succ', Nat.sub_add_cancel hk1]
  have hw_pos : (0 : ℝ) < 2 ^ k := by positivity
  have hZlt : bitValNat z < 2 ^ (k - 1) := bitValNat_lt z
  let t₀ : Fin (2 ^ k) :=
    ⟨bitValNat z, lt_of_lt_of_le hZlt (Nat.pow_le_pow_right (by omega) (Nat.sub_le k 1))⟩
  let t₁ : Fin (2 ^ k) := ⟨bitValNat z + 2 ^ (k - 1), by omega⟩
  have ht_ne : t₀ ≠ t₁ := by
    intro h
    have hv := congrArg Fin.val h
    dsimp only [t₀, t₁] at hv
    have : 0 < 2 ^ (k - 1) := by positivity
    omega
  -- Evaluate each coordinate of `M(z)ᵀ (parityUnitVec k)`: supported only on `{t₀, t₁}`.
  have hcol (t : Fin (2 ^ k)) :
      ∑ s, fnMat (fun r => (List.ofFn z).foldlIdx (shiftRegisterROBP k).stepAt r 0) s t *
          parityUnitVec k s =
        if t = t₀ then (2 ^ (k - 1) : ℝ) / Real.sqrt (2 ^ k)
        else if t = t₁ then -((2 ^ (k - 1) : ℝ) / Real.sqrt (2 ^ k))
        else 0 := by
    simp_rw [fnMat, shiftRegister_foldlIdx_full hk z (t₀ := t₀) (t₁ := t₁) rfl rfl]
    split_ifs with h0 h1
    · subst h0
      have hterm (s : Fin (2 ^ k)) :
          (if (if s.val % 2 = 0 then t₀ else t₁) = t₀ then (1 : ℝ) else 0) * parityUnitVec k s =
            if s.val % 2 = 0 then 1 / Real.sqrt (2 ^ k) else 0 := by
        by_cases hs : s.val % 2 = 0 <;> simp [hs, parityUnitVec, ht_ne.symm]
      simp_rw [hterm, ← sum_filter, sum_const, nsmul_eq_mul, card_even_fin_two_pow hk1]
      push_cast
      ring
    · subst h1
      have hterm (s : Fin (2 ^ k)) :
          (if (if s.val % 2 = 0 then t₀ else t₁) = t₁ then (1 : ℝ) else 0) * parityUnitVec k s =
            if s.val % 2 ≠ 0 then -1 / Real.sqrt (2 ^ k) else 0 := by
        by_cases hs : s.val % 2 = 0 <;> simp [hs, parityUnitVec, ht_ne]
      simp_rw [hterm, ← sum_filter, sum_const, nsmul_eq_mul, card_odd_fin_two_pow hk1]
      push_cast
      ring
    · refine sum_eq_zero fun s _ => ?_
      by_cases hs : s.val % 2 = 0 <;> simp [hs, Ne.symm h0, Ne.symm h1]
  -- Sum the two nonzero squared entries to obtain `(2 ^ (k - 1)) ^ 2 * 2 / 2 ^ k = 2 ^ k / 2`.
  simp_rw [hcol]
  have hsum_two : ∑ t : Fin (2 ^ k),
      (if t = t₀ then (2 ^ (k - 1) : ℝ) / Real.sqrt (2 ^ k)
       else if t = t₁ then -((2 ^ (k - 1) : ℝ) / Real.sqrt (2 ^ k))
       else 0) ^ 2 =
      ((2 ^ (k - 1) : ℝ) / Real.sqrt (2 ^ k)) ^ 2 +
        (-((2 ^ (k - 1) : ℝ) / Real.sqrt (2 ^ k))) ^ 2 := by
    rw [Finset.sum_eq_add t₀ t₁ ht_ne]
    · simp [ht_ne.symm]
    · intro t _ ht
      simp [ht.1, ht.2]
    · intro h
      exact absurd (mem_univ t₀) h
    · intro h
      exact absurd (mem_univ t₁) h
  rw [hsum_two, neg_sq, div_pow, Real.sq_sqrt hw_pos.le]
  have hpowR : (2 : ℝ) * (2 ^ (k - 1) : ℝ) = (2 ^ k : ℝ) := by exact_mod_cast hpow
  field_simp
  nlinarith [hpowR]

end ShiftRegister

end Cslib.Crypto.PRG.INW
