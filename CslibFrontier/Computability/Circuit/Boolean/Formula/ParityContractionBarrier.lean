/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Formula.Restriction
public import CslibFrontier.Computability.Circuit.Boolean.Khrapchenko
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Khrapchenko–Contraction Subcube Restriction-Tree Barrier for Parity

The tensor-contraction `#CircuitSAT` counter (`ContractionCounting.exists_booleanCircuitSatCounter`,
[OpenAI2026ETH]) runs in time `2 ^ (contractionExponent A s) · poly(|enc|)` on `s`-gate circuits,
where `contractionExponent A s = A * (s + 1) / √⌊log₂ (s + 2)⌋`. This module proves unconditionally
that any subcube cover or restriction tree of `{0, 1} ^ n` combined with contraction-exponent leaf
counting incurs total leaf work at least `2 ^ n` on `parity n`, even though `parity (2 ^ k)` has
quadratic De Morgan leaf size `(2 ^ k) ^ 2` (`parityFormula`).

## Main definitions & results

* `Cslib.Circuits.Boolean.contractionExponent`: `A * (s + 1) / Nat.sqrt (Nat.log 2 (s + 2))`.
* `Cslib.Circuits.Boolean.sq_card_free_le_leafSize_of_agrees_parity`,
  `card_free_le_contractionExponent_of_agrees_parity`: subcube Khrapchenko and contraction bounds.
* `Cslib.Circuits.Boolean.two_pow_le_sum_two_pow_contractionExponent_of_parity_subcubeCover`,
  `two_pow_le_sum_two_pow_contractionExponent_of_restrict_parity`: unconditional `≥ 2 ^ n` barrier.

## References

* [V. M. Khrapchenko][Khrapchenko1971]; [OpenAI][OpenAI2026ETH].
-/

public section

namespace Cslib.Circuits.Boolean

open Cslib.BitString Cslib.Circuits Finset Function

/-- The tensor-contraction `#CircuitSAT` time exponent `A * (s + 1) / ⌊√⌊log₂ (s + 2)⌋⌋` for a
circuit or formula of gate count `s` and constant `A` (`ContractionCounting`). -/
@[expose] def contractionExponent (A s : ℕ) : ℕ :=
  A * (s + 1) / Nat.sqrt (Nat.log 2 (s + 2))

/-- The number of Boolean inputs in `BitString n` agreeing with a partial assignment `ρ` equals
`2 ^ #ρ.free`. -/
theorem card_filter_agrees_eq_two_pow_card_free {n : ℕ} (ρ : PartialAssignment (Fin n)) :
    #(univ.filter fun x : BitString n => ρ.Agrees x) = 2 ^ #ρ.free := by
  let toFree : BitString n → (ρ.free → Bool) := fun x i => x i.val
  let fromFree : (ρ.free → Bool) → BitString n := fun f i =>
    if hi : i ∈ ρ.free then f ⟨i, hi⟩ else (ρ i).getD false
  have hbij :
      #(univ.filter fun x : BitString n => ρ.Agrees x) = #(univ : Finset (ρ.free → Bool)) :=
    Finset.card_bij (fun x _ => toFree x) (fun _ _ => mem_univ _)
      (fun x hx y hy hEq => funext fun i => by
        cases hρ : ρ i with
        | none => exact congrFun hEq ⟨i, PartialAssignment.mem_free.2 hρ⟩
        | some b => rw [(mem_filter.1 hx).2 i b hρ, (mem_filter.1 hy).2 i b hρ])
      (fun f _ => ⟨fromFree f, mem_filter.2 ⟨mem_univ _, fun i b hρ => by simp [fromFree, hρ]⟩,
        funext fun ⟨i, hi⟩ => by simp [toFree, fromFree, PartialAssignment.mem_free.1 hi]⟩)
  rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]

/-- Any finite family of partial assignments whose subcubes cover `BitString n` satisfies
`2 ^ n ≤ ∑ i ∈ S, 2 ^ #(ρ i).free`. -/
theorem two_pow_le_sum_two_pow_card_free_of_subcubeCover {ι : Type*} {n : ℕ} (S : Finset ι)
    (ρ : ι → PartialAssignment (Fin n))
    (hcov : ∀ x : BitString n, ∃ i ∈ S, (ρ i).Agrees x) :
    2 ^ n ≤ ∑ i ∈ S, 2 ^ #(ρ i).free := by
  have huniv : (univ : Finset (BitString n)) ⊆ S.biUnion fun i =>
      univ.filter fun x : BitString n => (ρ i).Agrees x := fun x _ => by
    obtain ⟨i, hiS, hAg⟩ := hcov x
    exact mem_biUnion.2 ⟨i, hiS, mem_filter.2 ⟨mem_univ x, hAg⟩⟩
  calc 2 ^ n = #(univ : Finset (BitString n)) := by
        simp [BitString, Fintype.card_bool, Fintype.card_fin]
    _ ≤ #(S.biUnion fun i => univ.filter fun x : BitString n => (ρ i).Agrees x) :=
        Finset.card_le_card huniv
    _ ≤ ∑ i ∈ S, #(univ.filter fun x : BitString n => (ρ i).Agrees x) := Finset.card_biUnion_le
    _ = ∑ i ∈ S, 2 ^ #(ρ i).free :=
        Finset.sum_congr rfl fun i _ => card_filter_agrees_eq_two_pow_card_free (ρ i)

private theorem card_free_le_card_neighbors_parity_agrees {n : ℕ} (ρ : PartialAssignment (Fin n))
    {a : BitString n} (ha : ρ.Agrees a) {c : Bool} (hc : parity n a ≠ c) :
    #ρ.free ≤ #{b ∈ (univ.filter fun b => ρ.Agrees b ∧ parity n b = c) | hammingDist a b = 1} := by
  refine card_le_card_of_injOn (fun i => update a i (!a i)) (fun i hi => ?_) fun i _ j _ hEq => ?_
  · have hfree : ρ i = none := PartialAssignment.mem_free.1 hi
    simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    refine ⟨⟨fun j b hj => ?_, ?_⟩, hammingDist_update_of_ne (by simp)⟩
    · have hne : j ≠ i := fun hEq => by subst hEq; simp [hfree] at hj
      rw [update_of_ne hne]; exact ha j b hj
    · rw [parity, parityOn_update_not (mem_univ i)]
      cases h : parityOn univ a <;> cases c <;> simp_all [parity]
  · by_contra hne; have hAt := congrFun hEq i; simp [update_of_ne hne] at hAt

/-- **Khrapchenko bound on parity subcubes:** if a De Morgan formula `F` computes `parity n` (or
its negation, shifted by `flip : Bool`) on every input agreeing with a partial assignment `ρ`, then
`(#ρ.free) ^ 2 ≤ F.leafSize`. -/
theorem sq_card_free_le_leafSize_of_agrees_parity {n : ℕ} (ρ : PartialAssignment (Fin n))
    {F : Formula signature n} (flip : Bool)
    (hF : ∀ x : BitString n, ρ.Agrees x → F.eval interpretation x = (parity n x ^^ flip)) :
    (#ρ.free) ^ 2 ≤ F.leafSize := by
  rcases Nat.eq_zero_or_pos #ρ.free with hzero | hpos
  · simp [hzero]
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.1 hpos
  have hi₀_none : ρ i₀ = none := PartialAssignment.mem_free.1 hi₀
  let base : BitString n := ρ.fill (fun _ => false)
  have hbase : ρ.Agrees base := PartialAssignment.agrees_fill ρ _
  have hne : (univ.filter fun x : BitString n => ρ.Agrees x ∧ parity n x = !flip).Nonempty := by
    by_cases hpar : parity n base = !flip
    · exact ⟨base, mem_filter.2 ⟨mem_univ _, hbase, hpar⟩⟩
    · refine ⟨update base i₀ (!base i₀), mem_filter.2 ⟨mem_univ _, fun j b hj => ?_, ?_⟩⟩
      · have hne_ji : j ≠ i₀ := fun hEq => by subst hEq; simp [hi₀_none] at hj
        rw [update_of_ne hne_ji]; exact hbase j b hj
      · rw [parity, parityOn_update_not (mem_univ i₀)]
        cases h : parityOn univ base <;> cases flip <;> simp_all [parity]
  rw [sq]
  exact F.mul_le_leafSize (A := univ.filter fun x => ρ.Agrees x ∧ parity n x = !flip)
    (B := univ.filter fun x => ρ.Agrees x ∧ parity n x = flip)
    (fun a ha => by rw [hF a (mem_filter.1 ha).2.1, (mem_filter.1 ha).2.2]; cases flip <;> rfl)
    (fun b hb => by rw [hF b (mem_filter.1 hb).2.1, (mem_filter.1 hb).2.2]; cases flip <;> rfl) hne
    (fun a ha => card_free_le_card_neighbors_parity_agrees ρ (mem_filter.1 ha).2.1
      (by simp [(mem_filter.1 ha).2.2]))
    (fun b hb => card_free_le_card_neighbors_parity_agrees ρ (mem_filter.1 hb).2.1
      (by simp [(mem_filter.1 hb).2.2]))

/-- Exact integer domination: whenever `1 ≤ A` and `m ^ 2 ≤ s + 1`, the contraction exponent
satisfies `m ≤ contractionExponent A s`. -/
theorem le_contractionExponent_of_sq_le_succ {A m s : ℕ} (hA : 1 ≤ A) (hm : m ^ 2 ≤ s + 1) :
    m ≤ contractionExponent A s := by
  unfold contractionExponent; set k := Nat.sqrt (Nat.log 2 (s + 2))
  have hk_pos : 0 < k := Nat.sqrt_pos.2 (Nat.log_pos Nat.one_lt_two (by omega))
  have hk2_le : k * k ≤ s + 1 :=
    (Nat.sqrt_le _).trans (Nat.lt_succ_iff.1 (Nat.log_lt_of_lt_pow (by omega) Nat.lt_two_pow_self))
  have hmk_sq : (m * k) ^ 2 ≤ (s + 1) ^ 2 := by
    calc (m * k) ^ 2 = m ^ 2 * (k * k) := by ring
      _ ≤ (s + 1) * (s + 1) := Nat.mul_le_mul hm hk2_le
      _ = (s + 1) ^ 2 := by ring
  have hmk : m * k ≤ s + 1 := by nlinarith
  exact (Nat.le_div_iff_mul_le hk_pos).2 (hmk.trans (Nat.le_mul_of_pos_left (s + 1) hA))

/-- Per-subcube contraction barrier: every De Morgan formula agreeing with `parity n` (or its
negation) on the subcube of `ρ` has contraction exponent at least `#ρ.free` for every `A ≥ 1`. -/
theorem card_free_le_contractionExponent_of_agrees_parity {n A : ℕ} (hA : 1 ≤ A)
    (ρ : PartialAssignment (Fin n)) {F : Formula signature n} (flip : Bool)
    (hF : ∀ x : BitString n, ρ.Agrees x → F.eval interpretation x = (parity n x ^^ flip)) :
    #ρ.free ≤ contractionExponent A F.size := by
  have hleaf := sq_card_free_le_leafSize_of_agrees_parity ρ flip hF
  have hsz : F.leafSize ≤ F.size + 1 := by have := F.leafSize_le Boolean.arity_le_two; omega
  exact le_contractionExponent_of_sq_le_succ hA (hleaf.trans hsz)

/-- **Khrapchenko–Contraction subcube-cover barrier for `parity n`:** for every finite subcube
cover `(S, ρ)` of `BitString n`, every `A ≥ 1`, and every family of De Morgan formulas `F i`
agreeing with `parity n` (up to `flip i`) on `ρ i`, total contraction-exponent leaf budget is at
least `2 ^ n`. -/
theorem two_pow_le_sum_two_pow_contractionExponent_of_parity_subcubeCover {ι : Type*} {n A : ℕ}
    (hA : 1 ≤ A) (S : Finset ι) (ρ : ι → PartialAssignment (Fin n))
    (hcov : ∀ x : BitString n, ∃ i ∈ S, (ρ i).Agrees x)
    (F : ι → Formula signature n) (flip : ι → Bool)
    (hF : ∀ i ∈ S, ∀ x : BitString n,
      (ρ i).Agrees x → (F i).eval interpretation x = (parity n x ^^ flip i)) :
    2 ^ n ≤ ∑ i ∈ S, 2 ^ contractionExponent A (F i).size :=
  (two_pow_le_sum_two_pow_card_free_of_subcubeCover S ρ hcov).trans <|
    Finset.sum_le_sum fun i hi => Nat.pow_le_pow_right two_pos
      (card_free_le_contractionExponent_of_agrees_parity hA (ρ i) (flip i) (hF i hi))

/-- **Restriction-tree specialization for `Formula.restrict` on `parity n`:** for any De Morgan
formula `F` computing `parity n` (such as `parityFormula k 0` on `2 ^ k` bits), any finite subcube
cover `(S, ρ)` of `BitString n`, and any `A ≥ 1`, total contraction-exponent leaf work on
`F.restrict (ρ i)` is at least `2 ^ n`. -/
theorem two_pow_le_sum_two_pow_contractionExponent_of_restrict_parity {ι : Type*} {n A : ℕ}
    (hA : 1 ≤ A) {F : Formula signature n} (hF : F.Computes interpretation (parity n))
    (S : Finset ι) (ρ : ι → PartialAssignment (Fin n))
    (hcov : ∀ x : BitString n, ∃ i ∈ S, (ρ i).Agrees x) :
    2 ^ n ≤ ∑ i ∈ S, 2 ^ contractionExponent A (F.restrict (ρ i)).size :=
  two_pow_le_sum_two_pow_contractionExponent_of_parity_subcubeCover hA S ρ hcov
    (fun i => F.restrict (ρ i)) (fun _ => false) fun i _ x hAg => by
      rw [Formula.eval_restrict, PartialAssignment.agrees_iff_fill_eq.1 hAg,
        congrFun (Formula.computes_iff.1 hF) x, Bool.xor_false]

end Cslib.Circuits.Boolean
