/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.MCSP.PermOBDDAndAffineSubspace.Basic
import CslibFrontier.Computability.MCSP.PermOBDDAndAffineSubspace.Bitmask
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.BitString.ZModSpace

/-!
# Bit-Vector XOR Bridge and `𝔽₂` Affine-Subspace Characterizations

Connects integer XOR arithmetic on indices `< 2 ^ n` with vector addition over `BitString n`
(viewed as an `𝔽₂`-vector space via `Bool`), and establishes the `𝔽₂` subspace and affine-subspace
lemmas shared by the coset-doubling Word-RAM decider (`AffineDecider`), the Walsh–Hadamard
characterization (`LinearJuntaCharacterization`), and the constructive `levinKt` upper bounds
(`ComplexityAndKt`).

## Main definitions

* `Cslib.MCSP.PermOBDDAndAffineSubspace.decodeBit`: decodes `u : ℕ` into its `n`-bit vector
  `fun i => u.testBit i.val`.

## Main results

* `Cslib.MCSP.PermOBDDAndAffineSubspace.decodeBit_xor`: bitwise XOR corresponds to `BitString`
  addition (`+`).
* `Cslib.MCSP.PermOBDDAndAffineSubspace.finrank_sup_span_singleton_of_notMem`: adjoining a vector
  outside `V` increases `finrank Bool` by `1`.
* `Cslib.MCSP.PermOBDDAndAffineSubspace.affineSubspace_carrier_iff`: characterizes membership in
  `AffineSubspaceMCSP` once the `true` set is identified with a coset `v₀ + V`.

## Implementation notes

This module is purely algebraic/combinatorial and imports no Word-RAM machinery, allowing
`LinearJuntaCharacterization` and `ComplexityAndKt` to reuse `decodeBit` and `bitString_add_self`
without depending on `AffineDecider`.
-/

public section

namespace Cslib.MCSP.PermOBDDAndAffineSubspace

open Cslib.Circuits.Boolean Cslib.BitString

section DecodeBit

variable {n : ℕ}

/-- Decode a natural number `u` into its `n`-bit vector `(u.testBit i)`. -/
@[expose] def decodeBit (n u : ℕ) : BitString n :=
  fun i => u.testBit i.val

private theorem equivFin_decodeBit {u : ℕ} (hu : u < 2 ^ n) :
    (BitString.equivFin n (decodeBit n u) : ℕ) = u := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < n
  · exact BitString.testBit_equivFin (decodeBit n u) ⟨k, hk⟩
  · rw [testBit_val_equivFin_of_ge _ (by omega),
      Nat.testBit_lt_two_pow (hu.trans_le (Nat.pow_le_pow_right Nat.two_pos (by omega)))]

theorem decodeBit_equivFin (a : BitString n) :
    decodeBit n (BitString.equivFin n a : ℕ) = a := by
  funext i
  exact BitString.testBit_equivFin a i

theorem decodeBit_xor {u v : ℕ} :
    decodeBit n (u ^^^ v) = decodeBit n u + decodeBit n v := by
  funext i
  simp [decodeBit, Nat.testBit_xor, Pi.add_apply, Bool.add_eq_xor]

theorem xor_lt_two_pow {u v : ℕ} (hu : u < 2 ^ n) (hv : v < 2 ^ n) :
    u ^^^ v < 2 ^ n := by
  have heq : (BitString.equivFin n (decodeBit n (u ^^^ v)) : ℕ) = u ^^^ v := by
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < n
    · exact BitString.testBit_equivFin (decodeBit n (u ^^^ v)) ⟨k, hk⟩
    · rw [testBit_val_equivFin_of_ge _ (by omega), Nat.testBit_xor,
        Nat.testBit_lt_two_pow (hu.trans_le (Nat.pow_le_pow_right Nat.two_pos (by omega))),
        Nat.testBit_lt_two_pow (hv.trans_le (Nat.pow_le_pow_right Nat.two_pos (by omega)))]
      rfl
  rw [← heq]
  exact (BitString.equivFin n (decodeBit n (u ^^^ v))).isLt

theorem decodeBit_injective {u v : ℕ} (hu : u < 2 ^ n) (hv : v < 2 ^ n)
    (h : decodeBit n u = decodeBit n v) : u = v := by
  rw [← equivFin_decodeBit hu, ← equivFin_decodeBit hv, h]

theorem function_decodeBit (x : MCSP.Instance) {u : ℕ} (hu : u < 2 ^ x.arity) :
    x.function (decodeBit x.arity u) = x.table ⟨u, hu⟩ := by
  simp only [MCSP.Instance.function, MCSP.truthTable_symm_apply]
  congr 1
  exact Fin.ext (equivFin_decodeBit hu)

theorem bitString_add_self (a : BitString n) : a + a = 0 := by
  funext i
  simp only [Pi.add_apply, Pi.zero_apply, Bool.add_eq_xor, Bool.xor_self, Bool.zero_eq_false]

theorem bitString_vsub_eq_add (a b : BitString n) : a -ᵥ b = a + b := by
  rw [vsub_eq_sub, sub_eq_add_neg]
  have hneg : -b = b := (neg_eq_of_add_eq_zero_right (bitString_add_self b)).symm
  rw [hneg]

end DecodeBit

/-! ### Affine-subspace and `𝔽₂`-subspace characterizations -/

theorem not_mem_affineSubspaceMCSP_of_empty (x : MCSP.Instance)
    (h : ∀ j (hj : j < 2 ^ x.arity), x.table ⟨j, hj⟩ = false) :
    x ∉ AffineSubspaceMCSP := by
  rintro ⟨A, ⟨a, ha⟩, _, hiff⟩
  have htrue : x.function a = true := (hiff a).mpr ha
  have hu := (BitString.equivFin x.arity a).isLt
  have hfalse : x.function a = false := by
    rw [← decodeBit_equivFin a, function_decodeBit x hu]
    exact h _ hu
  rw [htrue] at hfalse
  exact Bool.noConfusion hfalse

theorem not_mem_affineSubspaceMCSP_of_three_point_fail (x : MCSP.Instance)
    {a b c : BitString x.arity}
    (ha : x.function a = true) (hb : x.function b = true) (hc : x.function c = true)
    (habc : x.function (a + b + c) = false) : x ∉ AffineSubspaceMCSP := by
  rintro ⟨A, _, _, hiff⟩
  have haA : a ∈ A := (hiff a).mp ha
  have hbA : b ∈ A := (hiff b).mp hb
  have hcA : c ∈ A := (hiff c).mp hc
  have hvsub : a -ᵥ b ∈ A.direction := AffineSubspace.vsub_mem_direction haA hbA
  have hmem : (a -ᵥ b) +ᵥ c ∈ A := AffineSubspace.vadd_mem_of_mem_direction hvsub hcA
  rw [bitString_vsub_eq_add, vadd_eq_add] at hmem
  have htrue : x.function (a + b + c) = true := (hiff _).mpr hmem
  rw [htrue] at habc
  exact Bool.noConfusion habc

section SubspaceRank

variable {n : ℕ} (V : Submodule Bool (BitString n))

theorem mem_sup_span_singleton_bool (δ v : BitString n) :
    v ∈ V ⊔ Submodule.span Bool {δ} ↔ v ∈ V ∨ v + δ ∈ V := by
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨u, hu, w, hw, rfl⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    cases c
    · left
      change u + (0 : Bool) • δ ∈ V
      rwa [zero_smul, add_zero]
    · right
      change u + (1 : Bool) • δ + δ ∈ V
      rwa [one_smul, add_assoc, bitString_add_self, add_zero]
  · rintro (hv | hvd)
    · exact ⟨v, hv, 0, Submodule.zero_mem _, add_zero v⟩
    · refine ⟨v + δ, hvd, δ, Submodule.subset_span (Set.mem_singleton δ), ?_⟩
      rw [add_assoc, bitString_add_self, add_zero]

theorem finrank_sup_span_singleton_of_notMem {δ : BitString n} (hδ : δ ∉ V) :
    Module.finrank Bool ↥(V ⊔ Submodule.span Bool {δ}) = Module.finrank Bool V + 1 := by
  have hmod := BitString.finrank_sup_add_finrank_inf_bool V (Submodule.span Bool {δ})
  have hinf : V ⊓ Submodule.span Bool {δ} = ⊥ := by
    rw [eq_bot_iff]
    rintro y ⟨hyV, hyS⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hyS
    cases c
    · change (0 : Bool) • δ ∈ (⊥ : Submodule Bool (BitString n))
      simpa only [zero_smul] using Submodule.zero_mem (⊥ : Submodule Bool (BitString n))
    · change (1 : Bool) • δ ∈ V at hyV
      rw [one_smul] at hyV
      exact False.elim (hδ hyV)
  have hinf0 : Module.finrank Bool ↥(V ⊓ Submodule.span Bool {δ}) = 0 := by
    rw [hinf, finrank_bot]
  have hne : δ ≠ 0 := fun h0 => hδ (h0 ▸ V.zero_mem)
  have hspan1 : Module.finrank Bool (Submodule.span Bool {δ}) = 1 := by
    rw [← BitString.finrank_submoduleZModIso, BitString.submoduleZModIso_span, Set.image_singleton]
    have hneZ : BitString.toZModSpace (Fin n) δ ≠ 0 :=
      fun h0 => hne ((BitString.toZModSpace (Fin n)).injective (by rwa [map_zero]))
    exact finrank_span_singleton hneZ
  change Module.finrank Bool ↥(V ⊔ Submodule.span Bool {δ}) +
      Module.finrank Bool ↥(V ⊓ Submodule.span Bool {δ}) =
      Module.finrank Bool V + Module.finrank Bool (Submodule.span Bool {δ}) at hmod
  rw [hinf0, hspan1, add_zero] at hmod
  exact hmod

theorem finrank_le_arity_bool : Module.finrank Bool V ≤ n := by
  have h := BitString.finrank_orthogonal_add_finrank_bool V
  change Module.finrank Bool (BitString.orthogonal V) + Module.finrank Bool V =
    Fintype.card (Fin n) at h
  rw [Fintype.card_fin] at h
  omega

theorem two_mul_two_pow_finrank_le_of_notMem {δ : BitString n} (hδ : δ ∉ V) :
    2 * 2 ^ Module.finrank Bool V ≤ 2 ^ n := by
  have hlt : Module.finrank Bool V + 1 ≤ n := by
    rw [← finrank_sup_span_singleton_of_notMem V hδ]
    exact finrank_le_arity_bool (V ⊔ Submodule.span Bool {δ})
  calc 2 * 2 ^ Module.finrank Bool V = 2 ^ (Module.finrank Bool V + 1) := by
        rw [pow_succ, mul_comm]
    _ ≤ 2 ^ n := Nat.pow_le_pow_right Nat.two_pos hlt

end SubspaceRank

theorem affineSubspace_carrier_iff (x : MCSP.Instance) (v₀ : BitString x.arity)
    (V : Submodule Bool (BitString x.arity))
    (hcar : ∀ a : BitString x.arity, x.function a = true ↔ a + v₀ ∈ V) :
    x ∈ AffineSubspaceMCSP ↔ x.arity - Module.finrank Bool V ≤ x.threshold := by
  let A : AffineSubspace Bool (BitString x.arity) := AffineSubspace.mk' v₀ V
  have hAmem : ∀ a : BitString x.arity, x.function a = true ↔ a ∈ A := by
    intro a
    rw [hcar a, AffineSubspace.mem_mk', bitString_vsub_eq_add]
  have hAne : (A : Set (BitString x.arity)).Nonempty := ⟨v₀, AffineSubspace.self_mem_mk' v₀ V⟩
  have hAdir : A.direction = V := AffineSubspace.direction_mk' v₀ V
  constructor
  · rintro ⟨A', _, hcod, hA'iff⟩
    have hEq : A' = A := by
      apply SetLike.ext
      intro a
      rw [← hA'iff a, hAmem a]
    rwa [hEq, hAdir] at hcod
  · intro hcod
    exact ⟨A, hAne, hAdir ▸ hcod, hAmem⟩

end Cslib.MCSP.PermOBDDAndAffineSubspace
