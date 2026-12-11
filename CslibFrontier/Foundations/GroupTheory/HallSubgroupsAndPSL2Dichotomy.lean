/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup

import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.Sylow
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.LinearAlgebra.Projectivization.PSL.PSL2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# P. Hall `π`-Subgroups of Finite Solvable Groups and the Finite-Field `PSL₂(F)` Dichotomy

Purely algebraic formalizations of finite solvable vs. non-abelian simple group structure theorems
with zero `Real` or `Complex` dependencies and zero use of the Feit–Thompson odd-order theorem:

1. **P. Hall's Hall `π`-subgroup theorem** (P. Hall, *"A note on soluble groups"*, *J. London Math.
   Soc.* s1-3(2):98–105, 1928, DOI `10.1112/jlms/s1-3.2.98`): for every finite solvable group `G`
   and every prime predicate `π : ℕ → Bool`, Hall `π`-subgroups exist (`exists_isHallSubgroup`),
   any two Hall `π`-subgroups are conjugate (`isHallSubgroup_conjugate`), and every `π`-subgroup
   conjugates into any fixed Hall `π`-subgroup (`exists_conj_le_isHallSubgroup`). Complement
   existence and `N`-conjugacy over elementary abelian normal `p`-subgroups
   (`exists_and_conj_complement_of_normal_elemAbelian`, reusing
   `Subgroup.exists_left_complement'_of_coprime` from `Mathlib.GroupTheory.SchurZassenhaus` for
   complement existence and proving the `N`-conjugacy half required for Hall conjugacy and
   domination directly by coprime 1-cocycle averaging over `G ⧸ N`), contrasted with the
   non-existence of Hall `{3, 5}`- and `{2, 5}`-subgroups alongside an
   order-`12` Hall `{2, 3}`-subgroup in `alternatingGroup (Fin 5)`
   (`alternatingGroup_fin5_hall_failure_and_witness`).
2. **Exact `Z(SL₂(F))` and `PSL₂(F)` finite-field cardinalities and 5-way simplicity/solvability
   dichotomy** (after C. Jordan, *Traité des substitutions et des équations algébriques*, 1870;
   E. H. Moore, *Bull. New York Math. Soc.* 3:73–78, 1893, and *Mathematical Papers*, Chicago
   Congress, pp. 208–242, 1896; L. E. Dickson, *Linear Groups: With an Exposition of the Galois
   Field Theory*, 1901): stated directly on Mathlib's `Matrix.SpecialLinearGroup (Fin 2) F` and
   `Matrix.ProjectiveSpecialLinearGroup (Fin 2) F`. Built cleanly on Mathlib's
   `Matrix.card_SL_field` (`Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card`), Iwasawa-based
   `PSL₂` simplicity `Matrix.ProjectiveSpecialLinearGroup.rank_two_simple` and commutator lemma
   `SL2Simple.PSL_commutator_eq_top` (`Mathlib.LinearAlgebra.Projectivization.PSL.PSL2` and
   `Mathlib.GroupTheory.GroupAction.Iwasawa`), faithful projective-line permutation representation
   `Projectivization.PSLAction.toPermHom` (`Mathlib.LinearAlgebra.Projectivization.Action`), and
   projective-line cardinality `Projectivization.card_of_finrank_two`
   (`Mathlib.LinearAlgebra.Projectivization.Cardinality`), without duplicating Burnside transfer or
   `Z`-group solvability already present in `Mathlib.GroupTheory.Transfer` and
   `Mathlib.GroupTheory.SpecificGroups.ZGroup`:
   - `card_center_sl2_and_psl2`: exact `ringChar F = 2` vs. `ringChar F ≠ 2` orders of
     `Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F)` and
     `Matrix.ProjectiveSpecialLinearGroup (Fin 2) F`.
   - `psl2_and_sl2_finite_field_dichotomy`: across every finite field `F`, `4 ≤ Fintype.card F` is
     equivalent to simplicity of `PSL₂(F)`, non-solvability of `PSL₂(F)`, non-solvability of
     `SL₂(F)`, perfectness `commutator (SL₂(F)) = ⊤`, and perfectness `commutator (PSL₂(F)) = ⊤`.

In the Barrington / Barrington–Thérien bounded-width branching-program classification of `NC¹` vs.
`ACC⁰` ([Barrington1989], [BarringtonTherien1988]; formalized in
`CslibFrontier.Computability.Circuit.Boolean.Barrington`,
`CslibFrontier.Computability.Circuit.Boolean.SL2F4Barrington`,
`CslibFrontier.Computability.Circuit.Boolean.BarringtonNonSolvableAndWordMixing`,
`CslibFrontier.Computability.Circuit.Boolean.BarringtonSolvable`, and
`CslibFrontier.Computability.Circuit.Boolean.BarringtonTherienACC0`), this dichotomy pinpoints the
exact threshold separating finite fields where `SL₂(F)` and `PSL₂(F)` monoid programs collapse into
`ACC⁰` with full Hall `π`-subgroup systems (`Fintype.card F ≤ 3`, i.e., `𝔽₂` and `𝔽₃`) from those
capturing all of nonuniform `NC¹` (`4 ≤ Fintype.card F`, generalizing the `GF4` specialization in
`CslibFrontier.Foundations.GroupTheory.SL2F4`).

## Main definitions

* `Cslib.GroupTheory.HallAndPSL2.IsPiNat`: natural numbers whose prime divisors satisfy `π`.
* `Cslib.GroupTheory.HallAndPSL2.IsHallSubgroup`: Hall `π`-subgroup predicate (`|H|` is a `π`-number
  and `H.index` is a `π'`-number).

## Main results

* `Cslib.GroupTheory.HallAndPSL2.IsHallSubgroup.coprime_card_index`: coprimality of `Nat.card H`
  and `H.index` for a Hall `π`-subgroup of a finite group.
* `Cslib.GroupTheory.HallAndPSL2.exists_and_conj_complement_of_normal_elemAbelian`: elementary
  abelian coprime complement existence and `N`-conjugacy.
* `Cslib.GroupTheory.HallAndPSL2.exists_isHallSubgroup`,
  `Cslib.GroupTheory.HallAndPSL2.isHallSubgroup_conjugate`,
  `Cslib.GroupTheory.HallAndPSL2.exists_conj_le_isHallSubgroup`: P. Hall's existence, conjugacy,
  and domination theorems for finite solvable groups.
* `Cslib.GroupTheory.HallAndPSL2.alternatingGroup_fin5_hall_failure_and_witness`: non-existence of
  Hall `{3, 5}`- and `{2, 5}`-subgroups in `A₅` alongside an order-`12` Hall `{2, 3}`-subgroup.
* `Cslib.GroupTheory.HallAndPSL2.card_center_sl2_and_psl2`: exact cardinalities of
  `Z(SL₂(F))` and `PSL₂(F)` over finite fields (`ringChar F = 2` vs. `ringChar F ≠ 2`).
* `Cslib.GroupTheory.HallAndPSL2.psl2_and_sl2_finite_field_dichotomy`: complete 5-way finite-field
  simplicity, solvability, and perfectness `iff` dichotomy for `PSL₂(F)` and `SL₂(F)`.

## References

* P. Hall, *"A note on soluble groups"*, *J. London Math. Soc.* s1-3(2):98–105, 1928
  (DOI `10.1112/jlms/s1-3.2.98`)
* C. Jordan, *Traité des substitutions et des équations algébriques*, Gauthier-Villars, Paris, 1870
* E. H. Moore, *"A doubly-infinite system of simple groups"*, *Bull. New York Math. Soc.* 3:73–78,
  1893; *Mathematical Papers Read at the International Mathematical Congress, Chicago, 1893*,
  Macmillan, pp. 208–242, 1896
* L. E. Dickson, *Linear Groups: With an Exposition of the Galois Field Theory*, B. G. Teubner,
  Leipzig, 1901
* [D. A. Barrington, *Bounded-width polynomial-size branching programs recognize exactly those
  languages in NC¹*, JCSS 38(1):150–164, 1989][Barrington1989]
* [D. A. Mix Barrington, D. Thérien, *Finite monoids and the fine structure of NC¹*, JACM
  35(4):941–952, 1988][BarringtonTherien1988]
-/

assert_not_exists Real

public section

namespace Cslib.GroupTheory.HallAndPSL2

open scoped BigOperators commutatorElement Matrix

universe u

private theorem mem_normal_iff_mk'_eq_one {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (g : G) : g ∈ N ↔ QuotientGroup.mk' N g = 1 :=
  (QuotientGroup.eq_one_iff g).symm

/-! ### 1. P. Hall's (1928) complete Hall `π`-subgroup theorem for finite solvable groups -/

/-- A natural number `n` is a `π`-number if every prime divisor `p ∣ n` satisfies `π p = true`. -/
@[expose] def IsPiNat (π : ℕ → Bool) (n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → π p = true

/-- A subgroup `H ≤ G` is a Hall `π`-subgroup if `Nat.card H` is a `π`-number and `H.index` is a
`π'`-number. -/
@[expose] def IsHallSubgroup {G : Type*} [Group G] (π : ℕ → Bool) (H : Subgroup G) : Prop :=
  IsPiNat π (Nat.card H) ∧ IsPiNat (fun p => !π p) H.index

/-- For any Hall `π`-subgroup `H` of a finite group `G`, `Nat.card H` and `H.index` are coprime. -/
theorem IsHallSubgroup.coprime_card_index {G : Type*} [Group G] [Finite G]
    {π : ℕ → Bool} {H : Subgroup G} (hH : IsHallSubgroup π H) :
    Nat.Coprime (Nat.card H) H.index := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  have hgt1 : 1 < Nat.gcd (Nat.card H) H.index :=
    lt_of_le_of_ne (Nat.gcd_pos_of_pos_left _ Nat.card_pos) (Ne.symm hne)
  have hp : (Nat.gcd (Nat.card H) H.index).minFac.Prime := Nat.minFac_prime (Nat.ne_of_gt hgt1)
  have hd : (Nat.gcd (Nat.card H) H.index).minFac ∣ Nat.gcd (Nat.card H) H.index :=
    Nat.minFac_dvd _
  have h1 := hH.left _ hp (hd.trans (Nat.gcd_dvd_left _ _))
  have h2 := hH.right _ hp (hd.trans (Nat.gcd_dvd_right _ _))
  dsimp only at h2
  rw [h1] at h2
  exact Bool.false_ne_true h2

private theorem exists_mul_of_sup_normal {G : Type*} [Group G] (K N : Subgroup G) [hN : N.Normal]
    {g : G} (hg : g ∈ K ⊔ N) : ∃ k ∈ K, ∃ n ∈ N, k * n = g := by
  let S : Subgroup G :=
    { carrier := {x : G | ∃ k ∈ K, ∃ n ∈ N, k * n = x}
      one_mem' := ⟨1, K.one_mem, 1, N.one_mem, one_mul 1⟩
      mul_mem' := by
        rintro _ _ ⟨k₁, hk₁, n₁, hn₁, rfl⟩ ⟨k₂, hk₂, n₂, hn₂, rfl⟩
        refine ⟨k₁ * k₂, K.mul_mem hk₁ hk₂, k₂⁻¹ * n₁ * k₂ * n₂,
          N.mul_mem (by simpa only [inv_inv] using hN.conj_mem n₁ hn₁ k₂⁻¹) hn₂, ?_⟩
        simp only [mul_assoc, mul_inv_cancel_left]
      inv_mem' := by
        rintro _ ⟨k, hk, n, hn, rfl⟩
        refine ⟨k⁻¹, K.inv_mem hk, k * n⁻¹ * k⁻¹, hN.conj_mem n⁻¹ (N.inv_mem hn) k, ?_⟩
        simp only [mul_inv_rev, mul_assoc, inv_mul_cancel_left] }
  have hKN : K ⊔ N ≤ S := sup_le
    (fun k hk => ⟨k, hk, 1, N.one_mem, mul_one k⟩)
    (fun n hn => ⟨1, K.one_mem, n, hn, one_mul n⟩)
  exact hKN hg

private theorem conj_pow {G : Type*} [Group G] (g x : G) (n : ℕ) :
    (g * x * g⁻¹) ^ n = g * x ^ n * g⁻¹ := by
  induction n with
  | zero => simp only [pow_zero, mul_one, mul_inv_cancel]
  | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      simp only [mul_assoc, inv_mul_cancel_left]

/-- A complement `K` to a normal subgroup `N` maps bijectively onto `G ⧸ N` under
`QuotientGroup.mk'`. -/
private theorem bijective_mk'_comp_subtype {G : Type*} [Group G] {K N : Subgroup G} [N.Normal]
    (hDK : Disjoint K N) (hSK : K ⊔ N = ⊤) :
    Function.Bijective ((QuotientGroup.mk' N).comp K.subtype) := by
  refine ⟨fun k₁ k₂ hk => ?_, fun x => ?_⟩
  · have hmem : (k₁⁻¹ * k₂).val ∈ N :=
      (mem_normal_iff_mk'_eq_one N _).mpr (by
        rw [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv]
        exact inv_mul_eq_one.mpr hk)
    exact inv_mul_eq_one.mp (Subtype.ext (Subgroup.disjoint_def.mp hDK (k₁⁻¹ * k₂).property hmem))
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N x
    obtain ⟨k, hk, n, hn, rfl⟩ := exists_mul_of_sup_normal K N (hSK.symm ▸ Subgroup.mem_top g)
    have hn0 : QuotientGroup.mk' N n = 1 := (mem_normal_iff_mk'_eq_one N _).mp hn
    exact ⟨⟨k, hk⟩, by
      simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, map_mul, hn0, mul_one]⟩

/-- Modular inverse exponent `m` inverting `N.index` on an exponent-`p` subgroup `N`. -/
private theorem exists_pow_index_inv {G : Type*} [Group G]
    {N : Subgroup G} {p : ℕ} (hp : p.Prime)
    (hexp : ∀ x ∈ N, x ^ p = 1) (hcop : Nat.Coprime p N.index) :
    ∃ m : ℕ, ∀ a : N, (a ^ N.index) ^ m = a := by
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  let u : (ZMod p)ˣ := ZMod.unitOfCoprime N.index hcop.symm
  let m : ℕ := ((u⁻¹ : (ZMod p)ˣ) : ZMod p).val
  have hqm_mod : (N.index * m) % p = 1 := by
    have hz : ((N.index * m : ℕ) : ZMod p) = 1 := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val]
      exact Units.mul_inv u
    simpa only [ZMod.val_natCast, ZMod.val_one] using congrArg ZMod.val hz
  refine ⟨m, fun a => ?_⟩
  have hexpN : a ^ p = 1 := Subtype.ext (hexp a.val a.property)
  rw [← pow_mul, ← Nat.div_add_mod (N.index * m) p, hqm_mod, pow_add, pow_mul, hexpN,
    one_pow, pow_one, one_mul]

/-- `CommGroup` structure on a subgroup whose elements commute pairwise. -/
@[instance_reducible] private def commGroupSubgroup {G : Type*} [Group G] {N : Subgroup G}
    (hcomm : ∀ x ∈ N, ∀ y ∈ N, x * y = y * x) : CommGroup N :=
  { (inferInstance : Group N) with
    mul_comm := fun a b => Subtype.ext (hcomm a.val a.property b.val b.property) }

/-- Conjugation by `g : G` restricted to a normal subgroup `N` as an automorphism `N →* N`. -/
private def conjNormalHom {G : Type*} [Group G] (N : Subgroup G) [hN : N.Normal] (g : G) :
    N →* N where
  toFun a := ⟨g * a.val * g⁻¹, hN.conj_mem a.val a.property g⟩
  map_one' := Subtype.ext (by simp only [Subgroup.coe_one, mul_one, mul_inv_cancel])
  map_mul' a b := Subtype.ext (by simp only [Subgroup.coe_mul, mul_assoc, inv_mul_cancel_left])

/-- Complement existence for a normal elementary abelian subgroup via Mathlib's
`Subgroup.exists_left_complement'_of_coprime` (`Mathlib.GroupTheory.SchurZassenhaus`). -/
private theorem exists_complement_of_normal_elemAbelian {G : Type*} [Group G] [Finite G]
    {N : Subgroup G} [hN : N.Normal] {p : ℕ} (hp : p.Prime)
    (hexp : ∀ x ∈ N, x ^ p = 1) (hcop : Nat.Coprime p N.index) :
    ∃ H : Subgroup G, Disjoint H N ∧ H ⊔ N = ⊤ ∧ Nat.card H = N.index := by
  have hNcop : Nat.Coprime (Nat.card N) N.index := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    let q := (Nat.gcd (Nat.card N) N.index).minFac
    have hq : q.Prime := Nat.minFac_prime hne
    have hqdvd : q ∣ Nat.gcd (Nat.card N) N.index := Nat.minFac_dvd _
    have hqN : q ∣ Nat.card N := hqdvd.trans (Nat.gcd_dvd_left _ _)
    have hqI : q ∣ N.index := hqdvd.trans (Nat.gcd_dvd_right _ _)
    have : Fact q.Prime := ⟨hq⟩
    obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := N) q hqN
    have hzp : orderOf z ∣ p :=
      orderOf_dvd_of_pow_eq_one (Subtype.ext (hexp z.val z.property))
    rw [hz] at hzp
    have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hzp
    exact hq.not_dvd_one (hcop ▸ Nat.dvd_gcd (hqp ▸ dvd_rfl) hqI)
  obtain ⟨H, hH⟩ := Subgroup.exists_left_complement'_of_coprime hNcop
  exact ⟨H, hH.disjoint, hH.sup_eq_top, hH.index_eq_card.symm⟩

/-- `N`-conjugacy of complements to a normal elementary abelian subgroup via 1-cocycle averaging. -/
private theorem conj_complement_of_normal_elemAbelian {G : Type*} [Group G] [Finite G]
    {N : Subgroup G} [hN : N.Normal] {p : ℕ} (hp : p.Prime)
    (hcomm : ∀ x ∈ N, ∀ y ∈ N, x * y = y * x) (hexp : ∀ x ∈ N, x ^ p = 1)
    (hcop : Nat.Coprime p N.index) {H₁ H₂ : Subgroup G}
    (hD₁ : Disjoint H₁ N) (hS₁ : H₁ ⊔ N = ⊤) (hD₂ : Disjoint H₂ N) (hS₂ : H₂ ⊔ N = ⊤) :
    ∃ a ∈ N, H₂ = H₁.map (MulAut.conj a).toMonoidHom := by
  let : CommGroup N := commGroupSubgroup hcomm
  let : Fintype (G ⧸ N) := Fintype.ofFinite (G ⧸ N)
  let : Fintype H₁ := Fintype.ofFinite H₁
  obtain ⟨m, hpow_qm⟩ := exists_pow_index_inv hp hexp hcop
  let conjN := conjNormalHom N
  let e₁ : H₁ ≃* G ⧸ N := MulEquiv.ofBijective _ (bijective_mk'_comp_subtype hD₁ hS₁)
  let e₂ : H₂ ≃* G ⧸ N := MulEquiv.ofBijective _ (bijective_mk'_comp_subtype hD₂ hS₂)
  let φ : H₁ ≃* H₂ := e₁.trans e₂.symm
  have hcard_H₁ : Fintype.card H₁ = N.index := by
    rw [Fintype.card_congr e₁.toEquiv, ← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card]
  have hφ_mk (h : H₁) : QuotientGroup.mk' N (φ h).val = QuotientGroup.mk' N h.val :=
    e₂.apply_symm_apply (e₁ h)
  have hδ_mem (h : H₁) : (φ h).val * h.val⁻¹ ∈ N :=
    (mem_normal_iff_mk'_eq_one N _).mpr (by rw [map_mul, map_inv, hφ_mk h, mul_inv_cancel])
  let δ : H₁ → N := fun h => ⟨(φ h).val * h.val⁻¹, hδ_mem h⟩
  have hδ_coc (h₁ h₂ : H₁) : δ (h₁ * h₂) = conjN h₁.val (δ h₂) * δ h₁ := by
    ext
    have hconj_eq : (φ h₁).val * (δ h₂).val * (φ h₁).val⁻¹ = h₁.val * (δ h₂).val * h₁.val⁻¹ := by
      have hw : h₁.val * (δ h₂).val * h₁.val⁻¹ ∈ N :=
        hN.conj_mem (δ h₂).val (δ h₂).property h₁.val
      rw [(inv_mul_cancel_right (φ h₁).val h₁.val).symm]
      calc ((δ h₁).val * h₁.val) * (δ h₂).val * ((δ h₁).val * h₁.val)⁻¹
          = (δ h₁).val * (h₁.val * (δ h₂).val * h₁.val⁻¹) * ((δ h₁).val)⁻¹ := by
              simp only [mul_inv_rev, mul_assoc]
        _ = (h₁.val * (δ h₂).val * h₁.val⁻¹) * (δ h₁).val * ((δ h₁).val)⁻¹ := by
              rw [hcomm (δ h₁).val (δ h₁).property _ hw]
        _ = h₁.val * (δ h₂).val * h₁.val⁻¹ := by simp only [mul_assoc, mul_inv_cancel, mul_one]
    calc (δ (h₁ * h₂)).val = (φ h₁).val * (φ h₂).val * h₂.val⁻¹ * h₁.val⁻¹ := by
            simp only [δ, map_mul, Subgroup.coe_mul, mul_inv_rev, mul_assoc]
      _ = ((φ h₁).val * (δ h₂).val * (φ h₁).val⁻¹) * (δ h₁).val := by
            simp only [δ, mul_assoc, inv_mul_cancel_left]
      _ = (conjN h₁.val (δ h₂) * δ h₁).val := by rw [hconj_eq]; rfl
  let d : N := ∏ h₂ : H₁, δ h₂
  have hd_eq (h₁ : H₁) : d = conjN h₁.val d * δ h₁ ^ N.index := by
    have hprod := Finset.prod_congr (rfl : (Finset.univ : Finset H₁) = Finset.univ)
      fun h₂ _ => hδ_coc h₁ h₂
    have hlhs : (∏ h₂ : H₁, δ (h₁ * h₂)) = d := Equiv.prod_comp (Equiv.mulLeft h₁) δ
    rw [hlhs, Finset.prod_mul_distrib, ← map_prod (conjN h₁.val), Finset.prod_const,
      Finset.card_univ, hcard_H₁] at hprod
    exact hprod
  let a₀ : N := d ^ m
  have ha_eq (h₁ : H₁) : (φ h₁).val = a₀.val * h₁.val * a₀.val⁻¹ := by
    have hp1 := congrArg (· ^ m) (hd_eq h₁)
    rw [mul_pow, ← map_pow (conjN h₁.val), hpow_qm] at hp1
    have hδ_val : δ h₁ = a₀ * (conjN h₁.val a₀)⁻¹ := by
      rw [mul_comm a₀]
      exact eq_inv_mul_of_mul_eq hp1.symm
    have hG := congrArg Subtype.val hδ_val
    simp only [δ, conjN, conjNormalHom, Subgroup.coe_mul, Subgroup.coe_inv, MonoidHom.coe_mk,
      OneHom.coe_mk, mul_inv_rev, inv_inv] at hG
    calc (φ h₁).val = ((φ h₁).val * h₁.val⁻¹) * h₁.val :=
          (inv_mul_cancel_right (φ h₁).val h₁.val).symm
      _ = (a₀.val * (h₁.val * (a₀.val⁻¹ * h₁.val⁻¹))) * h₁.val := by rw [hG]
      _ = a₀.val * h₁.val * a₀.val⁻¹ := by simp only [mul_assoc, inv_mul_cancel, mul_one]
  refine ⟨a₀.val, a₀.property, Subgroup.ext fun g => ?_⟩
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  refine ⟨fun hg => ?_, fun ⟨x, hx, hgx⟩ => ?_⟩
  · obtain ⟨h₁, hh₁⟩ := φ.surjective ⟨g, hg⟩
    exact ⟨h₁.val, h₁.property, by rw [← ha_eq h₁, hh₁]⟩
  · rw [← hgx, ← ha_eq ⟨x, hx⟩]
    exact (φ ⟨x, hx⟩).property

/-- Elementary-abelian coprime Schur–Zassenhaus complement existence and `N`-conjugacy: if `N ⊴ G`
is a normal abelian subgroup of prime exponent `p` in a finite group `G` with
`Nat.Coprime p N.index`, then `N` admits a complement `H` of cardinality `N.index`, and any two
complements to `N` in `G` are conjugate by an element of `N`. -/
theorem exists_and_conj_complement_of_normal_elemAbelian {G : Type*} [Group G] [Finite G]
    {N : Subgroup G} [hN : N.Normal] {p : ℕ} (hp : p.Prime)
    (hcomm : ∀ x ∈ N, ∀ y ∈ N, x * y = y * x) (hexp : ∀ x ∈ N, x ^ p = 1)
    (hcop : Nat.Coprime p N.index) :
    (∃ H : Subgroup G, Disjoint H N ∧ H ⊔ N = ⊤ ∧ Nat.card H = N.index) ∧
    (∀ H₁ H₂ : Subgroup G,
      Disjoint H₁ N → H₁ ⊔ N = ⊤ → Disjoint H₂ N → H₂ ⊔ N = ⊤ →
      ∃ a ∈ N, H₂ = H₁.map (MulAut.conj a).toMonoidHom) :=
  ⟨exists_complement_of_normal_elemAbelian hp hexp hcop,
   fun _ _ hD₁ hS₁ hD₂ hS₂ =>
     conj_complement_of_normal_elemAbelian hp hcomm hexp hcop hD₁ hS₁ hD₂ hS₂⟩

private theorem isPiNat_one (π : ℕ → Bool) : IsPiNat π 1 :=
  fun _ hp hd => False.elim (hp.not_dvd_one hd)

private theorem IsPiNat.of_dvd {π : ℕ → Bool} {m n : ℕ} (hn : IsPiNat π n) (hd : m ∣ n) :
    IsPiNat π m :=
  fun p hp hpm => hn p hp (hpm.trans hd)

private theorem IsPiNat.mul {π : ℕ → Bool} {m n : ℕ} (hm : IsPiNat π m) (hn : IsPiNat π n) :
    IsPiNat π (m * n) :=
  fun p hp hpmn => (hp.dvd_mul.mp hpmn).elim (hm p hp) (hn p hp)

private theorem isPiNat_pow {π : ℕ → Bool} {p : ℕ} (hp : p.Prime) (hπ : π p = true) (d : ℕ) :
    IsPiNat π (p ^ d) := by
  intro q hq hqd
  have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqd)
  rwa [hqp]

private theorem exists_minimalNormal_elemAbelian (G : Type u) [Group G] [Finite G]
    [Group.IsSolvable G] [Nontrivial G] :
    ∃ (N : Subgroup G) (p d : ℕ), N.Normal ∧ p.Prime ∧ 1 ≤ d ∧ Nat.card N = p ^ d ∧
      (∀ x ∈ N, ∀ y ∈ N, x * y = y * x) ∧ (∀ x ∈ N, x ^ p = 1) := by
  obtain ⟨N, ⟨hN_norm, hN_ne⟩, hN_min⟩ :=
    (measure (fun M : Subgroup G => Nat.card M)).wf.has_min
      {M : Subgroup G | M.Normal ∧ M ≠ ⊥} ⟨⊤, inferInstance, top_ne_bot⟩
  have hmin_eq : ∀ M : Subgroup G, M.Normal → M ≠ ⊥ → M ≤ N → M = N := by
    intro M hMn hMb hMN
    by_contra hne
    exact hN_min M ⟨hMn, hMb⟩ (Subgroup.card_lt_of_lt (lt_of_le_of_ne hMN hne))
  have : N.Normal := hN_norm
  have hD_lt : ⁅N, N⁆ < N := Group.IsSolvable.commutator_lt_of_ne_bot hN_ne
  have hD_bot : ⁅N, N⁆ = ⊥ := by
    by_contra hDb
    exact hD_lt.ne (hmin_eq ⁅N, N⁆ (Subgroup.commutator_normal N N) hDb hD_lt.le)
  have hcomm : ∀ x ∈ N, ∀ y ∈ N, x * y = y * x := by
    intro x hx y hy
    have hc : ⁅x, y⁆ = 1 :=
      Subgroup.mem_bot.mp (hD_bot ▸ Subgroup.commutator_mem_commutator hx hy)
    rw [commutatorElement_def] at hc
    calc
      x * y = x * y * x⁻¹ * y⁻¹ * (y * x) := by
        simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
      _ = y * x := by rw [hc, one_mul]
  have : Nontrivial N := N.nontrivial_iff_ne_bot.mpr hN_ne
  have hcard_gt : 1 < Nat.card N := Finite.one_lt_card
  let p := (Nat.card N).minFac
  have hp : p.Prime := Nat.minFac_prime (Nat.ne_of_gt hcard_gt)
  have : Fact p.Prime := ⟨hp⟩
  have hp_dvd : p ∣ Nat.card N := Nat.minFac_dvd _
  let E : Subgroup G :=
    { carrier := {x : G | x ∈ N ∧ x ^ p = 1}
      one_mem' := ⟨N.one_mem, one_pow p⟩
      mul_mem' := fun {x y} hx hy =>
        ⟨N.mul_mem hx.left hy.left, by
          rw [Commute.mul_pow (hcomm x hx.left y hy.left), hx.right, hy.right, one_mul]⟩
      inv_mem' := fun {x} hx =>
        ⟨N.inv_mem hx.left, by rw [inv_pow, hx.right, inv_one]⟩ }
  have hE_norm : E.Normal :=
    ⟨fun x hx g => ⟨hN_norm.conj_mem x hx.left g, by
      rw [conj_pow, hx.right, mul_one, mul_inv_cancel]⟩⟩
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := N) p hp_dvd
  have hE_ne : E ≠ ⊥ := by
    intro hEb
    have hzE : z.val ∈ E := ⟨z.property, by
      rw [← Subgroup.coe_pow, ← hz, pow_orderOf_eq_one, Subgroup.coe_one]⟩
    have hz1 : z = 1 := Subtype.ext (Subgroup.mem_bot.mp (hEb ▸ hzE))
    rw [hz1, orderOf_one] at hz
    exact hp.ne_one hz.symm
  have hEN : E = N := hmin_eq E hE_norm hE_ne (fun _ hx => hx.left)
  have hexp : ∀ x ∈ N, x ^ p = 1 := fun x hx => (hEN ▸ hx : x ∈ E).right
  have hpgrp : IsPGroup p N := fun x => ⟨1, Subtype.ext (by
    rw [pow_one, Subgroup.coe_pow, hexp x.val x.property, Subgroup.coe_one])⟩
  obtain ⟨d, hd⟩ := IsPGroup.iff_card.mp hpgrp
  have hd1 : 1 ≤ d := by
    by_contra hd0
    have h0 : d = 0 := by omega
    rw [h0, pow_zero] at hd
    omega
  exact ⟨N, p, d, hN_norm, hp, hd1, hd, hcomm, hexp⟩

private theorem card_quotient_lt_of_card_prime_pow {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) {p d : ℕ} (hp : p.Prime) (hd1 : 1 ≤ d)
    (hcardN : Nat.card N = p ^ d) : Nat.card (G ⧸ N) < Nat.card G := by
  have hp_gt1 : 1 < p ^ d := one_lt_pow₀ hp.one_lt (by omega)
  have hmul := Subgroup.card_mul_index N
  rw [Subgroup.index_eq_card, hcardN] at hmul
  have hpos : 0 < Nat.card (G ⧸ N) := Nat.card_pos
  nlinarith

private theorem isHallSubgroup_map_mk {G : Type*} [Group G] {N : Subgroup G} [N.Normal]
    {π : ℕ → Bool} {H : Subgroup G} (hH : IsHallSubgroup π H) :
    IsHallSubgroup π (H.map (QuotientGroup.mk' N)) := by
  let f := (QuotientGroup.mk' N).domRestrict H
  have hrange : f.range = H.map (QuotientGroup.mk' N) := MonoidHom.domRestrict_range _ _
  have hcard_dvd : Nat.card (H.map (QuotientGroup.mk' N)) ∣ Nat.card H := by
    rw [← hrange, ← Subgroup.index_ker]
    exact Subgroup.index_dvd_card f.ker
  have hind_dvd : (H.map (QuotientGroup.mk' N)).index ∣ H.index :=
    H.index_map_dvd (QuotientGroup.mk'_surjective N)
  exact ⟨hH.left.of_dvd hcard_dvd, hH.right.of_dvd hind_dvd⟩

/-- A normal `p`-subgroup with `π p = true` is contained in every Hall `π`-subgroup. -/
private theorem le_of_isHallSubgroup_of_card_prime_pow {G : Type*} [Group G] [Finite G]
    {N H : Subgroup G} [N.Normal] {π : ℕ → Bool} {p d : ℕ}
    (hp : p.Prime) (hcardN : Nat.card N = p ^ d) (hπp : π p = true) (hH : IsHallSubgroup π H) :
    N ≤ H := by
  let M := H ⊔ N
  let HM := H.subgroupOf M
  let NM := N.subgroupOf M
  have : NM.Normal := Subgroup.normal_subgroupOf
  let f := (QuotientGroup.mk' NM).comp HM.subtype
  have hf_surj : Function.Surjective f := fun q => by
    obtain ⟨m, rfl⟩ := QuotientGroup.mk'_surjective NM q
    obtain ⟨h, hh, v, hv, hhv⟩ := exists_mul_of_sup_normal H N m.property
    have hm_eq : m = ⟨h, Subgroup.mem_sup_left hh⟩ * ⟨v, Subgroup.mem_sup_right hv⟩ :=
      Subtype.ext hhv.symm
    have hv0 : QuotientGroup.mk' NM ⟨v, Subgroup.mem_sup_right hv⟩ = 1 :=
      (mem_normal_iff_mk'_eq_one NM _).mp hv
    exact ⟨⟨⟨h, Subgroup.mem_sup_left hh⟩, hh⟩, by
      simp only [f, MonoidHom.comp_apply, Subgroup.coe_subtype, hm_eq, map_mul, hv0, mul_one]⟩
  have hHM_card : Nat.card HM = Nat.card f.ker * Nat.card (M ⧸ NM) := by
    have hc := Subgroup.card_mul_index f.ker
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hf_surj, Subgroup.card_top] at hc
    exact hc.symm
  have hNM_card : Nat.card NM = p ^ d := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe (le_sup_right : N ≤ M)).toEquiv, hcardN]
  have hM1 : Nat.card M = p ^ d * Nat.card (M ⧸ NM) := by
    rw [← hNM_card, ← Subgroup.index_eq_card]
    exact (Subgroup.card_mul_index NM).symm
  have hM2 : Nat.card M = Nat.card f.ker * HM.index * Nat.card (M ⧸ NM) := by
    have hc := (Subgroup.card_mul_index HM).symm
    rw [hHM_card] at hc
    linarith
  have hdvd_pow : H.relIndex M ∣ p ^ d :=
    ⟨Nat.card f.ker, by
      rw [mul_comm, ← Nat.eq_of_mul_eq_mul_right Nat.card_pos (hM2.symm.trans hM1)]; rfl⟩
  have hp_not_ind : ¬ p ∣ H.index := fun hpd => by
    have ht := hH.right p hp hpd
    dsimp only at ht
    rw [hπp] at ht
    exact Bool.false_ne_true ht
  have hrel1 : H.relIndex M = 1 :=
    Nat.dvd_one.mp ((hp.coprime_pow_of_not_dvd (m := d) hp_not_ind).symm.gcd_eq_one ▸
      Nat.dvd_gcd hdvd_pow (Subgroup.relIndex_dvd_index_of_le (le_sup_left : H ≤ M)))
  exact (le_sup_right : N ≤ M).trans (Subgroup.relIndex_eq_one.mp hrel1)

private theorem hall_exists_aux : ∀ (n : ℕ) (G : Type u) [Group G] [Finite G]
    [Group.IsSolvable G], Nat.card G = n →
    ∀ π : ℕ → Bool, ∃ H : Subgroup G, IsHallSubgroup π H := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro G _ _ _ hn π
    by_cases hsub : Subsingleton G
    · refine ⟨⊥, ?_, ?_⟩
      · rw [Subgroup.card_bot]
        exact isPiNat_one π
      · have htop : (⊥ : Subgroup G) = ⊤ := Subsingleton.elim _ _
        rw [htop, Subgroup.index_top]
        exact isPiNat_one _
    · have : Nontrivial G := not_subsingleton_iff_nontrivial.mp hsub
      obtain ⟨N, p, d, hN_norm, hp, hd1, hcardN, hcomm, hexp⟩ := exists_minimalNormal_elemAbelian G
      have : N.Normal := hN_norm
      have hcardQ_lt : Nat.card (G ⧸ N) < n :=
        hn ▸ card_quotient_lt_of_card_prime_pow N hp hd1 hcardN
      obtain ⟨Qbar, hQbar⟩ := ih (Nat.card (G ⧸ N)) hcardQ_lt (G ⧸ N) rfl π
      let qHom := QuotientGroup.mk' N
      let M := Qbar.comap qHom
      have hN_le_M : N ≤ M := by
        intro x hx
        change qHom x ∈ Qbar
        rw [(mem_normal_iff_mk'_eq_one N x).mp hx]
        exact Qbar.one_mem
      have hM_ind : M.index = Qbar.index :=
        Subgroup.index_comap_of_surjective Qbar (QuotientGroup.mk'_surjective N)
      have hQbar_eq : Nat.card (M ⧸ N.subgroupOf M) = Nat.card Qbar := by
        let φ : M →* Qbar :=
          { toFun := fun x => ⟨qHom x.val, x.property⟩
            map_one' := Subtype.ext (map_one qHom)
            map_mul' := fun x y => Subtype.ext (map_mul qHom x.val y.val) }
        have hsurj : Function.Surjective φ := fun y => by
          obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective N y.val
          exact ⟨⟨g, by change qHom g ∈ Qbar; rw [hg]; exact y.property⟩, Subtype.ext hg⟩
        have hker : φ.ker = N.subgroupOf M := by
          ext x
          change φ x = 1 ↔ x.val ∈ N
          rw [Subtype.ext_iff]
          exact QuotientGroup.eq_one_iff x.val
        rw [← Subgroup.index_eq_card, ← hker, Subgroup.index_ker,
          MonoidHom.range_eq_top.mpr hsurj, Subgroup.card_top]
      have hcardM : Nat.card M = Nat.card (N.subgroupOf M) * (N.subgroupOf M).index :=
        (Subgroup.card_mul_index (N.subgroupOf M)).symm
      have hNM_card : Nat.card (N.subgroupOf M) = p ^ d := by
        rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hN_le_M).toEquiv, hcardN]
      cases hπp : π p
      · have hnot_dvd : ¬ p ∣ (N.subgroupOf M).index := by
          rw [Subgroup.index_eq_card, hQbar_eq]
          intro hpd
          have ht := hQbar.left p hp hpd
          rw [hπp] at ht
          exact Bool.false_ne_true ht
        have hcop : Nat.Coprime p (N.subgroupOf M).index := hp.coprime_iff_not_dvd.mpr hnot_dvd
        have : (N.subgroupOf M).Normal := Subgroup.normal_subgroupOf
        obtain ⟨⟨H₀, _, _, hH₀_card⟩, _⟩ :=
          exists_and_conj_complement_of_normal_elemAbelian (G := M) (N := N.subgroupOf M) hp
            (fun x hx y hy => Subtype.ext (hcomm x.val hx y.val hy))
            (fun x hx => Subtype.ext (hexp x.val hx)) hcop
        refine ⟨H₀.map M.subtype, ?_, ?_⟩
        · have heq : Nat.card (H₀.map M.subtype) = Nat.card Qbar := by
            rw [← Nat.card_congr (H₀.equivMapOfInjective M.subtype M.subtype_injective).toEquiv,
              hH₀_card, Subgroup.index_eq_card, hQbar_eq]
          rw [heq]
          exact hQbar.left
        · rw [Subgroup.index_map_subtype H₀, hM_ind]
          have hH₀_ind : H₀.index = p ^ d := by
            have hm := Subgroup.card_mul_index H₀
            rw [hH₀_card, hcardM, hNM_card, mul_comm (p ^ d)] at hm
            exact Nat.eq_of_mul_eq_mul_left (Subgroup.index_pos) hm
          rw [hH₀_ind]
          exact (isPiNat_pow hp (by simp only [hπp]; rfl) d).mul hQbar.right
      · refine ⟨M, ?_, ?_⟩
        · rw [hcardM, hNM_card, Subgroup.index_eq_card, hQbar_eq]
          exact (isPiNat_pow hp hπp d).mul hQbar.left
        · rw [hM_ind]
          exact hQbar.right

/-- P. Hall's existence theorem (1928): every finite solvable group contains a Hall `π`-subgroup for
every prime predicate `π : ℕ → Bool`. -/
theorem exists_isHallSubgroup (G : Type*) [Group G] [Finite G] [Group.IsSolvable G]
    (π : ℕ → Bool) : ∃ H : Subgroup G, IsHallSubgroup π H :=
  hall_exists_aux (Nat.card G) G rfl π

private theorem hall_domination_aux : ∀ (n : ℕ) (G : Type u) [Group G] [Finite G]
    [Group.IsSolvable G], Nat.card G = n → ∀ {π : ℕ → Bool} {H K : Subgroup G},
    IsHallSubgroup π H → IsPiNat π (Nat.card K) → ∃ g : G, ∀ k ∈ K, g * k * g⁻¹ ∈ H := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro G _ _ _ hn π H K hH hK
    by_cases hsub : Subsingleton G
    · exact ⟨1, fun k _ => by rw [Subsingleton.elim (1 * k * 1⁻¹) 1]; exact H.one_mem⟩
    · have : Nontrivial G := not_subsingleton_iff_nontrivial.mp hsub
      obtain ⟨N, p, d, hN_norm, hp, hd1, hcardN, hcomm, hexp⟩ := exists_minimalNormal_elemAbelian G
      have : N.Normal := hN_norm
      have hcardQ_lt : Nat.card (G ⧸ N) < n :=
        hn ▸ card_quotient_lt_of_card_prime_pow N hp hd1 hcardN
      let qHom := QuotientGroup.mk' N
      have hHbar : IsHallSubgroup π (H.map qHom) := isHallSubgroup_map_mk hH
      have hKbar : IsPiNat π (Nat.card (K.map qHom)) := by
        let f := qHom.domRestrict K
        have hrange : f.range = K.map qHom := MonoidHom.domRestrict_range _ _
        refine hK.of_dvd ?_
        rw [← hrange, ← Subgroup.index_ker]
        exact Subgroup.index_dvd_card f.ker
      obtain ⟨gbar, hgbar⟩ := ih (Nat.card (G ⧸ N)) hcardQ_lt (G ⧸ N) rfl hHbar hKbar
      obtain ⟨g₀, rfl⟩ := QuotientGroup.mk'_surjective N gbar
      let K' := K.map (MulAut.conj g₀).toMonoidHom
      have hK'_le : K' ≤ H ⊔ N := by
        rintro _ ⟨k, hk, rfl⟩
        change g₀ * k * g₀⁻¹ ∈ H ⊔ N
        have hmem : qHom (g₀ * k * g₀⁻¹) ∈ H.map qHom := by
          simpa only [map_mul, map_inv] using hgbar (qHom k) ⟨k, hk, rfl⟩
        obtain ⟨h, hh, hqh⟩ := hmem
        have hn_mem : h⁻¹ * (g₀ * k * g₀⁻¹) ∈ N :=
          (mem_normal_iff_mk'_eq_one N _).mpr (by rw [map_mul, map_inv, hqh, inv_mul_cancel])
        rw [← mul_inv_cancel_left h (g₀ * k * g₀⁻¹)]
        exact Subgroup.mul_mem_sup hh hn_mem
      cases hπp : π p
      · let L := K' ⊔ N
        have hK'_card : Nat.card K' = Nat.card K :=
          (Nat.card_congr (K.equivMapOfInjective _ (MulAut.conj g₀).injective).toEquiv).symm
        have hp_not_K : ¬ p ∣ Nat.card K' := by
          rw [hK'_card]
          intro hpd
          have ht := hK p hp hpd
          rw [hπp] at ht
          exact Bool.false_ne_true ht
        have hp_not_H : ¬ p ∣ Nat.card H := by
          intro hpd
          have ht := hH.left p hp hpd
          rw [hπp] at ht
          exact Bool.false_ne_true ht
        have hDK' : Disjoint K' N := Subgroup.disjoint_of_coprime_natCard
          (hcardN ▸ hp.coprime_pow_of_not_dvd (m := d) hp_not_K)
        have hDH : Disjoint H N := Subgroup.disjoint_of_coprime_natCard
          (hcardN ▸ hp.coprime_pow_of_not_dvd (m := d) hp_not_H)
        let NL := N.subgroupOf L
        let K'L := K'.subgroupOf L
        let HL := H.subgroupOf L
        have : NL.Normal := Subgroup.normal_subgroupOf
        have hDK'L : Disjoint K'L NL := Subgroup.disjoint_def.mpr fun {x} hxK hxN =>
          Subtype.ext (Subgroup.disjoint_def.mp hDK' hxK hxN)
        have hDHL : Disjoint HL NL := Subgroup.disjoint_def.mpr fun {x} hxH hxN =>
          Subtype.ext (Subgroup.disjoint_def.mp hDH hxH hxN)
        have hSK'L : K'L ⊔ NL = ⊤ := eq_top_iff.mpr fun x _ => by
          obtain ⟨u, hu, v, hv, huv⟩ := exists_mul_of_sup_normal K' N x.property
          exact (Subtype.ext huv : (⟨u, Subgroup.mem_sup_left hu⟩ : L) *
            ⟨v, Subgroup.mem_sup_right hv⟩ = x) ▸ Subgroup.mul_mem_sup hu hv
        have hSHL : HL ⊔ NL = ⊤ := eq_top_iff.mpr fun x _ => by
          obtain ⟨h, hh, v, hv, hhv⟩ :=
            exists_mul_of_sup_normal H N (sup_le hK'_le le_sup_right x.property)
          have hvL : v ∈ L := Subgroup.mem_sup_right hv
          have hhL : h ∈ L :=
            (by rw [← hhv, mul_assoc, mul_inv_cancel, mul_one] : x.val * v⁻¹ = h) ▸
              L.mul_mem x.property (L.inv_mem hvL)
          exact (Subtype.ext hhv : (⟨h, hhL⟩ : L) * ⟨v, hvL⟩ = x) ▸ Subgroup.mul_mem_sup hh hv
        have hNL_ind : NL.index = Nat.card K' := by
          have hcardK'L : Nat.card K'L = Nat.card K' :=
            Nat.card_congr (Subgroup.subgroupOfEquivOfLe (le_sup_left : K' ≤ L)).toEquiv
          exact (Subgroup.index_eq_card NL).trans
            ((Nat.card_congr
              (Equiv.ofBijective _ (bijective_mk'_comp_subtype hDK'L hSK'L)).symm).trans hcardK'L)
        have hcopL : Nat.Coprime p NL.index := hNL_ind ▸ hp.coprime_iff_not_dvd.mpr hp_not_K
        obtain ⟨a, _, ha_eq⟩ :=
          conj_complement_of_normal_elemAbelian (G := L) (N := NL) hp
            (fun x hx y hy => Subtype.ext (hcomm x.val hx y.val hy))
            (fun x hx => Subtype.ext (hexp x.val hx)) hcopL hDK'L hSK'L hDHL hSHL
        refine ⟨a.val * g₀, fun k hk => ?_⟩
        have hk' : g₀ * k * g₀⁻¹ ∈ K' := ⟨k, hk, rfl⟩
        have himg : MulAut.conj a ⟨g₀ * k * g₀⁻¹, Subgroup.mem_sup_left hk'⟩ ∈ HL :=
          ha_eq ▸ ⟨_, hk', rfl⟩
        simpa only [HL, Subgroup.mem_subgroupOf, MulAut.conj_apply, Subgroup.coe_mul,
          Subgroup.coe_inv, mul_inv_rev, mul_assoc] using himg
      · have hK'_le_H : K' ≤ H :=
          hK'_le.trans (sup_le le_rfl (le_of_isHallSubgroup_of_card_prime_pow hp hcardN hπp hH))
        exact ⟨g₀, fun k hk => hK'_le_H ⟨k, hk, rfl⟩⟩

/-- P. Hall's conjugacy theorem (1928): any two Hall `π`-subgroups of a finite solvable group `G`
are conjugate in `G`. -/
theorem isHallSubgroup_conjugate {G : Type*} [Group G] [Finite G] [Group.IsSolvable G]
    {π : ℕ → Bool} {H₁ H₂ : Subgroup G}
    (h₁ : IsHallSubgroup π H₁) (h₂ : IsHallSubgroup π H₂) :
    ∃ g : G, H₂ = H₁.map (MulAut.conj g).toMonoidHom := by
  obtain ⟨g, hg⟩ := hall_domination_aux (Nat.card G) G rfl h₂ h₁.left
  obtain ⟨g', hg'⟩ := hall_domination_aux (Nat.card G) G rfl h₁ h₂.left
  let H₁' := H₁.map (MulAut.conj g).toMonoidHom
  let H₂' := H₂.map (MulAut.conj g').toMonoidHom
  have hle₁ : H₁' ≤ H₂ := by rintro _ ⟨x, hx, rfl⟩; exact hg x hx
  have hle₂ : H₂' ≤ H₁ := by rintro _ ⟨x, hx, rfl⟩; exact hg' x hx
  have hc₁ : Nat.card H₁' = Nat.card H₁ :=
    (Nat.card_congr (H₁.equivMapOfInjective _ (MulAut.conj g).injective).toEquiv).symm
  have hc₂ : Nat.card H₂' = Nat.card H₂ :=
    (Nat.card_congr (H₂.equivMapOfInjective _ (MulAut.conj g').injective).toEquiv).symm
  have hle_c₂ : Nat.card H₂ ≤ Nat.card H₁ := hc₂ ▸ Subgroup.card_le_of_le hle₂
  refine ⟨g, (Subgroup.eq_of_le_of_card_ge hle₁ ?_).symm⟩
  rw [hc₁]
  exact hle_c₂

/-- P. Hall's domination theorem (1928): if `H` is a Hall `π`-subgroup and `K` is any `π`-subgroup
of a finite solvable group `G`, then some conjugate `g K g⁻¹` lies inside `H`. -/
theorem exists_conj_le_isHallSubgroup {G : Type*} [Group G] [Finite G] [Group.IsSolvable G]
    {π : ℕ → Bool} {H K : Subgroup G}
    (hH : IsHallSubgroup π H) (hK : IsPiNat π (Nat.card K)) :
    ∃ g : G, ∀ k ∈ K, g * k * g⁻¹ ∈ H :=
  hall_domination_aux (Nat.card G) G rfl hH hK

private theorem not_exists_subgroup_alt5_index_le_four
    (H : Subgroup (alternatingGroup (Fin 5))) (hgt : 1 < H.index) (hle : H.index ≤ 4) : False := by
  let A5 := alternatingGroup (Fin 5)
  have hcard5 : 5 ≤ Nat.card (Fin 5) := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin, le_rfl]
  have : IsSimpleGroup A5 := alternatingGroup.isSimpleGroup hcard5
  have hcardA5 : Nat.card A5 = 60 := by
    rw [Nat.card_eq_fintype_card, card_alternatingGroup]
    decide
  let φ := MulAction.toPermHom A5 (A5 ⧸ H)
  have hker_le : φ.ker ≤ H := by
    intro g hg
    have hfix : g • ((1 : A5) : A5 ⧸ H) = ((1 : A5) : A5 ⧸ H) :=
      Equiv.Perm.ext_iff.mp hg ((1 : A5) : A5 ⧸ H)
    have hmk : ((g * 1 : A5) : A5 ⧸ H) = ((1 : A5) : A5 ⧸ H) := hfix
    rw [mul_one, QuotientGroup.mk_eq_one_iff] at hmk
    exact hmk
  have hker_ne_top : φ.ker ≠ ⊤ := by
    intro htop
    have hH_top : H = ⊤ := top_unique (htop ▸ hker_le)
    rw [hH_top, Subgroup.index_top] at hgt
    omega
  have hker_bot : φ.ker = ⊥ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal φ.ker).resolve_right hker_ne_top
  have hinj : Function.Injective φ := fun x y hxy =>
    mul_inv_eq_one.mp (Subgroup.mem_bot.mp (hker_bot ▸
      show x * y⁻¹ ∈ φ.ker by rw [MonoidHom.mem_ker, map_mul, map_inv, hxy, mul_inv_cancel]))
  let : Fintype (A5 ⧸ H) := Fintype.ofFinite (A5 ⧸ H)
  let : DecidableEq (A5 ⧸ H) := Classical.decEq (A5 ⧸ H)
  have hle_perm : Nat.card A5 ≤ Nat.card (Equiv.Perm (A5 ⧸ H)) :=
    Nat.card_le_card_of_injective φ hinj
  have hcard_perm : Nat.card (Equiv.Perm (A5 ⧸ H)) = H.index.factorial := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, ← Nat.card_eq_fintype_card,
      ← Subgroup.index_eq_card]
  have hfac : H.index.factorial ≤ 24 := by
    calc
      H.index.factorial ≤ (4 : ℕ).factorial := Nat.factorial_le hle
      _ = 24 := by decide
  rw [hcardA5, hcard_perm] at hle_perm
  omega

private theorem not_isHallSubgroup_alt5_of_index_dvd
    {π : ℕ → Bool} {H : Subgroup (alternatingGroup (Fin 5))}
    (hH : IsHallSubgroup π H) (hcard60 : Nat.card (alternatingGroup (Fin 5)) = 60)
    {d : ℕ} (hd_gt : 1 < d) (hd_le : d ≤ 4) (hd_dvd : d ∣ 60)
    (hcop : Nat.Coprime d (Nat.card H))
    (hprime : ∀ p : ℕ, p.Prime → p ∣ 60 / d → π p = true) : False := by
  have hmul : Nat.card H * H.index = 60 := hcard60 ▸ Subgroup.card_mul_index H
  have hd_ind : d ∣ H.index := hcop.dvd_of_dvd_mul_left (hmul ▸ hd_dvd)
  rcases hd_ind with ⟨k, hk⟩
  have hk_dvd : k ∣ 60 / d := ⟨Nat.card H, by
    have hd0 : 0 < d := by omega
    have hdm : d * (k * Nat.card H) = d * (60 / d) := by
      calc
        d * (k * Nat.card H) = Nat.card H * (d * k) := by ring
        _ = 60 := by rw [← hk]; exact hmul
        _ = d * (60 / d) := (Nat.mul_div_cancel' hd_dvd).symm
    exact (Nat.eq_of_mul_eq_mul_left hd0 hdm).symm⟩
  have hk1 : k = 1 := by
    by_contra hne
    have hp : k.minFac.Prime := Nat.minFac_prime hne
    have hpk : k.minFac ∣ k := Nat.minFac_dvd k
    have h1 : π k.minFac = true := hprime k.minFac hp (hpk.trans hk_dvd)
    have h2 := hH.right k.minFac hp (hpk.trans ⟨d, by rw [hk, mul_comm]⟩)
    dsimp only at h2
    rw [h1] at h2
    exact Bool.false_ne_true h2
  rw [hk1, mul_one] at hk
  exact not_exists_subgroup_alt5_index_le_four H (hk ▸ hd_gt) (hk ▸ hd_le)

/-- Non-solvable sharpness in `alternatingGroup (Fin 5)` (`|A₅| = 60`): `A₅` has no Hall `{3, 5}`-
subgroup (order `15`) and no Hall `{2, 5}`-subgroup (order `20`), whereas it contains a Hall
`{2, 3}`-subgroup of order `12`. -/
theorem alternatingGroup_fin5_hall_failure_and_witness :
    (¬ ∃ H : Subgroup (alternatingGroup (Fin 5)),
        IsHallSubgroup (fun p => p == 3 || p == 5) H) ∧
    (¬ ∃ H : Subgroup (alternatingGroup (Fin 5)),
        IsHallSubgroup (fun p => p == 2 || p == 5) H) ∧
    (∃ H : Subgroup (alternatingGroup (Fin 5)),
        IsHallSubgroup (fun p => p == 2 || p == 3) H ∧ Nat.card H = 12) := by
  have hcard60 : Nat.card (alternatingGroup (Fin 5)) = 60 := by
    rw [Nat.card_eq_fintype_card, card_alternatingGroup]
    decide
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨H, hH⟩
    have h2_not_card : ¬ 2 ∣ Nat.card H := fun hd =>
      Bool.false_ne_true (hH.left 2 Nat.prime_two hd)
    have hcop : Nat.Coprime 4 (Nat.card H) :=
      (Nat.prime_two.coprime_pow_of_not_dvd (m := 2) h2_not_card).symm
    refine not_isHallSubgroup_alt5_of_index_dvd hH hcard60 (d := 4)
      (by decide) (by decide) (by decide) hcop fun p hp hd => ?_
    change p ∣ 3 * 5 at hd
    rcases hp.dvd_mul.mp hd with h3 | h5
    · rw [(Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h3]; decide
    · rw [(Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h5]; decide
  · rintro ⟨H, hH⟩
    have h3_not_card : ¬ 3 ∣ Nat.card H := fun hd =>
      Bool.false_ne_true (hH.left 3 (by decide) hd)
    have hcop : Nat.Coprime 3 (Nat.card H) :=
      ((by decide : Nat.Prime 3).coprime_iff_not_dvd).mpr h3_not_card
    refine not_isHallSubgroup_alt5_of_index_dvd hH hcard60 (d := 3)
      (by decide) (by decide) (by decide) hcop fun p hp hd => ?_
    change p ∣ 2 ^ 2 * 5 at hd
    rcases hp.dvd_mul.mp hd with h4 | h5
    · rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h4)]; decide
    · rw [(Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h5]; decide
  · let A5 := alternatingGroup (Fin 5)
    let H := MulAction.stabilizer A5 (4 : Fin 5)
    have htrans : ∀ i : Fin 5, ∃ g : A5, g.val 4 = i := by decide
    have horb : MulAction.orbit A5 (4 : Fin 5) = Set.univ :=
      Set.eq_univ_of_forall fun i => by
        obtain ⟨g, hg⟩ := htrans i
        exact ⟨g, hg⟩
    have hind5 : H.index = 5 := by
      rw [Subgroup.index_eq_card,
        ← Nat.card_congr (MulAction.orbitEquivQuotientStabilizer A5 (4 : Fin 5)), horb]
      simp only [Nat.card_eq_fintype_card, Fintype.card_setUniv, Fintype.card_fin]
    have hcard12 : Nat.card H = 12 := by
      have hm := Subgroup.card_mul_index H
      rw [hcard60, hind5] at hm
      omega
    refine ⟨H, ⟨?_, ?_⟩, hcard12⟩
    · rw [hcard12]
      intro p hp hd
      have hle : p ≤ 12 := Nat.le_of_dvd (by decide) hd
      have hp_dec : decide p.Prime = true := decide_eq_true hp
      have hd_dec : decide (p ∣ 12) = true := decide_eq_true hd
      interval_cases p <;> revert hp_dec hd_dec <;> decide
    · rw [hind5]
      intro p hp hd
      have hp5 : p = 5 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hd
      rw [hp5]
      decide

/-! ### 2. Finite-field `Z(SL₂(F))` and `PSL₂(F)` cardinalities and 5-way dichotomy -/

private theorem mem_center_sl2_iff {F : Type u} [Field F]
    (g : Matrix.SpecialLinearGroup (Fin 2) F) :
    g ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F) ↔ g.val = 1 ∨ g.val = -1 := by
  rw [Matrix.SpecialLinearGroup.mem_center_iff, Fintype.card_fin]
  constructor
  · rintro ⟨r, hr2, hsc⟩
    rcases sq_eq_one_iff.mp hr2 with rfl | rfl
    · exact Or.inl (by rw [← hsc, map_one])
    · exact Or.inr (by rw [← hsc, map_neg, map_one])
  · rintro (h1 | hm1)
    · exact ⟨1, one_pow 2, by rw [map_one, h1]⟩
    · exact ⟨-1, by ring, by rw [map_neg, map_one, hm1]⟩

private theorem card_sl2_finite_field (F : Type u) [Field F] [Fintype F] :
    Nat.card (Matrix.SpecialLinearGroup (Fin 2) F) =
      Fintype.card F * (Fintype.card F ^ 2 - 1) := by
  rw [Matrix.card_SL_field (𝔽 := F) 2, Fin.prod_univ_two, Fin.val_zero, Fin.val_one, pow_zero,
    pow_one]
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  obtain ⟨m, hm⟩ : ∃ m : ℕ, q = m + 2 := ⟨q - 2, (Nat.sub_add_cancel hq).symm⟩
  rw [hm]
  have hsub1 : m + 2 - 1 = m + 1 := by omega
  have hsub2 : (m + 2) ^ 2 - (m + 2) = (m + 1) * (m + 2) := Nat.sub_eq_of_eq_add (by ring)
  rw [hsub1, hsub2, show ((m + 2) ^ 2 - 1) * ((m + 1) * (m + 2)) =
    (m + 1) * ((m + 2) * ((m + 2) ^ 2 - 1)) by ring]
  exact Nat.mul_div_cancel_left _ (Nat.succ_pos m)

/-- Exact cardinalities of `Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F)` and
`Matrix.ProjectiveSpecialLinearGroup (Fin 2) F` over every finite field `F` of cardinality
`q = Fintype.card F` (`1` and `q * (q ^ 2 - 1)` when `ringChar F = 2`, vs. `2` and
`q * (q ^ 2 - 1) / 2` when `ringChar F ≠ 2`). -/
theorem card_center_sl2_and_psl2 (F : Type u) [Field F] [Fintype F] :
    let q := Fintype.card F
    Nat.card (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F)) =
      (if ringChar F = 2 then 1 else 2) ∧
    Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) =
      if ringChar F = 2 then q * (q ^ 2 - 1) else q * (q ^ 2 - 1) / 2 := by
  let : DecidableEq F := Classical.decEq F
  let q := Fintype.card F
  have hcard_sl2 : Nat.card (Matrix.SpecialLinearGroup (Fin 2) F) = q * (q ^ 2 - 1) :=
    card_sl2_finite_field F
  have hcast2 : ((2 : ℕ) : F) = 1 + 1 := by
    change ((1 + 1 : ℕ) : F) = 1 + 1
    rw [Nat.cast_add, Nat.cast_one]
  have hchar2_iff : (1 : F) = -1 ↔ ringChar F = 2 := by
    constructor
    · intro h1
      have h20 : ((2 : ℕ) : F) = 0 := by
        rw [hcast2]
        calc
          (1 : F) + 1 = -1 + 1 := by rw [← h1]
          _ = 0 := neg_add_cancel 1
      have hdvd : ringChar F ∣ 2 := (ringChar.spec F 2).mp h20
      rcases CharP.char_is_prime_or_zero F (ringChar F) with hp | hz
      · exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd
      · rw [hz, zero_dvd_iff] at hdvd
        omega
    · intro hc2
      have h20 : (1 : F) + 1 = 0 := hcast2 ▸ (ringChar.spec F 2).mpr (hc2 ▸ dvd_rfl)
      exact eq_neg_iff_add_eq_zero.mpr h20
  let negOneSL : Matrix.SpecialLinearGroup (Fin 2) F :=
    ⟨-1, by simp only [Matrix.det_fin_two, Matrix.neg_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), neg_zero, mul_zero, sub_zero,
      neg_mul_neg, one_mul]⟩
  have hcard_Z : Nat.card (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F)) =
      if ringChar F = 2 then 1 else 2 := by
    by_cases hc2 : ringChar F = 2
    · simp only [hc2, ↓reduceIte]
      have h1m1 : (1 : Matrix (Fin 2) (Fin 2) F) = -1 := by
        ext i j
        fin_cases i <;> fin_cases j
        · exact hchar2_iff.mpr hc2
        · change (1 : Matrix (Fin 2) (Fin 2) F) 0 1 = (-1 : Matrix (Fin 2) (Fin 2) F) 0 1
          simp only [Matrix.neg_apply, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), neg_zero]
        · change (1 : Matrix (Fin 2) (Fin 2) F) 1 0 = (-1 : Matrix (Fin 2) (Fin 2) F) 1 0
          simp only [Matrix.neg_apply, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), neg_zero]
        · exact hchar2_iff.mpr hc2
      have : Subsingleton (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F)) := ⟨fun a b => by
        have ha : a.val = 1 := by
          rcases (mem_center_sl2_iff a.val).mp a.property with h | h
          · exact Subtype.ext h
          · exact Subtype.ext (h.trans h1m1.symm)
        have hb : b.val = 1 := by
          rcases (mem_center_sl2_iff b.val).mp b.property with h | h
          · exact Subtype.ext h
          · exact Subtype.ext (h.trans h1m1.symm)
        exact Subtype.ext (ha.trans hb.symm)⟩
      exact Nat.card_unique
    · simp only [hc2, ↓reduceIte]
      have hne1 : (1 : F) ≠ -1 := mt hchar2_iff.mp hc2
      have hneSL : (1 : Matrix.SpecialLinearGroup (Fin 2) F) ≠ negOneSL := fun heq =>
        hne1 (congrFun (congrFun (congrArg Subtype.val heq) 0) 0)
      let eZ : Bool ≃ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F) :=
        { toFun := fun b =>
            if b then ⟨negOneSL, (mem_center_sl2_iff negOneSL).mpr (Or.inr rfl)⟩
            else ⟨1, (mem_center_sl2_iff 1).mpr (Or.inl rfl)⟩
          invFun := fun z => decide (z.val = negOneSL)
          left_inv := fun b => by
            cases b
            · simp only [Bool.false_eq_true, ↓reduceIte, hneSL, decide_false]
            · simp only [↓reduceIte, decide_true]
          right_inv := fun z => by
            rcases (mem_center_sl2_iff z.val).mp z.property with h | h
            · have hz1 : z.val = 1 := Subtype.ext h
              simp only [hz1, hneSL, decide_false, Bool.false_eq_true, ↓reduceIte]
              exact Subtype.ext hz1.symm
            · have hzm1 : z.val = negOneSL := Subtype.ext h
              simp only [hzm1, decide_true, ↓reduceIte]
              exact Subtype.ext hzm1.symm }
      rw [← Nat.card_congr eZ, Nat.card_eq_fintype_card, Fintype.card_bool]
  have hcard_psl2 : Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) =
      if ringChar F = 2 then q * (q ^ 2 - 1) else q * (q ^ 2 - 1) / 2 := by
    have hm := Subgroup.card_mul_index (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F))
    rw [Subgroup.index_eq_card, hcard_sl2, hcard_Z] at hm
    change (if ringChar F = 2 then 1 else 2) *
      Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) = q * (q ^ 2 - 1) at hm
    by_cases hc2 : ringChar F = 2
    · simp only [hc2, ↓reduceIte, one_mul] at hm ⊢
      exact hm
    · simp only [hc2, ↓reduceIte] at hm ⊢
      rw [← hm, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  exact ⟨hcard_Z, hcard_psl2⟩

/-- `PSL₂(F)` is non-abelian over every field `F`: a non-trivial transvection fixes `[e₀]` but
cannot fix every point of `ℙ¹(F)`. -/
private theorem psl2_not_isMulCommutative (F : Type u) [Field F] :
    ¬ IsMulCommutative (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) := fun hcomm => by
  let h01 : (0 : Fin 2) ≠ 1 := by decide
  let g : Matrix.SpecialLinearGroup (Fin 2) F := Matrix.SpecialLinearGroup.transvection h01 1
  let qbar : Matrix.ProjectiveSpecialLinearGroup (Fin 2) F := QuotientGroup.mk g
  have hq_ne : qbar ≠ 1 := fun h =>
    one_ne_zero (α := F)
      ((Matrix.SpecialLinearGroup.transvection_mem_center_iff h01 (1 : F)).mp
        ((QuotientGroup.eq_one_iff g).mp h))
  let v₀ : Fin 2 → F := Pi.single 0 1
  let p₀ : Projectivization F (Fin 2 → F) :=
    Projectivization.mk F v₀ (Pi.single_ne_zero_iff.mpr one_ne_zero)
  have hg_v₀ : g • v₀ = v₀ :=
    Matrix.SpecialLinearGroup.lineStab_fix_of_span v₀ g (SL2Gen.transvection_mem_lineStab h01 1)
  have hq_p₀ : qbar • p₀ = p₀ := by
    change g • p₀ = p₀
    rw [Projectivization.smul_mk, Projectivization.mk_eq_mk_iff]
    exact ⟨1, by simpa only [one_smul] using hg_v₀.symm⟩
  refine hq_ne (eq_of_smul_eq_smul (α := Projectivization F (Fin 2 → F)) fun x => ?_)
  obtain ⟨k, rfl⟩ := MulAction.exists_smul_eq (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) p₀ x
  rw [← mul_smul, hcomm.is_comm.comm qbar k, mul_smul, hq_p₀, one_smul]

/-- Complete 5-way finite-field simplicity, solvability, and perfectness dichotomy for
`Matrix.ProjectiveSpecialLinearGroup (Fin 2) F` and `Matrix.SpecialLinearGroup (Fin 2) F` across
every finite field `F`. -/
theorem psl2_and_sl2_finite_field_dichotomy (F : Type u) [Field F] [Fintype F] :
    (IsSimpleGroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) ↔ 4 ≤ Fintype.card F) ∧
    (Group.IsSolvable (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) ↔ Fintype.card F ≤ 3) ∧
    (Group.IsSolvable (Matrix.SpecialLinearGroup (Fin 2) F) ↔ Fintype.card F ≤ 3) ∧
    (commutator (Matrix.SpecialLinearGroup (Fin 2) F) = ⊤ ↔ 4 ≤ Fintype.card F) ∧
    (commutator (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) = ⊤ ↔ 4 ≤ Fintype.card F) := by
  let : DecidableEq F := Classical.decEq F
  have hex_ge4 : 4 ≤ Fintype.card F → ∃ a : F, a ≠ 0 ∧ a ^ 2 ≠ 1 := fun h4 => by
    let S : Finset F := {0, 1, -1}
    have hS_le : S.card ≤ 3 :=
      (Finset.card_insert_le _ _).trans <|
        Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp))
    have hnot_sub : ¬ (Finset.univ : Finset F) ⊆ S := fun hsub =>
      not_lt.mpr ((Finset.card_le_card hsub).trans hS_le) (by rw [Finset.card_univ]; exact h4)
    obtain ⟨a, _, haS⟩ := Finset.not_subset.mp hnot_sub
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at haS
    exact ⟨a, haS.left, fun h => (sq_eq_one_iff.mp h).elim haS.right.left haS.right.right⟩
  have hsolv_le3 : Fintype.card F ≤ 3 →
      Group.IsSolvable (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) := fun h3 => by
    have hcard_P1 : Nat.card (Projectivization F (Fin 2 → F)) ≤ 4 := by
      rw [Projectivization.card_of_finrank_two F (Fin 2 → F)
        (by rw [Module.finrank_fin_fun]), Nat.card_eq_fintype_card]
      omega
    have : Group.IsSolvable (Equiv.Perm (Projectivization F (Fin 2 → F))) :=
      Equiv.Perm.isSolvable hcard_P1
    exact Group.isSolvable_of_isSolvable_injective
      (f := Projectivization.PSLAction.toPermHom (K := F) (ι := Fin 2))
      (Matrix.ProjectiveSpecialLinearGroup.toPermHom_injective (K := F) (ι := Fin 2))
  have hsolv_sl2_iff :
      Group.IsSolvable (Matrix.SpecialLinearGroup (Fin 2) F) ↔
      Group.IsSolvable (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) := by
    rw [Group.isSolvable_iff_subgroup_quotient
      (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F))]
    exact ⟨And.right, fun h => ⟨inferInstance, h⟩⟩
  have : Nontrivial (Matrix.SpecialLinearGroup (Fin 2) F) :=
    (QuotientGroup.mk'_surjective
      (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F))).nontrivial
  have hpsl2_perf :
      commutator (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) = ⊤ ↔ 4 ≤ Fintype.card F := by
    refine ⟨fun hperf => ?_, fun h4 => SL2Simple.PSL_commutator_eq_top (hex_ge4 h4)⟩
    by_contra hnot4
    have : Group.IsSolvable (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) :=
      hsolv_le3 (by omega)
    exact (Group.IsSolvable.commutator_lt_top_of_nontrivial
      (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F)).ne hperf
  have hsl2_perf :
      commutator (Matrix.SpecialLinearGroup (Fin 2) F) = ⊤ ↔ 4 ≤ Fintype.card F := by
    refine ⟨fun hperf => ?_, fun h4 => ?_⟩
    · by_contra hnot4
      have : Group.IsSolvable (Matrix.SpecialLinearGroup (Fin 2) F) :=
        hsolv_sl2_iff.mpr (hsolv_le3 (by omega))
      exact (Group.IsSolvable.commutator_lt_top_of_nontrivial
        (Matrix.SpecialLinearGroup (Fin 2) F)).ne hperf
    · obtain ⟨a, ha0, ha2⟩ := hex_ge4 h4
      rw [_root_.commutator_def]
      exact Matrix.SL2.commutator_eq_top ha0 ha2
  have hpsl2_solv :
      Group.IsSolvable (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) ↔ Fintype.card F ≤ 3 := by
    refine ⟨fun hsolv => ?_, hsolv_le3⟩
    by_contra hnot3
    exact (Group.IsSolvable.commutator_lt_top_of_nontrivial
      (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F)).ne (hpsl2_perf.mpr (by omega))
  have hpsl2_simp :
      IsSimpleGroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) ↔ 4 ≤ Fintype.card F := by
    refine ⟨fun hsimp => ?_, fun h4 =>
      Matrix.ProjectiveSpecialLinearGroup.rank_two_simple
        ((Nat.card_eq_fintype_card (α := F)).symm ▸ h4)⟩
    by_contra hnot4
    have : Group.IsSolvable (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) :=
      hsolv_le3 (by omega)
    have hlt := Group.IsSolvable.commutator_lt_top_of_nontrivial
      (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F)
    have hbot : commutator (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) = ⊥ :=
      (@IsSimpleGroup.eq_bot_or_eq_top_of_normal _ _ hsimp _ _).resolve_right hlt.ne
    exact psl2_not_isMulCommutative F ⟨⟨fun x y => commutatorElement_eq_one_iff_mul_comm.mp
      (Subgroup.mem_bot.mp (hbot ▸ Subgroup.commutator_mem_commutator
        (Subgroup.mem_top x) (Subgroup.mem_top y)))⟩⟩
  exact ⟨hpsl2_simp, hpsl2_solv, hsolv_sl2_iff.trans hpsl2_solv, hsl2_perf, hpsl2_perf⟩

end Cslib.GroupTheory.HallAndPSL2
