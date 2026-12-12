/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.KPlayerXOR.Basic
public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Commuting Embeddings and Free-Group Ordered Contradictions

This module defines commuting-operator embeddings (`Cslib.PCP.CommutingEmbedding`) and free-group
ordered contradictions (`Cslib.PCP.OrderedContradiction`) for generalized `k`-player XOR games over
`ZMod p`, and proves the algebraic passage from the absence of commuting embeddings to the existence
of a finite-length ordered contradiction via an induced monomial representation
([Braverman and Minzer, §2.2 Lemma 2.3][BravermanMinzer2026]).

## Main definitions

* `Cslib.PCP.CommutingEmbedding`: commuting-operator embedding of a generalized XOR game.
* `Cslib.PCP.OrderedContradiction`: free-group ordered contradiction of length `N`.

## Main results

* `Cslib.PCP.GeneralizedXORGame.exists_orderedContradiction_of_no_commutingEmbedding`: if `Φ`
  admits no commuting embedding over any complex vector space, then `Φ` admits an ordered
  contradiction of some length `N`.

## References

* [M. Braverman, D. Minzer, *Parallel Repetition for k-Player XOR Games*][BravermanMinzer2026]
-/

public section

namespace Cslib.PCP

open Finset

/-! ### Commuting embeddings and ordered contradictions -/

/-- A **commuting embedding** of a generalized XOR game `Φ` over `𝔽_p` in a complex vector space
`V` ([BravermanMinzer2026]): invertible linear operators `op i x` that commute across distinct
players and satisfy the game equations on a nonzero vector `state`. -/
structure CommutingEmbedding {p : ℕ} [NeZero p] {P : Type*} [Fintype P] {Q : P → Type*}
    (Φ : GeneralizedXORGame p P Q) (V : Type*) [AddCommGroup V] [Module ℂ V] where
  /-- Nonzero common eigenvector witnessing all game equations. -/
  state : V
  /-- The witness vector is nonzero. -/
  state_ne_zero : state ≠ 0
  /-- Invertible operator assigned by player `i` to question `x`. -/
  op : ∀ i : P, Q i → (V ≃ₗ[ℂ] V)
  /-- Operators of distinct players commute. -/
  commute : ∀ i j : P, i ≠ j → ∀ x y, Commute (op i x) (op j y)
  /-- On every challenge `(e, t)` in the support, the product of player operators acts as `ω^t`. -/
  eigen : ∀ q ∈ Φ.dist.support,
    (Finset.univ.noncommProd (fun i : P => op i (q.fst i))
      (fun i _ j _ hij => commute i j hij _ _)) state = ZMod.stdAddChar q.snd • state

/-- An **ordered contradiction** of length `N` for a generalized XOR game `Φ`
([BravermanMinzer2026]): `N` challenges from `supp(Φ)` and signs `sign : Fin N → Bool` (`true` for
`+1`, `false` for `-1`) such that the signed target sum is nonzero in `ZMod p` while each player's
free-group word reduces to `1`. -/
structure OrderedContradiction {p : ℕ} {P : Type*} {Q : P → Type*}
    (Φ : GeneralizedXORGame p P Q) (N : ℕ) where
  /-- The `N` challenges from the support of `Φ`. -/
  challenge : Fin N → (∀ i : P, Q i) × ZMod p
  /-- The `N` signs (`true` = `+1`, `false` = `-1`). -/
  sign : Fin N → Bool
  /-- Every challenge lies in the support of `Φ`. -/
  mem_support : ∀ r : Fin N, challenge r ∈ Φ.dist.support
  /-- The signed sum of target values is nonzero in `ZMod p`. -/
  target_ne_zero :
    (∑ r : Fin N, if sign r then (challenge r).snd else -(challenge r).snd) ≠ 0
  /-- For every player `i`, the word `∏_r e_{r, i}^{s_r}` equals `1` in `FreeGroup (Q i)`. -/
  word_eq_one : ∀ i : P,
    FreeGroup.mk (List.ofFn fun r : Fin N => ((challenge r).fst i, sign r)) = 1

namespace GeneralizedXORGame

/-! ### From no commuting embeddings to ordered contradictions -/

section NoCommutingToOrdered

universe u v

private theorem prod_freeGroup_invRev {α : Type*} (L : List (α × Bool)) :
    FreeGroup.mk (L.reverse.map fun p => (p.1, !p.2)) = (FreeGroup.mk L)⁻¹ := by
  have hinv : FreeGroup.invRev L = L.reverse.map fun p => (p.1, !p.2) := by
    simp only [FreeGroup.invRev, List.map_reverse]
  rw [← hinv]
  rfl

private def gameRelSubgroup {p : ℕ} {P : Type u} {Q : P → Type v}
    (Φ : GeneralizedXORGame p P Q) :
    Subgroup ((∀ i : P, FreeGroup (Q i)) × Multiplicative (ZMod p)) :=
  Subgroup.closure
    {g | ∃ q ∈ Φ.dist.support,
      g = (fun i => FreeGroup.of (q.fst i), Multiplicative.ofAdd q.snd)}

private theorem orderedContradiction_of_mem_gameRelSubgroup {p : ℕ} {P : Type u} {Q : P → Type v}
    (Φ : GeneralizedXORGame p P Q) {t₀ : ZMod p} (ht₀_ne : t₀ ≠ 0)
    (ht₀_mem : ((1 : ∀ i : P, FreeGroup (Q i)), Multiplicative.ofAdd t₀) ∈ gameRelSubgroup Φ) :
    ∃ N : ℕ, Nonempty (OrderedContradiction Φ N) := by
  have hword : ∀ g ∈ gameRelSubgroup Φ,
      ∃ L : List (((∀ i : P, Q i) × ZMod p) × Bool),
        (∀ a ∈ L, a.fst ∈ Φ.dist.support) ∧
        (∀ i : P, FreeGroup.mk (L.map fun a => (a.fst.fst i, a.snd)) = g.fst i) ∧
        (L.map fun a => if a.snd then a.fst.snd else -a.fst.snd).sum =
          Multiplicative.toAdd g.snd := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem g hgS =>
      rcases hgS with ⟨q, hq, rfl⟩
      refine ⟨[(q, true)], fun a ha => (List.mem_singleton.mp ha) ▸ hq,
        fun i => rfl, by simp⟩
    | one =>
      exact ⟨[], (fun _ h => by cases h), (fun _ => rfl), by simp⟩
    | mul x y _ _ ihx ihy =>
      obtain ⟨Lx, hx_supp, hx_w, hx_t⟩ := ihx
      obtain ⟨Ly, hy_supp, hy_w, hy_t⟩ := ihy
      refine ⟨Lx ++ Ly, fun a ha => (List.mem_append.mp ha).elim (hx_supp a) (hy_supp a),
        fun i => by rw [List.map_append, ← FreeGroup.mul_mk, hx_w i, hy_w i]; rfl, ?_⟩
      rw [List.map_append, List.sum_append, hx_t, hy_t]
      exact (toAdd_mul x.snd y.snd).symm
    | inv x _ ihx =>
      obtain ⟨Lx, hx_supp, hx_w, hx_t⟩ := ihx
      refine ⟨Lx.reverse.map fun a => (a.fst, !a.snd), ?_, ?_, ?_⟩
      · intro a ha
        rcases List.mem_map.mp ha with ⟨b, hb, rfl⟩
        exact hx_supp b (List.mem_reverse.mp hb)
      · intro i
        have hmap : ((Lx.reverse.map fun a => (a.fst, !a.snd)).map
            fun a => (a.fst.fst i, a.snd)) =
            (Lx.map fun a => (a.fst.fst i, a.snd)).reverse.map fun b => (b.1, !b.2) := by
          rw [List.map_map, List.map_reverse, List.map_reverse, List.map_map]; rfl
        rw [hmap, prod_freeGroup_invRev, hx_w i]
        rfl
      · have hsum_neg : ∀ l : List (((∀ i : P, Q i) × ZMod p) × Bool),
            ((l.reverse.map fun a => (a.fst, !a.snd)).map
              fun a => if a.snd then a.fst.snd else -a.fst.snd).sum =
            -(l.map fun a => if a.snd then a.fst.snd else -a.fst.snd).sum := by
          intro l
          induction l with
          | nil => simp
          | cons a l' ih =>
            simp only [List.reverse_cons, List.map_append, List.sum_append, List.map_cons,
              List.sum_cons, ih]
            cases a.snd <;> simp
        rw [hsum_neg, hx_t]
        exact (toAdd_inv x.snd).symm
  obtain ⟨L, hL_supp, hL_w, hL_t⟩ := hword _ ht₀_mem
  refine ⟨L.length, ⟨{
    challenge := fun r => (L.get r).fst
    sign := fun r => (L.get r).snd
    mem_support := fun r => hL_supp (L.get r) (List.get_mem L r)
    target_ne_zero := by
      have hsum : (∑ r : Fin L.length,
          if (L.get r).snd then (L.get r).fst.snd else -(L.get r).fst.snd) =
          (L.map fun a => if a.snd then a.fst.snd else -a.fst.snd).sum := by
        rw [← List.sum_ofFn, List.ofFn_eq_map]
        exact congrArg List.sum (List.ext_get (by simp) fun i _ _ => by simp)
      rw [hsum, hL_t, toAdd_ofAdd]
      exact ht₀_ne
    word_eq_one := fun i => by
      have hof : (List.ofFn fun r : Fin L.length => ((L.get r).fst.fst i, (L.get r).snd)) =
          L.map fun a => (a.fst.fst i, a.snd) :=
        List.ext_get (by simp) fun j _ _ => by simp
      rw [hof, hL_w i]
      rfl
  }⟩⟩

private theorem exists_induced_monomial_rep {p : ℕ} [NeZero p] {H : Type*} [Group H]
    (K_H : Subgroup H) (chi : K_H → ZMod p) (hchi_one : chi 1 = 0)
    (hchi_mul : ∀ k₁ k₂ : K_H, chi (k₁ * k₂) = chi k₁ + chi k₂) :
    ∃ ρ : H →* (((H ⧸ K_H) →₀ ℂ) ≃ₗ[ℂ] ((H ⧸ K_H) →₀ ℂ)),
      ∀ k : K_H, ρ k.val (Finsupp.single (QuotientGroup.mk (1 : H)) (1 : ℂ)) =
        ZMod.stdAddChar (chi k) • Finsupp.single (QuotientGroup.mk (1 : H)) (1 : ℂ) := by
  classical
  let Coset := H ⧸ K_H
  let c1 : Coset := QuotientGroup.mk (1 : H)
  let rep : Coset → H := fun q => if q = c1 then 1 else Quotient.out q
  have hrep_mk (q : Coset) : (QuotientGroup.mk (rep q) : Coset) = q := by
    dsimp only [rep]
    split_ifs with hq
    · exact hq.symm
    · exact Quotient.out_eq q
  have hcocycle_mem (h : H) (q : Coset) : (rep (h • q))⁻¹ * (h * rep q) ∈ K_H := by
    rw [← QuotientGroup.eq]
    have hmk : (QuotientGroup.mk (h * rep q) : Coset) = h • QuotientGroup.mk (rep q) := rfl
    rw [hrep_mk, hmk, hrep_mk]
  let cocycle (h : H) (q : Coset) : K_H := ⟨(rep (h • q))⁻¹ * (h * rep q), hcocycle_mem h q⟩
  have hcocycle_mul (h₁ h₂ : H) (q : Coset) :
      cocycle (h₁ * h₂) q = cocycle h₁ (h₂ • q) * cocycle h₂ q :=
    Subtype.ext (by
      change (rep ((h₁ * h₂) • q))⁻¹ * (h₁ * h₂ * rep q) =
        ((rep (h₁ • (h₂ • q)))⁻¹ * (h₁ * rep (h₂ • q))) * ((rep (h₂ • q))⁻¹ * (h₂ * rep q))
      rw [mul_smul]
      group)
  let V := Coset →₀ ℂ
  let ρLin (h : H) : V →ₗ[ℂ] V :=
    Finsupp.lsum ℂ fun q : Coset =>
      (Finsupp.lsingle (h • q)).comp (ZMod.stdAddChar (chi (cocycle h q)) • LinearMap.id)
  have hρLin_single (h : H) (q : Coset) (c : ℂ) :
      ρLin h (Finsupp.single q c) =
        Finsupp.single (h • q) (ZMod.stdAddChar (chi (cocycle h q)) * c) := by
    dsimp only [ρLin]
    rw [Finsupp.lsum_apply, Finsupp.sum_single_index (by simp)]
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul,
      Finsupp.lsingle_apply]
  have hρLin_one : ρLin 1 = LinearMap.id :=
    Finsupp.lhom_ext' fun q => LinearMap.ext fun c => by
      have hcoc1 : cocycle 1 q = 1 := Subtype.ext (by
        change (rep ((1 : H) • q))⁻¹ * (1 * rep q) = 1
        rw [one_smul, one_mul, inv_mul_cancel])
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, hρLin_single, one_smul,
        hcoc1, hchi_one, AddChar.map_zero_eq_one, one_mul, LinearMap.id_apply]
  have hρLin_mul (h₁ h₂ : H) : ρLin (h₁ * h₂) = (ρLin h₁).comp (ρLin h₂) :=
    Finsupp.lhom_ext' fun q => LinearMap.ext fun c => by
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, hρLin_single, mul_smul,
        hcocycle_mul, hchi_mul, AddChar.map_add_eq_mul, mul_assoc]
  refine ⟨{
    toFun := fun h => LinearEquiv.ofLinearMap (ρLin h) (ρLin h⁻¹)
      (by rw [← hρLin_mul, mul_inv_cancel, hρLin_one])
      (by rw [← hρLin_mul, inv_mul_cancel, hρLin_one])
    map_one' := LinearEquiv.ext fun v => by change ρLin 1 v = v; rw [hρLin_one, LinearMap.id_apply]
    map_mul' := fun h₁ h₂ => LinearEquiv.ext fun v => by
      change ρLin (h₁ * h₂) v = ρLin h₁ (ρLin h₂ v)
      rw [hρLin_mul, LinearMap.comp_apply] }, fun k => ?_⟩
  change ρLin k.val (Finsupp.single c1 1) = ZMod.stdAddChar (chi k) • Finsupp.single c1 1
  rw [hρLin_single, mul_one]
  have hsmul1 : k.val • c1 = c1 := by
    have hmk : k.val • c1 = QuotientGroup.mk (k.val * 1) := rfl
    rw [hmk, mul_one]
    exact QuotientGroup.eq.mpr (by simpa only [mul_one] using K_H.inv_mem k.property)
  have hcoc1 : cocycle k.val c1 = k :=
    Subtype.ext (by
      change (rep (k.val • c1))⁻¹ * (k.val * rep c1) = k.val
      rw [hsmul1, show rep c1 = 1 from by simp [rep], inv_one, one_mul, mul_one])
  rw [hsmul1, hcoc1, Finsupp.smul_single, smul_eq_mul, mul_one]

private theorem commutingEmbedding_of_trivial_kernel {p : ℕ} [Fact p.Prime]
    {P : Type u} [Fintype P] {Q : P → Type v} (Φ : GeneralizedXORGame p P Q)
    (hcontra : ∀ t : ZMod p, t ≠ 0 →
      ((1 : ∀ i : P, FreeGroup (Q i)), Multiplicative.ofAdd t) ∉ gameRelSubgroup Φ) :
    Nonempty (CommutingEmbedding Φ
      (((∀ i : P, FreeGroup (Q i)) ⧸
        (gameRelSubgroup Φ).map (MonoidHom.fst _ (Multiplicative (ZMod p)))) →₀ ℂ)) := by
  classical
  let H : Type (max u v) := ∀ i : P, FreeGroup (Q i)
  let K := gameRelSubgroup Φ
  let K_H : Subgroup H := K.map (MonoidHom.fst H (Multiplicative (ZMod p)))
  have hex_chi (k : K_H) : ∃ t : ZMod p, (k.val, Multiplicative.ofAdd t) ∈ K := by
    rcases Subgroup.mem_map.mp k.property with ⟨⟨h, m⟩, hmK, rfl⟩
    exact ⟨Multiplicative.toAdd m, by simpa only [ofAdd_toAdd] using hmK⟩
  let chi (k : K_H) : ZMod p := (hex_chi k).choose
  have hchi_mem (k : K_H) : (k.val, Multiplicative.ofAdd (chi k)) ∈ K := (hex_chi k).choose_spec
  have hchi_eq {k : K_H} {t : ZMod p} (ht : (k.val, Multiplicative.ofAdd t) ∈ K) : chi k = t := by
    have hmul : (k.val, Multiplicative.ofAdd (chi k))⁻¹ * (k.val, Multiplicative.ofAdd t) ∈ K :=
      K.mul_mem (K.inv_mem (hchi_mem k)) ht
    have heq : (k.val, Multiplicative.ofAdd (chi k))⁻¹ * (k.val, Multiplicative.ofAdd t) =
        ((1 : H), Multiplicative.ofAdd (t - chi k)) :=
      Prod.ext (inv_mul_cancel _) (by
        change (Multiplicative.ofAdd (chi k))⁻¹ * Multiplicative.ofAdd t = _
        rw [← ofAdd_neg, ← ofAdd_add, neg_add_eq_sub])
    rw [heq] at hmul
    exact (sub_eq_zero.mp (by_contra fun hne => hcontra _ hne hmul)).symm
  have hchi_one : chi 1 = 0 := hchi_eq K.one_mem
  have hchi_mul (k₁ k₂ : K_H) : chi (k₁ * k₂) = chi k₁ + chi k₂ :=
    hchi_eq (by
      have hm := K.mul_mem (hchi_mem k₁) (hchi_mem k₂)
      rwa [show (k₁.val, Multiplicative.ofAdd (chi k₁)) * (k₂.val, Multiplicative.ofAdd (chi k₂)) =
        ((k₁ * k₂).val, Multiplicative.ofAdd (chi k₁ + chi k₂)) from
        Prod.ext rfl (ofAdd_add _ _).symm] at hm)
  obtain ⟨ρ, hρ_eigen⟩ := exists_induced_monomial_rep K_H chi hchi_one hchi_mul
  have hcomm_embed (i j : P) (hij : i ≠ j) (x : Q i) (y : Q j) :
      Commute (Pi.mulSingle i (FreeGroup.of x) : H) (Pi.mulSingle j (FreeGroup.of y) : H) :=
    funext fun k => by
      by_cases hki : k = i
      · subst hki
        simp [Pi.mulSingle_eq_of_ne hij]
      · simp [Pi.mulSingle_eq_of_ne hki]
  refine ⟨{
    state := Finsupp.single (QuotientGroup.mk (1 : H)) (1 : ℂ)
    state_ne_zero := Finsupp.single_ne_zero.mpr one_ne_zero
    op := fun i x => ρ (Pi.mulSingle i (FreeGroup.of x))
    commute := fun i j hij x y => (hcomm_embed i j hij x y).map ρ
    eigen := fun q hq => by
      rw [← map_noncommProd Finset.univ (fun i => (Pi.mulSingle i (FreeGroup.of (q.fst i)) : H))
        (fun i _ j _ hij => hcomm_embed i j hij _ _) ρ,
        Finset.noncommProd_mulSingle (fun i => FreeGroup.of (q.fst i))]
      have hmemK : (fun i => FreeGroup.of (q.fst i), Multiplicative.ofAdd q.snd) ∈ K :=
        Subgroup.subset_closure ⟨q, hq, rfl⟩
      have hmemKH : (fun i => FreeGroup.of (q.fst i) : H) ∈ K_H :=
        Subgroup.mem_map.mpr ⟨_, hmemK, rfl⟩
      simpa only [hchi_eq (k := ⟨_, hmemKH⟩) hmemK] using hρ_eigen ⟨_, hmemKH⟩
  }⟩

/-- If a generalized XOR game `Φ` over `𝔽_p` admits no commuting embedding, then `Φ` admits an
ordered contradiction of some length `N : ℕ` ([BravermanMinzer2026]). -/
theorem exists_orderedContradiction_of_no_commutingEmbedding {p : ℕ} [Fact p.Prime]
    {P : Type u} [Fintype P] {Q : P → Type v}
    (Φ : GeneralizedXORGame p P Q)
    (hno : ∀ (V : Type (max u v)) [AddCommGroup V] [Module ℂ V],
      IsEmpty (CommutingEmbedding Φ V)) :
    ∃ N : ℕ, Nonempty (OrderedContradiction Φ N) := by
  by_cases hcontra : ∃ t : ZMod p, t ≠ 0 ∧
      ((1 : ∀ i : P, FreeGroup (Q i)), Multiplicative.ofAdd t) ∈ gameRelSubgroup Φ
  · obtain ⟨t₀, ht₀_ne, ht₀_mem⟩ := hcontra
    exact orderedContradiction_of_mem_gameRelSubgroup Φ ht₀_ne ht₀_mem
  · push Not at hcontra
    obtain ⟨E⟩ := commutingEmbedding_of_trivial_kernel Φ hcontra
    exact False.elim ((hno _).false E)

end NoCommutingToOrdered

end GeneralizedXORGame

end Cslib.PCP
