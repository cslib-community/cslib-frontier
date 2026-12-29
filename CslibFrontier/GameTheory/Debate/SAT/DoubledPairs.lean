/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.CardEmbedding
import CslibFrontier.Foundations.GroupTheory.Perm.Fixing
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
public import Mathlib.Data.Fintype.Prod

/-!
# Binomial moments of the number of doubled pairs

A matching pairs the three labelled stubs at each of N vertices on the left with the
stubs on the right. A vertex pair joined at least twice counts once, even for a triple
edge. The k-th binomial moment counts k-element subsets of these pairs in expectation.

For a triple edge there are three ways to mark two of its stubs. The paper corrects
this overcount by expanding an alternating sum. We bound the product directly by
subtracting the sum of the individual errors. This gives the same bounds as
[HeckettCostaWaldchen2026, Appendix A.5, Lemma A.2, p. 35].

## Main definitions

* `doubledPairs`
* `doubledMoment`

## Main results

* `doubledMoment_bounds`

## References

* [HeckettCostaWaldchen2026, A.5, Lemma A.2, p. 35]
-/

public section
namespace Cslib.GameTheory.Debate.SAT

open Finset
noncomputable section

variable {N : ℕ}

/-- Number of vertex pairs linked at least twice under a matching of the two sets of stubs. -/
@[expose] def doubledPairs (σ : Equiv.Perm (Fin N × Fin 3)) : ℕ :=
  #{p : Fin N × Fin N | 2 ≤ #{a : Fin 3 | (σ (p.1, a)).1 = p.2}}

/-- Mean number of k-element subsets of doubled pairs under a uniform stub matching. -/
@[expose] def doubledMoment (N k : ℕ) : ℚ :=
  (∑ σ : Equiv.Perm (Fin N × Fin 3), ((doubledPairs σ).choose k : ℚ)) /
    Nat.factorial (3 * N)

variable {k : ℕ}
private abbrev Deal (N : ℕ) := Equiv.Perm (Fin N × Fin 3)
private abbrev Mark := Fin 3 × Equiv.Perm (Fin 3)
private abbrev Index (k N : ℕ) := Fin k ↪ Fin N

private def pick (b : Bool) (a : Fin 3) : Finset (Fin 3) :=
  if b then univ else univ.erase a

private def fits (σ : Deal N) (x y : Fin N) (b : Bool) (m : Mark) : Prop :=
  ∀ a ∈ pick b m.1, σ (x, a) = (y, m.2 a)

private def hits (σ : Deal N) (x y : Fin N) : Finset (Fin 3) :=
  {a | (σ (x, a)).1 = y}

private def mult (σ : Deal N) (x y : Fin N) (b : Bool) : ℚ :=
  (#{d : Fin 3 | pick b d ⊆ hits σ x y} : ℚ)

private def twiceHit (σ : Deal N) (x y : Fin N) : ℚ :=
  if 2 ≤ #(hits σ x y) then 1 else 0

private theorem local_count (σ : Deal N) (x y : Fin N) :
    0 ≤ twiceHit σ x y ∧ 0 ≤ mult σ x y true ∧
      mult σ x y false = twiceHit σ x y + 2 / 3 * mult σ x y true := by
  unfold twiceHit mult
  generalize hits σ x y = A
  revert A
  decide +kernel

open Classical in
private theorem marks (σ : Deal N) (x y : Fin N) (b : Bool) :
    mult σ x y b = ∑ m : Mark, if fits σ x y b m then 1 else 0 := by
  unfold mult
  rw [Fintype.sum_prod_type, ← sum_boole]
  refine sum_congr rfl fun d _ => ?_
  let A := pick b d
  let f := fun a => (σ (x, a)).2
  by_cases h : A ⊆ hits σ x y
  · rw [ite_eq_left h]
    have hy (a) (ha : a ∈ A) : (σ (x, a)).1 = y := (mem_filter.mp (h ha)).2
    have hi : Set.InjOn f A := by
      intro a ha c hc he
      have he' : σ (x, a) = σ (x, c) := Prod.ext ((hy a ha).trans (hy c hc).symm) he
      exact (Prod.mk.inj (σ.injective he')).2
    have he : (univ.filter fun π : Equiv.Perm (Fin 3) => fits σ x y b (d, π)) =
        univ.filter (fun π : Equiv.Perm (Fin 3) => ∀ a ∈ A, π a = f a) := by
      ext π
      rw [mem_filter, mem_filter, and_iff_right (mem_univ _), and_iff_right (mem_univ _)]
      unfold fits
      exact ⟨fun h a ha => (congrArg Prod.snd (h a ha)).symm,
        fun h a ha => Prod.ext (hy a ha) (h a ha).symm⟩
    rw [sum_boole, he]
    have ht : #(univ.filter (fun π : Equiv.Perm (Fin 3) => ∀ a ∈ A, π a = f a)) =
        (Fintype.card (Fin 3) - #A).factorial := by
      refine Eq.trans ?_ (Equiv.Perm.card_filter_forall_eq_of_injOn A f hi)
      congr 2
    rw [ht]
    cases b <;> norm_num [A, pick, card_erase_of_mem, Nat.factorial]
  · rw [ite_eq_right h]
    symm
    apply sum_eq_zero
    intro π _
    refine ite_eq_right fun he => h ?_
    exact fun a ha => mem_filter.mpr ⟨mem_univ _, congrArg Prod.fst (he a ha)⟩

private def mass (σ : Deal N) (r c : Index k N) (B : Finset (Fin k)) : ℚ :=
  ∏ i, mult σ (r i) (c i) (decide (i ∈ B))

private def sites (B : Finset (Fin k)) (m : Fin k → Mark) : Finset (Fin k × Fin 3) :=
  {p | p.2 ∈ pick (decide (p.1 ∈ B)) (m p.1).1}

private theorem sites_card (B : Finset (Fin k)) (m : Fin k → Mark) :
    #(sites B m) = 2 * k + #B := by
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ => mem_univ _)]
  have he (i : Fin k) : #{p ∈ sites B m | p.1 = i} = 2 + if i ∈ B then 1 else 0 := by
    have h : {p ∈ sites B m | p.1 = i} = {i} ×ˢ pick (decide (i ∈ B)) (m i).1 := by
      ext ⟨j, a⟩
      by_cases hij : j = i
      · simp [sites, hij]
      · simp [sites, hij, Ne.symm hij]
    rw [h, card_product]
    by_cases hi : i ∈ B <;> simp [pick, hi, card_erase_of_mem]
  simp_rw [he]
  rw [sum_add_distrib, sum_boole]
  simp [mul_comm]

open Classical in
private theorem marked_count (r c : Index k N) (B : Finset (Fin k)) (m : Fin k → Mark) :
    (∑ σ : Deal N, ∏ i, (if fits σ (r i) (c i) (decide (i ∈ B)) (m i) then (1 : ℚ) else 0)) =
      Nat.factorial (3 * N - (2 * k + #B)) := by
  let L : ↥(sites B m) ↪ Fin N × Fin 3 := ⟨fun p => (r p.val.1, p.val.2), by
    rintro ⟨⟨i, a⟩,_⟩ ⟨⟨j, b⟩,_⟩ h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    obtain rfl := r.injective h₁
    cases h₂
    rfl⟩
  let R : ↥(sites B m) ↪ Fin N × Fin 3 := ⟨fun p => (c p.val.1, (m p.val.1).2 p.val.2), by
    rintro ⟨⟨i, a⟩,_⟩ ⟨⟨j, b⟩,_⟩ h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    obtain rfl := c.injective h₁
    obtain rfl := (m i).2.injective h₂
    rfl⟩
  simp_rw [prod_boole]
  let P := fun σ : Deal N => ∀ i ∈ univ, fits σ (r i) (c i) (decide (i ∈ B)) (m i)
  have he : (∑ σ : Deal N, if P σ then (1 : ℚ) else 0) = (#{σ | P σ} : ℚ) := sum_boole _ _
  refine Eq.trans (sum_congr rfl ?_) (he.trans ?_)
  · intro σ _
    unfold P
    congr 1
  have hc := Equiv.Perm.card_filter_forall_embedding_eq L R
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe,
    sites_card, mul_comm N] at hc
  rw [← hc]
  congr 2
  ext σ
  rw [mem_filter, mem_filter, and_iff_right (mem_univ _), and_iff_right (mem_univ _)]
  constructor
  · rintro h ⟨⟨i, a⟩,ha⟩
    exact h i (mem_univ _) a (mem_filter.mp ha).2
  · intro h i _ a ha
    exact h ⟨(i, a), mem_filter.mpr ⟨mem_univ _, ha⟩⟩

private theorem sum_mass (r c : Index k N) (B : Finset (Fin k)) :
    (∑ σ : Deal N, mass σ r c B) =
      (18 : ℚ)^k * Nat.factorial (3 * N - (2 * k + #B)) := by
  classical
  simp only [mass, marks, Fintype.prod_sum]
  rw [sum_comm]
  simp_rw [marked_count]
  norm_num [Fintype.card_fun, Mark, Fintype.card_prod, Fintype.card_perm, Nat.factorial]

private theorem prod_error {α : Type} [DecidableEq α]
    (x y z : α → ℚ) (hx : ∀ i, 0 ≤ x i) (hz : ∀ i, 0 ≤ z i)
    (hy : ∀ i, y i = x i + 2 / 3 * z i) (s : Finset α) :
    (∏ i ∈ s, x i) ≤ ∏ i ∈ s, y i ∧
      (∏ i ∈ s, y i) - 2 / 3 *
        (∑ i ∈ s, ∏ j ∈ s, if j = i then z j else y j) ≤ ∏ i ∈ s, x i := by
  have hle (i) : x i ≤ y i := by rw [hy]; linarith [hz i]
  have hnn (i) : 0 ≤ y i := (hx i).trans (hle i)
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hm : (∑ i ∈ insert a s, ∏ j ∈ insert a s, if j = i then z j else y j) =
        z a * (∏ j ∈ s, y j) + y a * (∑ i ∈ s, ∏ j ∈ s, if j = i then z j else y j) := by
      rw [sum_insert ha, prod_insert ha, ite_eq_left rfl, mul_sum]
      congr 1
      · congr 1
        exact prod_congr rfl fun j hj => ite_eq_right (ne_of_mem_of_not_mem hj ha)
      refine sum_congr rfl fun i hi => ?_
      rw [prod_insert ha, ite_eq_right (ne_of_mem_of_not_mem hi ha).symm]
    rw [hm, prod_insert ha, prod_insert ha]
    constructor
    · exact mul_le_mul (hle a) ih.1 (prod_nonneg fun i _ => hx i) (hnn a)
    have herr := mul_le_mul_of_nonneg_left ih.2 (hnn a)
    have hgap := mul_le_mul_of_nonneg_left ih.1 (hz a)
    rw [hy a] at herr ⊢
    linarith

private def event (σ : Deal N) (r c : Index k N) : ℚ :=
  ∏ i, twiceHit σ (r i) (c i)

private theorem pointwise (σ : Deal N) (r c : Index k N) :
    event σ r c ≤ mass σ r c ∅ ∧
      mass σ r c ∅ - 2 / 3 * (∑ i, mass σ r c {i}) ≤ event σ r c := by
  have h := prod_error (fun i => twiceHit σ (r i) (c i)) (fun i => mult σ (r i) (c i) false)
    (fun i => mult σ (r i) (c i) true) (fun i => (local_count σ _ _).1)
    (fun i => (local_count σ _ _).2.1) (fun i => (local_count σ _ _).2.2) univ
  have he (i j : Fin k) :
      mult σ (r j) (c j) (decide (j ∈ ({i} : Finset _))) =
        if j = i then mult σ (r j) (c j) true else mult σ (r j) (c j) false := by
    by_cases hj : j = i <;> simp [hj]
  simpa only [event, mass, he, notMem_empty, decide_false] using h

private def ways (N k t : ℕ) : ℚ :=
  (18 : ℚ)^k * Nat.factorial (3 * N - (2 * k + t))

private theorem event_bounds (r c : Index k N) :
    (∑ σ : Deal N, event σ r c) ≤ ways N k 0 ∧
      ways N k 0 - 2 / 3 * (k * ways N k 1) ≤ ∑ σ : Deal N, event σ r c := by
  have h := sum_le_sum (s := univ) fun σ _ => (pointwise σ r c).1
  have h' := sum_le_sum (s := univ) fun σ _ => (pointwise σ r c).2
  rw [sum_sub_distrib, ← mul_sum, sum_comm (f := fun σ i => mass σ r c {i})] at h'
  simp only [sum_mass, card_empty, card_singleton, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h h'
  exact ⟨h, h'⟩

private theorem row_unique {σ : Deal N} {i a b : Fin N}
    (h : 2 ≤ #(hits σ i a)) (h' : 2 ≤ #(hits σ i b)) : a = b := by
  by_contra hne
  have hd : Disjoint (hits σ i a) (hits σ i b) := by
    refine disjoint_left.mpr fun x hx hy => hne ?_
    exact (mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2
  have hu := card_le_univ (hits σ i a ∪ hits σ i b)
  rw [card_union_of_disjoint hd, Fintype.card_fin] at hu
  omega

private theorem reverse_hits (σ : Deal N) (i a : Fin N) :
    #(hits σ i a) ≤ #(hits σ.symm a i) := by
  have h (t) (ht : t ∈ hits σ i a) : σ.symm (a, (σ (i, t)).2) = (i, t) := by
    rw [← (mem_filter.mp ht).2, Prod.mk.eta, Equiv.symm_apply_apply]
  refine card_le_card_of_injOn (fun t => (σ (i, t)).2) (fun t ht =>
    mem_filter.mpr ⟨mem_univ _, congrArg Prod.fst (h t ht)⟩) ?_
  intro t ht u hu he
  change (σ (i, t)).2 = (σ (i, u)).2 at he
  exact (Prod.mk.inj ((h t ht).symm.trans (by rw [he, h u hu]))).2

/-- Reversing the matching transposes the edge multiplicities. -/
theorem card_stubs_symm (σ : Equiv.Perm (Fin N × Fin 3)) (i a : Fin N) :
    #{t : Fin 3 | (σ.symm (a, t)).1 = i} = #{t : Fin 3 | (σ (i, t)).1 = a} :=
  le_antisymm (reverse_hits σ.symm a i) (reverse_hits σ i a)

/-- Reversing a matching preserves the number of doubled pairs. -/
theorem doubledPairs_symm (σ : Equiv.Perm (Fin N × Fin 3)) :
    doubledPairs σ.symm = doubledPairs σ := by
  refine Finset.card_equiv (Equiv.prodComm _ _) fun ⟨i, a⟩ => ?_
  simp [card_stubs_symm]

private theorem event_count (σ : Deal N) (k : ℕ) :
    (∑ r : Index k N, ∑ c : Index k N, event σ r c) =
      (Nat.factorial k : ℚ) * (doubledPairs σ).choose k := by
  classical
  let D : Finset (Fin N × Fin N) := {p | 2 ≤ #(hits σ p.1 p.2)}
  let A : Finset (Index k N × Index k N) :=
    {p | ∀ i ∈ (univ : Finset (Fin k)), 2 ≤ #(hits σ (p.1 i) (p.2 i))}
  let pair (p : ↥A) : Fin k ↪ ↥D :=
    ⟨fun i => ⟨(p.val.1 i, p.val.2 i), mem_filter.mpr
      ⟨mem_univ _, (mem_filter.mp p.property).2 i (mem_univ _)⟩⟩, by
      intro i j he
      exact p.val.1.injective (congrArg (fun q : ↥D => q.val.1) he)⟩
  have hb : Function.Bijective pair := by
    constructor
    · intro p q he
      apply Subtype.ext
      exact Prod.ext (Function.Embedding.ext fun i =>
        congrArg (fun f : Fin k ↪ ↥D => (f i).val.1) he)
        (Function.Embedding.ext fun i => congrArg (fun f : Fin k ↪ ↥D => (f i).val.2) he)
    intro f
    have hh (i) : 2 ≤ #(hits σ (f i).val.1 (f i).val.2) := (mem_filter.mp (f i).property).2
    let r : Index k N := ⟨fun i => (f i).val.1, by
      intro i j he
      change (f i).val.1 = (f j).val.1 at he
      exact f.injective (Subtype.ext (Prod.ext he (row_unique (hh i) (he.symm ▸ hh j))))⟩
    let c : Index k N := ⟨fun i => (f i).val.2, by
      intro i j he
      change (f i).val.2 = (f j).val.2 at he
      have hx (i) := (hh i).trans (reverse_hits σ _ _)
      exact f.injective (Subtype.ext (Prod.ext (row_unique (hx i) (he.symm ▸ hx j)) he))⟩
    exact ⟨⟨(r, c), mem_filter.mpr ⟨mem_univ _, fun i _ => hh i⟩⟩,
      Function.Embedding.ext fun _ => Subtype.ext rfl⟩
  have hc := Fintype.card_congr (Equiv.ofBijective pair hb)
  rw [Fintype.card_coe, Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin,
    Nat.descFactorial_eq_factorial_mul_choose] at hc
  rw [← Fintype.sum_prod_type (fun p : Index k N × Index k N => event σ p.1 p.2)]
  calc
    _ = (#A : ℚ) := by
      unfold A
      rw [← sum_boole]
      refine sum_congr rfl fun p _ => ?_
      unfold event twiceHit
      rw [prod_boole]
      congr 1
    _ = _ := by rw [hc, Nat.cast_mul]; rfl

private def rho (N k : ℕ) : ℚ :=
  (N.descFactorial k : ℚ)^2 * ways N k 0 / (3 * N).factorial

private theorem total_bounds (N k : ℕ) :
    (k.factorial : ℚ) * ∑ σ : Deal N, ((doubledPairs σ).choose k : ℚ) ≤
        (N.descFactorial k : ℚ)^2 * ways N k 0 ∧
      (N.descFactorial k : ℚ)^2 * (ways N k 0 - 2 / 3 * (k * ways N k 1)) ≤
        (k.factorial : ℚ) * ∑ σ : Deal N, ((doubledPairs σ).choose k : ℚ) := by
  let W (r c : Index k N) := ∑ σ : Deal N, event σ r c
  have he : (∑ r, ∑ c, W r c) =
      (k.factorial : ℚ) * ∑ σ : Deal N, ((doubledPairs σ).choose k : ℚ) := by
    unfold W
    have swap (r : Index k N) : (∑ c, ∑ σ, event σ r c) = ∑ σ, ∑ c, event σ r c :=
      sum_comm
    simp_rw [swap]
    rw [sum_comm]
    simp_rw [event_count]
    rw [mul_sum]
  rw [← he]
  have h (x : ℚ) : (N.descFactorial k : ℚ)^2 * x =
      ∑ _ : Index k N, ∑ _ : Index k N, x := by
    simp [Index, Fintype.card_embedding_eq, sq, mul_assoc]
  rw [h, h]
  exact ⟨sum_le_sum fun r _ => sum_le_sum fun c _ => (event_bounds r c).1,
    sum_le_sum fun r _ => sum_le_sum fun c _ => (event_bounds r c).2⟩

private theorem fac_step {u v : ℕ} (h : v < u) :
    ((u - v).factorial : ℚ) = (u - (v : ℚ)) * (u - (v + 1)).factorial := by
  rw [← Nat.cast_sub h.le, show u - v = u - (v + 1) + 1 by omega, Nat.factorial_succ,
    Nat.cast_mul]

private theorem rho_step (h : 10 * (k + 1) ≤ N) :
    rho N (k+1) * ((3 * N - 2 * (k : ℚ)) * (3 * N - 2 * k - 1)) =
      rho N k * (18 * (N - (k : ℚ))^2) := by
  have h₁ := fac_step (u := 3*N) (v := 2*k) (by omega)
  have h₂ := fac_step (u := 3*N) (v := 2*k+1) (by omega)
  rw [h₂, show 2*k+1+1 = 2*(k+1) by omega] at h₁
  unfold rho ways
  rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub (show k ≤ N by omega)]
  simp only [Nat.add_zero, h₁, pow_succ]
  push_cast
  ring

private theorem rho_zero (N : ℕ) : rho N 0 = 1 := by
  have hf : ((3*N).factorial : ℚ) ≠ 0 := by positivity
  simp [rho, ways, hf]

private theorem rho_nonneg (N k : ℕ) : 0 ≤ rho N k := by
  unfold rho ways
  positivity

private theorem ratio_lower (h : 10 * (k + 1) ≤ N) :
    2 * (1 - 2 * (k : ℚ) / N) * rho N k ≤ rho N (k + 1) := by
  have hN : (0 : ℚ) < N := by exact_mod_cast (show 0 < N by omega)
  have hk : 10 * ((k : ℚ) + 1) ≤ N := by exact_mod_cast h
  have h₁ : 0 < 3 * (N : ℚ) - 2 * k := by linarith
  have h₂ : 0 < 3 * (N : ℚ) - 2 * k - 1 := by linarith
  have h₃ : 0 ≤ 2 * (1 - 2 * (k : ℚ) / N) := by
    have : 2 * (k : ℚ) / N ≤ 1 := (div_le_one hN).mpr (by linarith)
    linarith
  apply (mul_le_mul_iff_left₀ (mul_pos h₁ h₂)).mp
  rw [rho_step h, mul_comm _ (rho N k), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (rho_nonneg _ _)
  apply le_trans (b := 2 * (1 - 2 * (k : ℚ) / N) * (3 * N * (3 * N)))
  · exact mul_le_mul_of_nonneg_left
      (mul_le_mul (by linarith) (by linarith) h₂.le (by positivity)) h₃
  · field_simp
    nlinarith

private theorem ratio_upper (h : 10 * (k + 1) ≤ N) (hp : 1 ≤ k) :
    rho N (k+1) ≤ 2 * rho N k := by
  have hk : 10 * ((k : ℚ) + 1) ≤ N := by exact_mod_cast h
  have hpk : 1 ≤ (k : ℚ) := by exact_mod_cast hp
  have h₁ : 0 < 3 * (N : ℚ) - 2 * k := by linarith
  have h₂ : 0 < 3 * (N : ℚ) - 2 * k - 1 := by linarith
  apply (mul_le_mul_iff_left₀ (mul_pos h₁ h₂)).mp
  rw [rho_step h, mul_comm 2 (rho N k), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (rho_nonneg _ _)
  nlinarith [mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α := ℚ) k),
    mul_le_mul_of_nonneg_left hpk (Nat.cast_nonneg (α := ℚ) N)]

private theorem rho_lower (h : 10 * k ≤ N) :
    (2 : ℚ)^k * (1 - k * ((k : ℚ) - 1) / N) ≤ rho N k := by
  induction k with
  | zero => simp [rho_zero]
  | succ k ih =>
    have hN : (0 : ℚ) < N := by exact_mod_cast (show 0 < N by omega)
    have hn : 0 ≤ 2 * (1 - 2 * (k : ℚ) / N) := by
      refine mul_nonneg (by norm_num) (sub_nonneg.mpr ((div_le_one hN).mpr ?_))
      exact_mod_cast (show 2 * k ≤ N by omega)
    have hq : 0 ≤ (k : ℚ) * (k - 1) := by
      rcases k with _ | k
      · norm_num
      · push_cast
        nlinarith
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left (ih (by omega)) hn).trans (ratio_lower h))
    have hx : 0 ≤ 2 * (k : ℚ) / N * (k * (k - 1) / N) := by positivity
    rw [pow_succ]
    push_cast
    rw [show 2 * (1 - 2 * (k : ℚ) / N) * (2^k * (1 - k * (k - 1) / N)) =
        2^k * 2 * ((1 - 2 * k / N) * (1 - k * (k - 1) / N)) by ring]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linear_combination hx

private theorem rho_upper (h : 10 * k ≤ N) (hp : 1 ≤ k) :
    rho N k ≤ (2 : ℚ)^k * (1 + 1 / (3 * (N : ℚ) - 1)) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hN : 10 ≤ (N : ℚ) := by exact_mod_cast (show 10 ≤ N by omega)
      have hs := rho_step (k := 0) h
      rw [rho_zero] at hs
      norm_num at hs ⊢
      apply (mul_le_mul_iff_left₀ (show (0 : ℚ) < 3 * N * (3 * N - 1) by
        exact mul_pos (by linarith) (by linarith))).mp
      rw [hs]
      have hh : (3 : ℚ) * N - 1 ≠ 0 := by linarith
      apply le_of_eq
      linear_combination -6 * (N : ℚ) * inv_mul_cancel₀ hh
    · apply (ratio_upper h hk).trans
      rw [pow_succ]
      exact (mul_le_mul_of_nonneg_left (ih (by omega) hk) (by norm_num : (0 : ℚ) ≤ 2)).trans_eq
        (by ring)

private theorem moment_bounds (h : 10 * k ≤ N) (hp : 1 ≤ k) :
    (k.factorial : ℚ) * doubledMoment N k ≤ rho N k ∧
      rho N k * (1 - 2 * (k : ℚ) / (9 * N - 6 * k)) ≤ k.factorial * doubledMoment N k := by
  have hs := fac_step (u := 3*N) (v := 2*k) (by omega)
  have hk : 10 * (k : ℚ) ≤ N := by exact_mod_cast h
  have hp' : 1 ≤ (k : ℚ) := by exact_mod_cast hp
  have hw : ways N k 0 - 2 / 3 * (k * ways N k 1) =
      ways N k 0 * (1 - 2 * (k : ℚ) / (9 * N - 6 * k)) := by
    unfold ways
    rw [Nat.add_zero, hs]
    push_cast
    have hh : (9 : ℚ) * N - 6 * k ≠ 0 := by linarith
    linear_combination (18:ℚ)^k * (3*N-(2*k+1)).factorial * 2 * (k:ℚ) / 3 *
      inv_mul_cancel₀ hh
  have ht := total_bounds N k
  rw [hw, ← mul_assoc _ (ways N k 0)] at ht
  have hn : (0 : ℚ) < (3 * N).factorial := by positivity
  unfold doubledMoment rho
  rw [← mul_div_assoc, div_mul_eq_mul_div]
  exact ⟨div_le_div_of_nonneg_right ht.1 hn.le, div_le_div_of_nonneg_right ht.2 hn.le⟩

/-- When `10 * k ≤ N`, the k-th binomial moment lies between two corrections to `2^k / k!`.
The upper estimate is stated for positive k. Positive N excludes zero denominators at k = 0
[HeckettCostaWaldchen2026, Appendix A.5, Lemma A.2, p. 35]. -/
theorem doubledMoment_bounds {k : ℕ} (hpos : 0 < N) (hk : 10 * k ≤ N) :
    let c := (2 : ℚ) ^ k / Nat.factorial k
    let E := doubledMoment N k
    c * (1 - k * ((k : ℚ) - 1) / N) * (1 - 2 * (k : ℚ) / (9 * N - 6 * k)) ≤ E ∧
      (1 ≤ k → E ≤ c * (1 + 1 / (3 * (N : ℚ) - 1))) := by
  intro c E
  have hf : (0 : ℚ) < k.factorial := by positivity
  rcases Nat.eq_zero_or_pos k with rfl | hp
  · obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have hN : ((3*(N+1)).factorial : ℚ) ≠ 0 := by positivity
    simp [E, doubledMoment, c, Fintype.card_perm, Fintype.card_prod, mul_comm (N + 1) 3, hN]
  obtain ⟨hu,hl⟩ := moment_bounds hk hp
  have hn : 0 ≤ 1 - 2 * (k : ℚ) / (9 * N - 6 * k) := by
    have h : 10 * (k : ℚ) ≤ N := by exact_mod_cast hk
    have h' : 1 ≤ (k : ℚ) := by exact_mod_cast hp
    exact sub_nonneg.mpr ((div_le_one (by linarith : (0 : ℚ) < 9 * N - 6 * k)).mpr
      (by linarith))
  constructor
  · unfold c E
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hf, mul_comm (doubledMoment N k)]
    exact (mul_le_mul_of_nonneg_right (rho_lower hk) hn).trans hl
  · intro _
    unfold c E
    rw [div_mul_eq_mul_div, le_div_iff₀ hf, mul_comm (doubledMoment N k)]
    exact hu.trans (rho_upper hk hp)

end

end Cslib.GameTheory.Debate.SAT
