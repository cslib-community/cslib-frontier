/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.KPlayerXOR.CommutingEmbedding.OrderedContradiction
import CslibFrontier.Probability.PMF.Event
import Mathlib.Tactic.Ring

/-!
# The `k → 2k` BLR-Trick Transformation and Normalized Operator Identities

This module defines the `k → 2k` BLR-trick game transformation `Φ ↦ Φ.blr`
([Braverman and Minzer, §1.3.3 Lemma 1.7 and §4 Claim 4.2][BravermanMinzer2026]), proves its
support characterization and parallel-repetition monotonicity `Φ.powValue n ≤ Φ.blr.powValue n`,
and establishes the single-player normalized operator identities (`blrNormL`, `blrNormR`) used in
`CslibFrontier/Computability/PCP/KPlayerXOR/CommutingEmbedding.lean` to rule out commuting
embeddings when `Φ.value < 1`.

## Main definitions

* `Cslib.PCP.GeneralizedXORGame.blr`: the `k → 2k` BLR-trick game transformation.
* `Cslib.PCP.GeneralizedXORGame.blrNormL`, `.blrNormR`: normalized left and right commuting
  embedding operators for `Φ.blr`.

## Main results

* `Cslib.PCP.GeneralizedXORGame.mem_support_blr_iff`: exact support characterization of `Φ.blr`.
* `Cslib.PCP.GeneralizedXORGame.powValue_le_powValue_blr`: `Φ.powValue n ≤ Φ.blr.powValue n`.

## References

* [M. Braverman, D. Minzer, *Parallel Repetition for k-Player XOR Games*][BravermanMinzer2026]
-/

public section

namespace Cslib.PCP.GeneralizedXORGame

open Finset
open Cslib.Probability.PMF (pi uniformOfFintype)

/-! ### The `k → 2k` BLR-trick game transformation -/

/-- Question alphabet family for the `2k`-player BLR-transformed game on `P ⊕ P`: both copies of
player `i` receive pairs `(x_i, α_i) : Q i × ZMod p`. -/
abbrev blrAlph (p : ℕ) {P : Type*} (Q : P → Type*) : (P ⊕ P) → Type _ :=
  Sum.elim (fun i => Q i × ZMod p) (fun i => Q i × ZMod p)

instance blrAlphFintype {p : ℕ} [Fact p.Prime] {P : Type*} {Q : P → Type*}
    [∀ i, Fintype (Q i)] : ∀ q : P ⊕ P, Fintype (blrAlph p Q q)
  | Sum.inl i => inferInstanceAs (Fintype (Q i × ZMod p))
  | Sum.inr i => inferInstanceAs (Fintype (Q i × ZMod p))

instance blrAlph_finite {p : ℕ} [Fact p.Prime] {P : Type*} {Q : P → Type*}
    [∀ i, Finite (Q i)] : ∀ q : P ⊕ P, Finite (blrAlph p Q q)
  | Sum.inl i => inferInstanceAs (Finite (Q i × ZMod p))
  | Sum.inr i => inferInstanceAs (Finite (Q i × ZMod p))

/-- Pack left and right scalar-augmented questions into a question tuple on `P ⊕ P`. -/
@[expose] def blrChallenge {p : ℕ} {P : Type*} {Q : P → Type*}
    (e : ∀ i : P, Q i) (c : ZMod p) (α : P → ZMod p) : ∀ q : P ⊕ P, blrAlph p Q q
  | Sum.inl i => (e i, α i)
  | Sum.inr i => (e i, c - α i)

private noncomputable def blrKernel {p : ℕ} [Fact p.Prime] {P : Type*} [Fintype P] [DecidableEq P]
    {Q : P → Type*} (et : (∀ i : P, Q i) × ZMod p) :
    PMF ((∀ q : P ⊕ P, blrAlph p Q q) × ZMod p) :=
  (uniformOfFintype (ZMod p)).bind fun c =>
    (uniformOfFintype (P → ZMod p)).map fun α =>
      (blrChallenge et.fst c α, c * et.snd)

/-- The **`k → 2k` BLR-trick transformation** `Φ ↦ Φ.blr` ([BravermanMinzer2026]): sample
`(e, t) ~ Φ.dist`, uniform `c ∈ ZMod p`, and uniform `α : P → ZMod p`; send `(e_i, α_i)` to
player `inl i`, `(e_i, c - α_i)` to partner player `inr i`, and set target `c · t`. -/
noncomputable def blr {p : ℕ} [Fact p.Prime] {P : Type*} [Fintype P] [DecidableEq P]
    {Q : P → Type*} (Φ : GeneralizedXORGame p P Q) :
    GeneralizedXORGame p (P ⊕ P) (blrAlph p Q) where
  dist := Φ.dist.bind blrKernel

theorem mem_support_blr_iff {p : ℕ} [Fact p.Prime] {P : Type*} [Fintype P] [DecidableEq P]
    {Q : P → Type*} (Φ : GeneralizedXORGame p P Q)
    (q : (∀ r : P ⊕ P, blrAlph p Q r) × ZMod p) :
    q ∈ Φ.blr.dist.support ↔
      ∃ et ∈ Φ.dist.support, ∃ (c : ZMod p) (α : P → ZMod p),
        q = (blrChallenge et.fst c α, c * et.snd) := by
  rw [blr, PMF.support_bind]
  simp only [Set.mem_iUnion, blrKernel, PMF.support_bind, PMF.support_map, Set.mem_image]
  constructor
  · rintro ⟨et, het, c, -, α, -, rfl⟩
    exact ⟨et, het, c, α, rfl⟩
  · rintro ⟨et, het, c, α, rfl⟩
    exact ⟨et, het, c, by simp, α, by simp, rfl⟩

/-- **Repetition monotonicity of the BLR-trick** ([BravermanMinzer2026]): every classical strategy
for `Φ^{⊗n}` lifts coordinatewise to `(Φ.blr)^{⊗n}`, so `val(Φ^{⊗n}) ≤ val((Φ.blr)^{⊗n})`. -/
theorem powValue_le_powValue_blr {p : ℕ} [Fact p.Prime] {P : Type*} [Fintype P] [DecidableEq P]
    {Q : P → Type*} [∀ i, Finite (Q i)] (Φ : GeneralizedXORGame p P Q) (n : ℕ) :
    Φ.powValue n ≤ Φ.blr.powValue n := by
  rw [powValue_eq]
  refine ciSup_le fun f => ?_
  let g : ∀ q : P ⊕ P, (Fin n → blrAlph p Q q) → (Fin n → ZMod p)
    | Sum.inl i => fun xα r => (xα r).snd * f i (fun s => (xα s).fst) r
    | Sum.inr i => fun xβ r => (xβ r).snd * f i (fun s => (xβ s).fst) r
  suffices hwin : Φ.powWinProb n f ≤ Φ.blr.powWinProb n g from
    hwin.trans (Φ.blr.powWinProb_le_powValue n g)
  rw [powWinProb_eq, powWinProb_eq]
  refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) ?_
  have hpi : (pi fun _ : Fin n => Φ.blr.dist) =
      (pi fun _ : Fin n => Φ.dist).bind fun x => pi fun r : Fin n => blrKernel (x r) := by
    simpa only [blr] using Cslib.Probability.PMF.pi_bind (fun _ : Fin n => Φ.dist)
      (fun _ => blrKernel)
  rw [hpi, PMF.toOuterMeasure_bind_apply,
    Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
  refine tsum_le_tsum fun x => ?_
  by_cases hx : ∀ r : Fin n, ∑ i : P, f i (fun s => (x s).fst i) r = (x r).snd
  · have hmem : x ∈ {q : Fin n → (∀ i : P, Q i) × ZMod p |
        ∀ r : Fin n, ∑ i : P, f i (fun s => (q s).fst i) r = (q r).snd} := hx
    rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
    have hsub : (pi fun r : Fin n => blrKernel (x r)).support ⊆
        {y | ∀ r : Fin n, ∑ q : P ⊕ P, g q (fun s => (y s).fst q) r = (y r).snd} := by
      intro y hy
      have hyr := (Cslib.Probability.PMF.mem_support_pi_iff _ _).mp hy
      have hcoord : ∀ s : Fin n, ∃ (c : ZMod p) (α : P → ZMod p),
          y s = (blrChallenge (x s).fst c α, c * (x s).snd) := fun s => by
        have hs := hyr s
        simp only [blrKernel, PMF.support_bind, PMF.support_map, Set.mem_iUnion,
          Set.mem_image] at hs
        rcases hs with ⟨c, -, α, -, heq⟩
        exact ⟨c, α, heq.symm⟩
      choose cs αs hys using hcoord
      intro r
      rw [Fintype.sum_sum_type, hys r, ← hx r, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [g, hys, blrChallenge]
      ring
    have hone : (pi fun r : Fin n => blrKernel (x r)).toOuterMeasure
        {y | ∀ r : Fin n, ∑ q : P ⊕ P, g q (fun s => (y s).fst q) r = (y r).snd} = 1 :=
      (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr hsub
    rw [hone, mul_one]
  · have hnmem : x ∉ {q : Fin n → (∀ i : P, Q i) × ZMod p |
        ∀ r : Fin n, ∑ i : P, f i (fun s => (q s).fst i) r = (q r).snd} := hx
    rw [Set.indicator_of_notMem hnmem, mul_zero]
    exact zero_le

/-! ### Noncommutative product helpers and normalized BLR operators -/

private theorem noncommProd_map_emb {α β M : Type*} [Monoid M]
    (s : Finset α) (e : α ↪ β) (f : β → M)
    (hcomm : (↑(s.map e) : Set β).Pairwise fun a b => Commute (f a) (f b)) :
    (s.map e).noncommProd f hcomm =
      s.noncommProd (fun a => f (e a)) (fun _ ha _ hb hab =>
        hcomm (Finset.mem_coe.mpr (Finset.mem_map_of_mem e ha))
          (Finset.mem_coe.mpr (Finset.mem_map_of_mem e hb)) (e.injective.ne hab)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact (Finset.noncommProd_congr (Finset.map_empty e) (fun _ _ => rfl) hcomm).trans rfl
  | insert a s ha ih =>
    have hnot : e a ∉ s.map e := by
      simp only [Finset.mem_map, not_exists, not_and]
      intro x hx heq
      exact ha (e.injective heq ▸ hx)
    have hmap : (insert a s).map e = insert (e a) (s.map e) := Finset.map_insert e a s
    have hcomm' : (↑(insert (e a) (s.map e)) : Set β).Pairwise fun x y => Commute (f x) (f y) :=
      hmap ▸ hcomm
    have hL := Finset.noncommProd_insert_of_notMem (s.map e) (e a) f hcomm' hnot
    have hR := Finset.noncommProd_insert_of_notMem s a (fun x => f (e x))
      (fun x hx y hy hxy => hcomm (Finset.mem_coe.mpr (Finset.mem_map_of_mem e hx))
        (Finset.mem_coe.mpr (Finset.mem_map_of_mem e hy)) (e.injective.ne hxy)) ha
    rw [Finset.noncommProd_congr hmap (fun _ _ => rfl) hcomm, hL, hR]
    congr 1
    exact ih _

private theorem noncommProd_sum_univ {P : Type*} [Fintype P]
    {M : Type*} [Monoid M] (f : P ⊕ P → M)
    (hcomm : (↑(Finset.univ : Finset (P ⊕ P)) : Set (P ⊕ P)).Pairwise fun a b =>
      Commute (f a) (f b)) :
    Finset.univ.noncommProd f hcomm =
      (Finset.univ.noncommProd (fun i : P => f (Sum.inl i))
        (fun _ _ _ _ hij => hcomm (Finset.mem_coe.mpr (Finset.mem_univ _))
          (Finset.mem_coe.mpr (Finset.mem_univ _)) (Sum.inl_injective.ne hij))) *
      (Finset.univ.noncommProd (fun i : P => f (Sum.inr i))
        (fun _ _ _ _ hij => hcomm (Finset.mem_coe.mpr (Finset.mem_univ _))
          (Finset.mem_coe.mpr (Finset.mem_univ _)) (Sum.inr_injective.ne hij))) := by
  classical
  let sL : Finset (P ⊕ P) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
  let sR : Finset (P ⊕ P) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
  have hunion : (Finset.univ : Finset (P ⊕ P)) = sL ∪ sR := by
    ext x
    cases x <;> simp [sL, sR]
  have hdisj : Disjoint sL sR := by
    rw [Finset.disjoint_left]
    intro x hxL hxR
    simp only [sL, sR, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk,
      true_and] at hxL hxR
    rcases hxL with ⟨a, rfl⟩
    rcases hxR with ⟨b, hb⟩
    exact Sum.inl_ne_inr hb.symm
  have h1 : Finset.univ.noncommProd f hcomm = (sL ∪ sR).noncommProd f (hunion ▸ hcomm) :=
    Finset.noncommProd_congr hunion (fun _ _ => rfl) _
  rw [h1, Finset.noncommProd_union_of_disjoint hdisj]
  congr 1
  · exact noncommProd_map_emb Finset.univ ⟨Sum.inl, Sum.inl_injective⟩ f _
  · exact noncommProd_map_emb Finset.univ ⟨Sum.inr, Sum.inr_injective⟩ f _

section BLRCommuting

variable {p : ℕ} [Fact p.Prime] {P : Type*} [Fintype P] [DecidableEq P]
  {Q : P → Type*} {Φ : GeneralizedXORGame p P Q}
  {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Normalized left operator `U_{L,i}(x, α) U_{L,i}(x, 0)⁻¹` for a commuting embedding
of `Φ.blr`. -/
def blrNormL (E : CommutingEmbedding Φ.blr V) (i : P) (x : Q i) (α : ZMod p) : V ≃ₗ[ℂ] V :=
  E.op (Sum.inl i) (x, α) * (E.op (Sum.inl i) (x, 0))⁻¹

/-- Normalized right operator `U_{R,i}(x, β) U_{R,i}(x, 0)⁻¹` for a commuting embedding
of `Φ.blr`. -/
def blrNormR (E : CommutingEmbedding Φ.blr V) (i : P) (x : Q i) (β : ZMod p) : V ≃ₗ[ℂ] V :=
  E.op (Sum.inr i) (x, β) * (E.op (Sum.inr i) (x, 0))⁻¹

theorem blrNormL_zero (E : CommutingEmbedding Φ.blr V) (i : P) (x : Q i) :
    blrNormL E i x 0 = 1 := mul_inv_cancel _

theorem blrNormR_zero (E : CommutingEmbedding Φ.blr V) (i : P) (x : Q i) :
    blrNormR E i x 0 = 1 := mul_inv_cancel _

private theorem commute_blrNorm_mul_inv {G : Type*} [Group G] {a₁ a₂ b₁ b₂ : G}
    (h11 : Commute a₁ b₁) (h12 : Commute a₁ b₂) (h21 : Commute a₂ b₁) (h22 : Commute a₂ b₂) :
    Commute (a₁ * a₂⁻¹) (b₁ * b₂⁻¹) :=
  (h11.mul_right h12.inv_right).mul_left (h21.inv_left.mul_right h22.inv_left.inv_right)

private theorem commute_blrNorm_of_ne (E : CommutingEmbedding Φ.blr V)
    {s₁ s₂ : P ⊕ P} (hne : s₁ ≠ s₂) (x₁ x₁' : blrAlph p Q s₁) (x₂ x₂' : blrAlph p Q s₂) :
    Commute (E.op s₁ x₁ * (E.op s₁ x₁')⁻¹) (E.op s₂ x₂ * (E.op s₂ x₂')⁻¹) :=
  commute_blrNorm_mul_inv
    (E.commute s₁ s₂ hne x₁ x₂) (E.commute s₁ s₂ hne x₁ x₂')
    (E.commute s₁ s₂ hne x₁' x₂) (E.commute s₁ s₂ hne x₁' x₂')

theorem commute_blrNormL_blrNormR (E : CommutingEmbedding Φ.blr V)
    (i j : P) (x : Q i) (α : ZMod p) (y : Q j) (β : ZMod p) :
    Commute (blrNormL E i x α) (blrNormR E j y β) :=
  commute_blrNorm_of_ne E Sum.inl_ne_inr (x, α) (x, 0) (y, β) (y, 0)

theorem commute_blrNormL_blrNormL (E : CommutingEmbedding Φ.blr V)
    {i j : P} (hij : i ≠ j) (x : Q i) (α : ZMod p) (y : Q j) (β : ZMod p) :
    Commute (blrNormL E i x α) (blrNormL E j y β) :=
  commute_blrNorm_of_ne E (Sum.inl_injective.ne hij) (x, α) (x, 0) (y, β) (y, 0)

theorem commute_blrNormR_blrNormR (E : CommutingEmbedding Φ.blr V)
    {i j : P} (hij : i ≠ j) (x : Q i) (α : ZMod p) (y : Q j) (β : ZMod p) :
    Commute (blrNormR E i x α) (blrNormR E j y β) :=
  commute_blrNorm_of_ne E (Sum.inr_injective.ne hij) (x, α) (x, 0) (y, β) (y, 0)

omit [DecidableEq P] in
private theorem noncommProd_eq_mul_inv_prod {G : Type*} [Group G] (f g : P → G)
    (hff : (↑(Finset.univ : Finset P) : Set P).Pairwise fun i j => Commute (f i) (f j))
    (hgg : (↑(Finset.univ : Finset P) : Set P).Pairwise fun i j => Commute (g i) (g j))
    (hfg : ∀ i j : P, i ≠ j → Commute (f i) (g j)) :
    Finset.univ.noncommProd f hff =
      (Finset.univ.noncommProd (fun i => f i * (g i)⁻¹) fun i _ j _ hij =>
        commute_blrNorm_mul_inv (hff (Finset.mem_univ i) (Finset.mem_univ j) hij)
          (hfg i j hij) (hfg j i hij.symm).symm (hgg (Finset.mem_univ i) (Finset.mem_univ j) hij)) *
      Finset.univ.noncommProd g hgg := by
  have hm := Finset.noncommProd_mul_distrib (s := Finset.univ)
    (f := fun i => f i * (g i)⁻¹) (g := g)
    (fun i _ j _ hij =>
      commute_blrNorm_mul_inv (hff (Finset.mem_univ i) (Finset.mem_univ j) hij)
        (hfg i j hij) (hfg j i hij.symm).symm (hgg (Finset.mem_univ i) (Finset.mem_univ j) hij))
    hgg (fun i _ j _ hij =>
      ((hfg j i hij.symm).mul_left
        (hgg (Finset.mem_univ j) (Finset.mem_univ i) hij.symm).inv_left).symm)
  rw [← hm]
  exact Finset.noncommProd_congr rfl (fun i _ => (inv_mul_cancel_right (f i) (g i)).symm) _

theorem blrNorm_eigen (E : CommutingEmbedding Φ.blr V)
    {q : (∀ i : P, Q i) × ZMod p} (hq : q ∈ Φ.dist.support) (c : ZMod p) (α : P → ZMod p) :
    ((Finset.univ.noncommProd (fun i : P => blrNormL E i (q.fst i) (α i))
        (fun _ _ _ _ hij => commute_blrNormL_blrNormL E hij _ _ _ _)) *
      (Finset.univ.noncommProd (fun i : P => blrNormR E i (q.fst i) (c - α i))
        (fun _ _ _ _ hij => commute_blrNormR_blrNormR E hij _ _ _ _))) E.state =
      ZMod.stdAddChar (c * q.snd) • E.state := by
  have heigen_raw (c' : ZMod p) (α' : P → ZMod p) :
      ((Finset.univ.noncommProd (fun i : P => E.op (Sum.inl i) (q.fst i, α' i))
          (fun _ _ _ _ hij => E.commute (Sum.inl _) (Sum.inl _) (Sum.inl_injective.ne hij) _ _)) *
        (Finset.univ.noncommProd (fun i : P => E.op (Sum.inr i) (q.fst i, c' - α' i))
          (fun _ _ _ _ hij =>
            E.commute (Sum.inr _) (Sum.inr _) (Sum.inr_injective.ne hij) _ _))) E.state =
        ZMod.stdAddChar (c' * q.snd) • E.state := by
    have h := E.eigen _ ((Φ.mem_support_blr_iff _).mpr ⟨q, hq, c', α', rfl⟩)
    rwa [noncommProd_sum_univ (fun r => E.op r (blrChallenge q.fst c' α' r))
      (fun a _ b _ hab => E.commute a b hab _ _)] at h
  have h0 := heigen_raw 0 (fun _ => 0)
  simp only [zero_sub, neg_zero, zero_mul, AddChar.map_zero_eq_one, one_smul] at h0
  set pEL := Finset.univ.noncommProd (fun i : P => blrNormL E i (q.fst i) (α i))
    (fun _ _ _ _ hij => commute_blrNormL_blrNormL E hij _ _ _ _)
  set pUL0 := Finset.univ.noncommProd (fun i : P => E.op (Sum.inl i) (q.fst i, 0))
    (fun _ _ _ _ hij => E.commute (Sum.inl _) (Sum.inl _) (Sum.inl_injective.ne hij) _ _)
  set pER := Finset.univ.noncommProd (fun i : P => blrNormR E i (q.fst i) (c - α i))
    (fun _ _ _ _ hij => commute_blrNormR_blrNormR E hij _ _ _ _)
  set pUR0 := Finset.univ.noncommProd (fun i : P => E.op (Sum.inr i) (q.fst i, 0))
    (fun _ _ _ _ hij => E.commute (Sum.inr _) (Sum.inr _) (Sum.inr_injective.ne hij) _ _)
  have hsplitL : Finset.univ.noncommProd (fun i : P => E.op (Sum.inl i) (q.fst i, α i))
      (fun _ _ _ _ hij => E.commute (Sum.inl _) (Sum.inl _) (Sum.inl_injective.ne hij) _ _) =
      pEL * pUL0 :=
    noncommProd_eq_mul_inv_prod (fun i => E.op (Sum.inl i) (q.fst i, α i))
      (fun i => E.op (Sum.inl i) (q.fst i, 0)) _ _
      (fun _ _ hij => E.commute (Sum.inl _) (Sum.inl _) (Sum.inl_injective.ne hij) _ _)
  have hsplitR : Finset.univ.noncommProd (fun i : P => E.op (Sum.inr i) (q.fst i, c - α i))
      (fun _ _ _ _ hij => E.commute (Sum.inr _) (Sum.inr _) (Sum.inr_injective.ne hij) _ _) =
      pER * pUR0 :=
    noncommProd_eq_mul_inv_prod (fun i => E.op (Sum.inr i) (q.fst i, c - α i))
      (fun i => E.op (Sum.inr i) (q.fst i, 0)) _ _
      (fun _ _ hij => E.commute (Sum.inr _) (Sum.inr _) (Sum.inr_injective.ne hij) _ _)
  have hcomm_mid : Commute pUL0 pER :=
    Finset.noncommProd_commute _ _ _ _ fun j _ =>
      (Finset.noncommProd_commute _ _ _ _ fun i _ =>
        ((E.commute (Sum.inl i) (Sum.inr j) Sum.inl_ne_inr _ _).mul_right
          (E.commute (Sum.inl i) (Sum.inr j) Sum.inl_ne_inr _ _).inv_right).symm).symm
  have hraw := heigen_raw c α
  have hrearr : (pEL * pUL0) * (pER * pUR0) = (pEL * pER) * (pUL0 * pUR0) := by
    rw [mul_assoc, ← mul_assoc pUL0 pER pUR0, hcomm_mid.eq, mul_assoc pER pUL0 pUR0, ← mul_assoc]
  rw [hsplitL, hsplitR, hrearr, mul_apply_eq_comp, h0] at hraw
  exact hraw

private theorem blrNormL_single_prod (E : CommutingEmbedding Φ.blr V)
    (e : ∀ j : P, Q j) (i : P) (β : ZMod p) :
    Finset.univ.noncommProd
      (fun j : P => blrNormL E j (e j) (Function.update (fun _ => (0 : ZMod p)) i β j))
      (fun _ _ _ _ hab => commute_blrNormL_blrNormL E hab _ _ _ _) = blrNormL E i (e i) β := by
  have herase := Finset.noncommProd_erase_mul Finset.univ (Finset.mem_univ i)
    (fun j : P => blrNormL E j (e j) (Function.update (fun _ => (0 : ZMod p)) i β j))
    (fun _ _ _ _ hab => commute_blrNormL_blrNormL E hab _ _ _ _)
  rw [← herase]
  have hrest : (Finset.univ.erase i).noncommProd
      (fun j : P => blrNormL E j (e j) (Function.update (fun _ => (0 : ZMod p)) i β j))
      (fun _ _ _ _ hab => commute_blrNormL_blrNormL E hab _ _ _ _) = 1 :=
    (Finset.noncommProd_congr rfl (fun j hj => by
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1, blrNormL_zero]) _).trans
      ((Finset.noncommProd_eq_pow_card _ _ _ 1 fun _ _ => rfl).trans (one_pow _))
  rw [hrest, one_mul, Function.update_self]

private theorem blrNormR_single_prod (E : CommutingEmbedding Φ.blr V)
    (e : ∀ j : P, Q j) (i : P) (c β : ZMod p) :
    Finset.univ.noncommProd
      (fun j : P => blrNormR E j (e j) (c - Function.update (fun _ => (0 : ZMod p)) i β j))
      (fun _ _ _ _ hab => commute_blrNormR_blrNormR E hab _ _ _ _) =
      blrNormR E i (e i) (c - β) *
        (Finset.univ.erase i).noncommProd (fun j : P => blrNormR E j (e j) c)
          (fun _ _ _ _ hab => commute_blrNormR_blrNormR E hab _ _ _ _) := by
  have hcomm_iW : Commute (blrNormR E i (e i) (c - β))
      ((Finset.univ.erase i).noncommProd (fun j : P => blrNormR E j (e j) c)
        (fun _ _ _ _ hab => commute_blrNormR_blrNormR E hab _ _ _ _)) :=
    Finset.noncommProd_commute _ _ _ _ fun j hj =>
      commute_blrNormR_blrNormR E (Finset.mem_erase.mp hj).1.symm _ _ _ _
  have herase := Finset.noncommProd_erase_mul Finset.univ (Finset.mem_univ i)
    (fun j : P => blrNormR E j (e j) (c - Function.update (fun _ => (0 : ZMod p)) i β j))
    (fun _ _ _ _ hab => commute_blrNormR_blrNormR E hab _ _ _ _)
  rw [← herase, Function.update_self, hcomm_iW.eq]
  congr 1
  exact Finset.noncommProd_congr rfl (fun j hj => by
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1, sub_zero]) _

private theorem blrNorm_single_rel (E : CommutingEmbedding Φ.blr V)
    {i : P} {x : Q i} (hx : ∃ q ∈ Φ.dist.support, q.fst i = x) (c α : ZMod p) :
    blrNormL E i x α (blrNormR E i x (c - α) E.state) = blrNormR E i x c E.state := by
  obtain ⟨q, hq, rfl⟩ := hx
  let W : V ≃ₗ[ℂ] V := (Finset.univ.erase i).noncommProd (fun j : P => blrNormR E j (q.fst j) c)
    (fun _ _ _ _ hab => commute_blrNormR_blrNormR E hab _ _ _ _)
  have hsingle (β : ZMod p) :
      (blrNormL E i (q.fst i) β * (blrNormR E i (q.fst i) (c - β) * W)) E.state =
        ZMod.stdAddChar (c * q.snd) • E.state := by
    have h := blrNorm_eigen E hq c (Function.update (fun _ => (0 : ZMod p)) i β)
    rwa [blrNormL_single_prod, blrNormR_single_prod] at h
  have hα := hsingle α
  have h0 := hsingle 0
  rw [blrNormL_zero, one_mul, sub_zero] at h0
  have hcomm_LW : Commute (blrNormL E i (q.fst i) α) W :=
    Finset.noncommProd_commute _ _ _ _ fun j _ => commute_blrNormL_blrNormR E i j _ _ _ _
  have hcomm_RW (γ : ZMod p) : Commute (blrNormR E i (q.fst i) γ) W :=
    Finset.noncommProd_commute _ _ _ _ fun j hj =>
      commute_blrNormR_blrNormR E (Finset.mem_erase.mp hj).1.symm _ _ _ _
  have hα' : W (blrNormL E i (q.fst i) α (blrNormR E i (q.fst i) (c - α) E.state)) =
      ZMod.stdAddChar (c * q.snd) • E.state := by
    rw [(hcomm_RW _).eq, ← mul_assoc, hcomm_LW.eq, mul_assoc] at hα
    simpa only [mul_apply_eq_comp] using hα
  have h0' : W (blrNormR E i (q.fst i) c E.state) = ZMod.stdAddChar (c * q.snd) • E.state := by
    rw [(hcomm_RW c).eq] at h0
    simpa only [mul_apply_eq_comp] using h0
  exact W.injective (hα'.trans h0'.symm)

theorem blrNormL_eq_blrNormR_state (E : CommutingEmbedding Φ.blr V)
    {i : P} {x : Q i} (hx : ∃ q ∈ Φ.dist.support, q.fst i = x) (α : ZMod p) :
    blrNormL E i x α E.state = blrNormR E i x α E.state := by
  simpa only [sub_self, blrNormR_zero, one_apply_eq_self] using blrNorm_single_rel E hx α α

theorem blrNormL_add_state (E : CommutingEmbedding Φ.blr V)
    {i : P} {x : Q i} (hx : ∃ q ∈ Φ.dist.support, q.fst i = x) (α β : ZMod p) :
    blrNormL E i x α (blrNormL E i x β E.state) = blrNormL E i x (α + β) E.state := by
  rw [blrNormL_eq_blrNormR_state E hx β]
  have h := blrNorm_single_rel E hx (α + β) α
  rw [add_sub_cancel_left] at h
  exact h.trans (blrNormL_eq_blrNormR_state E hx (α + β)).symm

theorem blrNorm_exists_other_op (E : CommutingEmbedding Φ.blr V)
    {i : P} {x : Q i} (hx : ∃ q ∈ Φ.dist.support, q.fst i = x) (α : ZMod p) :
    ∃ (P_op : V →ₗ[ℂ] V),
      P_op E.state = blrNormL E i x α E.state ∧
      (∀ y γ (w : V), P_op (blrNormL E i y γ w) = blrNormL E i y γ (P_op w)) ∧
      (∀ y γ (w : V), P_op (blrNormR E i y γ w) = blrNormR E i y γ (P_op w)) := by
  obtain ⟨q, hq, rfl⟩ := hx
  let W : V ≃ₗ[ℂ] V := (Finset.univ.erase i).noncommProd (fun j : P => blrNormR E j (q.fst j) α)
    (fun _ _ _ _ hab => commute_blrNormR_blrNormR E hab _ _ _ _)
  let P_op : V →ₗ[ℂ] V := ZMod.stdAddChar (α * q.snd) • (W⁻¹ : V ≃ₗ[ℂ] V).toLinearMap
  refine ⟨P_op, ?_, ?_, ?_⟩
  · have h := blrNorm_eigen E hq α (Function.update (fun _ => (0 : ZMod p)) i α)
    rw [blrNormL_single_prod, blrNormR_single_prod, sub_self, blrNormR_zero, one_mul] at h
    have hcomm_LW : Commute (blrNormL E i (q.fst i) α) W :=
      Finset.noncommProd_commute _ _ _ _ fun j _ => commute_blrNormL_blrNormR E i j _ _ _ _
    rw [hcomm_LW.eq] at h
    have hW : W (blrNormL E i (q.fst i) α E.state) = ZMod.stdAddChar (α * q.snd) • E.state := by
      simpa only [mul_apply_eq_comp] using h
    simp only [P_op, LinearMap.smul_apply, LinearEquiv.coe_toLinearMap]
    rw [← map_smul, ← hW]
    exact W.symm_apply_apply _
  · intro y γ w
    have hcomm : Commute (blrNormL E i y γ) W⁻¹ :=
      (Finset.noncommProd_commute _ _ _ _ fun j _ =>
        commute_blrNormL_blrNormR E i j _ _ _ _).inv_right
    simp only [P_op, LinearMap.smul_apply, LinearEquiv.coe_toLinearMap, map_smul]
    exact congrArg _ (LinearEquiv.congr_fun hcomm.symm.eq w)
  · intro y γ w
    have hcomm : Commute (blrNormR E i y γ) W⁻¹ :=
      (Finset.noncommProd_commute _ _ _ _ fun j hj =>
        commute_blrNormR_blrNormR E (Finset.mem_erase.mp hj).1.symm _ _ _ _).inv_right
    simp only [P_op, LinearMap.smul_apply, LinearEquiv.coe_toLinearMap, map_smul]
    exact congrArg _ (LinearEquiv.congr_fun hcomm.symm.eq w)

end BLRCommuting

end Cslib.PCP.GeneralizedXORGame
