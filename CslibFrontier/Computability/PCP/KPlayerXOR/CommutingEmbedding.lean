/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.KPlayerXOR.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic
import CslibFrontier.Foundations.Algebra.Group.AddChar
import CslibFrontier.Probability.PMF.Event
import Mathlib.Data.Finset.NoncommProd
import Mathlib.Data.Finsupp.Basic
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# The BLR-Trick, Commuting Embeddings, and Ordered Contradictions

This module formalizes an intermediate step of [Braverman and Minzer][BravermanMinzer2026]:
the BLR-trick reduction from classical value `< 1` to the absence of commuting embeddings, and the
algebraic passage from no commuting embeddings to free-group ordered contradictions.

1. **Commuting embeddings** (`Cslib.PCP.CommutingEmbedding`): an algebraic operator relaxation of
   a generalized XOR game `Φ` over `𝔽_p` in which each player `i` assigns invertible linear
   operators `U_i(x_i)` on a complex vector space `V` commuting across distinct players and
   satisfying `∏_i U_i(e_i) v = ω^{t} v` for a nonzero vector `v` on every `(e, t) ∈ supp(Φ)`.
2. **Ordered contradictions** (`Cslib.PCP.OrderedContradiction`): a sequence of `N` challenges
   `(e_r, t_r) ∈ supp(Φ)` and signs `s_r ∈ {±1}` whose signed target sum is nonzero in `ZMod p`
   while every player's free-group word `∏_r e_{r, i}^{s_r}` reduces to `1` in `FreeGroup (Q i)`.
3. **The BLR-trick** (`Cslib.PCP.GeneralizedXORGame.blr`): duplicates each player `i ∈ P` into a
   pair `(inl i, inr i)` on `P ⊕ P`, augments questions with linear-combination scalars
   `α_i, c - α_i ∈ ZMod p`, and sets targets `c · t`. We prove:
   * **Repetition monotonicity** (`powValue_le_powValue_blr`):
     `val(Φ^{⊗n}) ≤ val((Φ.blr)^{⊗n})` for all `n : ℕ`.
   * **No commuting embedding** (`no_commutingEmbedding_blr_of_value_lt_one`): if `Φ.value < 1`,
     then `Φ.blr` admits no commuting embedding over any complex vector space `V`.
4. **From no commuting embeddings to ordered contradictions**
   (`exists_orderedContradiction_of_no_commutingEmbedding`): if `Φ` has no commuting embedding,
   then `Φ` admits an ordered contradiction of some length `N`, proved via the induced monomial
   representation of `H = ∀ i : P, FreeGroup (Q i)` on `(H ⧸ K_H) →₀ ℂ`.

## Scope

This module supplies the BLR-trick and commuting-embedding-to-ordered-contradiction step toward
parallel repetition for `k`-player XOR games over `𝔽_p` ([BravermanMinzer2026]). Combining this
step with the tensor-bias decay step in `Gluing.lean` and the Fourier expansion in `Basic.lean`
to assemble the top-level parallel-repetition decay theorem for `KPlayerXORGame` is a separate
step.

## Main definitions

* `Cslib.PCP.CommutingEmbedding`: commuting-operator embedding of a generalized XOR game.
* `Cslib.PCP.OrderedContradiction`: free-group ordered contradiction of length `N`.
* `Cslib.PCP.GeneralizedXORGame.blr`: the `k → 2k` BLR-trick game transformation.

## Main results

* `Cslib.PCP.GeneralizedXORGame.powValue_le_powValue_blr`: `Φ.powValue n ≤ Φ.blr.powValue n`.
* `Cslib.PCP.GeneralizedXORGame.no_commutingEmbedding_blr_of_value_lt_one`: `Φ.value < 1` implies
  `Φ.blr` admits no commuting embedding ([BravermanMinzer2026]).
* `Cslib.PCP.GeneralizedXORGame.exists_orderedContradiction_of_no_commutingEmbedding`: no commuting
  embedding implies an ordered contradiction ([BravermanMinzer2026]).

## References

* [M. Braverman, D. Minzer, *Parallel Repetition for k-Player XOR Games*][BravermanMinzer2026]
-/

public section

namespace Cslib.PCP

open Finset
open Cslib.Probability.PMF (pi uniformOfFintype)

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
      intro r
      have hcoord : ∀ s : Fin n, ∃ (c : ZMod p) (α : P → ZMod p),
          y s = (blrChallenge (x s).fst c α, c * (x s).snd) := fun s => by
        have hs := hyr s
        simp only [blrKernel, PMF.support_bind, PMF.support_map, Set.mem_iUnion,
          Set.mem_image] at hs
        rcases hs with ⟨c, -, α, -, heq⟩
        exact ⟨c, α, heq.symm⟩
      choose cs αs hys using hcoord
      have hfst_L (i : P) (s : Fin n) : ((y s).fst (Sum.inl i)).fst = (x s).fst i :=
        congrArg (fun p => (p.fst (Sum.inl i)).fst) (hys s)
      have hfst_R (i : P) (s : Fin n) : ((y s).fst (Sum.inr i)).fst = (x s).fst i :=
        congrArg (fun p => (p.fst (Sum.inr i)).fst) (hys s)
      have hsnd_L (i : P) : ((y r).fst (Sum.inl i)).snd = αs r i :=
        congrArg (fun p => (p.fst (Sum.inl i)).snd) (hys r)
      have hsnd_R (i : P) : ((y r).fst (Sum.inr i)).snd = cs r - αs r i :=
        congrArg (fun p => (p.fst (Sum.inr i)).snd) (hys r)
      have htgt : (y r).snd = cs r * (x r).snd := congrArg Prod.snd (hys r)
      rw [Fintype.sum_sum_type, htgt, ← hx r, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [g]
      have hfun_L : (fun s => ((y s).fst (Sum.inl i)).fst) = fun s => (x s).fst i :=
        funext (hfst_L i)
      have hfun_R : (fun s => ((y s).fst (Sum.inr i)).fst) = fun s => (x s).fst i :=
        funext (hfst_R i)
      rw [hfun_L, hfun_R, hsnd_L, hsnd_R]
      ring
    have hone : (pi fun r : Fin n => blrKernel (x r)).toOuterMeasure
        {y | ∀ r : Fin n, ∑ q : P ⊕ P, g q (fun s => (y s).fst q) r = (y r).snd} = 1 :=
      (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr hsub
    rw [hone, mul_one]
  · have hnmem : x ∉ {q : Fin n → (∀ i : P, Q i) × ZMod p |
        ∀ r : Fin n, ∑ i : P, f i (fun s => (q s).fst i) r = (q r).snd} := hx
    rw [Set.indicator_of_notMem hnmem, mul_zero]
    exact zero_le

/-! ### From `val(Φ) < 1` to no commuting embedding for `Φ.blr` -/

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

private theorem sum_stdAddChar_neg_dotProduct {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (a : ι → ZMod p) :
    (∑ f : ι → ZMod p, ZMod.stdAddChar (- ∑ u : ι, a u * f u)) =
      if a = 0 then (p : ℂ) ^ Fintype.card ι else 0 := by
  have hterm (f : ι → ZMod p) :
      ZMod.stdAddChar (- ∑ u : ι, a u * f u) = ∏ u : ι, ZMod.stdAddChar ((-a u) * f u) := by
    rw [← Finset.sum_neg_distrib, AddChar.map_sum_eq_prod]
    exact Finset.prod_congr rfl fun u _ => by rw [neg_mul]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun u x => ZMod.stdAddChar ((-a u) * x))]
  have hcoord (u : ι) :
      (∑ x : ZMod p, ZMod.stdAddChar ((-a u) * x)) = if a u = 0 then (p : ℂ) else 0 := by
    simp_rw [mul_comm (-a u)]
    rw [AddChar.sum_mulShift (-a u) (ZMod.isPrimitive_stdAddChar p), ZMod.card, Nat.cast_ite,
      Nat.cast_zero]
    simp only [neg_eq_zero]
  simp_rw [hcoord]
  by_cases ha : a = 0
  · subst ha
    simp
  · rw [ite_eq_right ha]
    obtain ⟨u, hu⟩ : ∃ u, a u ≠ 0 := by
      by_contra hall
      push Not at hall
      exact ha (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ u) (ite_eq_right hu)

section BLRCommuting

variable {p : ℕ} [Fact p.Prime] {P : Type*} [Fintype P] [DecidableEq P]
  {Q : P → Type*} {Φ : GeneralizedXORGame p P Q}
  {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Normalized left operator `U_{L,i}(x, α) U_{L,i}(x, 0)⁻¹` for a commuting embedding
of `Φ.blr`. -/
private def blrNormL (E : CommutingEmbedding Φ.blr V) (i : P) (x : Q i) (α : ZMod p) : V ≃ₗ[ℂ] V :=
  E.op (Sum.inl i) (x, α) * (E.op (Sum.inl i) (x, 0))⁻¹

/-- Normalized right operator `U_{R,i}(x, β) U_{R,i}(x, 0)⁻¹` for a commuting embedding
of `Φ.blr`. -/
private def blrNormR (E : CommutingEmbedding Φ.blr V) (i : P) (x : Q i) (β : ZMod p) : V ≃ₗ[ℂ] V :=
  E.op (Sum.inr i) (x, β) * (E.op (Sum.inr i) (x, 0))⁻¹

private theorem blrNormL_zero (E : CommutingEmbedding Φ.blr V) (i : P) (x : Q i) :
    blrNormL E i x 0 = 1 := mul_inv_cancel _

private theorem blrNormR_zero (E : CommutingEmbedding Φ.blr V) (i : P) (x : Q i) :
    blrNormR E i x 0 = 1 := mul_inv_cancel _

private theorem commute_blrNorm_mul_inv {G : Type*} [Group G] {a₁ a₂ b₁ b₂ : G}
    (h11 : Commute a₁ b₁) (h12 : Commute a₁ b₂) (h21 : Commute a₂ b₁) (h22 : Commute a₂ b₂) :
    Commute (a₁ * a₂⁻¹) (b₁ * b₂⁻¹) :=
  (h11.mul_right h12.inv_right).mul_left (h21.inv_left.mul_right h22.inv_left.inv_right)

private theorem commute_blrNormL_blrNormR (E : CommutingEmbedding Φ.blr V)
    (i j : P) (x : Q i) (α : ZMod p) (y : Q j) (β : ZMod p) :
    Commute (blrNormL E i x α) (blrNormR E j y β) :=
  commute_blrNorm_mul_inv
    (E.commute (Sum.inl i) (Sum.inr j) Sum.inl_ne_inr _ _)
    (E.commute (Sum.inl i) (Sum.inr j) Sum.inl_ne_inr _ _)
    (E.commute (Sum.inl i) (Sum.inr j) Sum.inl_ne_inr _ _)
    (E.commute (Sum.inl i) (Sum.inr j) Sum.inl_ne_inr _ _)

private theorem commute_blrNormL_blrNormL (E : CommutingEmbedding Φ.blr V)
    {i j : P} (hij : i ≠ j) (x : Q i) (α : ZMod p) (y : Q j) (β : ZMod p) :
    Commute (blrNormL E i x α) (blrNormL E j y β) :=
  commute_blrNorm_mul_inv
    (E.commute (Sum.inl i) (Sum.inl j) (Sum.inl_injective.ne hij) _ _)
    (E.commute (Sum.inl i) (Sum.inl j) (Sum.inl_injective.ne hij) _ _)
    (E.commute (Sum.inl i) (Sum.inl j) (Sum.inl_injective.ne hij) _ _)
    (E.commute (Sum.inl i) (Sum.inl j) (Sum.inl_injective.ne hij) _ _)

private theorem commute_blrNormR_blrNormR (E : CommutingEmbedding Φ.blr V)
    {i j : P} (hij : i ≠ j) (x : Q i) (α : ZMod p) (y : Q j) (β : ZMod p) :
    Commute (blrNormR E i x α) (blrNormR E j y β) :=
  commute_blrNorm_mul_inv
    (E.commute (Sum.inr i) (Sum.inr j) (Sum.inr_injective.ne hij) _ _)
    (E.commute (Sum.inr i) (Sum.inr j) (Sum.inr_injective.ne hij) _ _)
    (E.commute (Sum.inr i) (Sum.inr j) (Sum.inr_injective.ne hij) _ _)
    (E.commute (Sum.inr i) (Sum.inr j) (Sum.inr_injective.ne hij) _ _)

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

private theorem blrNorm_eigen (E : CommutingEmbedding Φ.blr V)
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

private theorem blrNormL_eq_blrNormR_state (E : CommutingEmbedding Φ.blr V)
    {i : P} {x : Q i} (hx : ∃ q ∈ Φ.dist.support, q.fst i = x) (α : ZMod p) :
    blrNormL E i x α E.state = blrNormR E i x α E.state := by
  simpa only [sub_self, blrNormR_zero, one_apply_eq_self] using blrNorm_single_rel E hx α α

private theorem blrNormL_add_state (E : CommutingEmbedding Φ.blr V)
    {i : P} {x : Q i} (hx : ∃ q ∈ Φ.dist.support, q.fst i = x) (α β : ZMod p) :
    blrNormL E i x α (blrNormL E i x β E.state) = blrNormL E i x (α + β) E.state := by
  rw [blrNormL_eq_blrNormR_state E hx β]
  have h := blrNorm_single_rel E hx (α + β) α
  rw [add_sub_cancel_left] at h
  exact h.trans (blrNormL_eq_blrNormR_state E hx (α + β)).symm

private theorem blrNorm_exists_other_op (E : CommutingEmbedding Φ.blr V)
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

/-- Supported question index `Σ i : P, {x : Q i // ∃ q ∈ supp Φ, q.1 i = x}`. -/
private abbrev SuppIdx (Φ : GeneralizedXORGame p P Q) :=
  Σ i : P, {x : Q i // ∃ q ∈ Φ.dist.support, q.fst i = x}

private def evalBlrWord (E : CommutingEmbedding Φ.blr V)
    (L : List (SuppIdx Φ × ZMod p)) : V ≃ₗ[ℂ] V :=
  (L.map fun s => blrNormL E s.1.1 s.1.2.val s.2).prod

private theorem blrNormL_comm_single (E : CommutingEmbedding Φ.blr V)
    {i : P} {x y : Q i} (hx : ∃ q ∈ Φ.dist.support, q.fst i = x)
    (hy : ∃ q ∈ Φ.dist.support, q.fst i = y) (α γ : ZMod p)
    (L : List ({z : Q i // ∃ q ∈ Φ.dist.support, q.fst i = z} × ZMod p)) :
    blrNormL E i x α (blrNormL E i y γ
        ((L.map fun a => blrNormL E i a.1.val a.2).prod E.state)) =
      blrNormL E i y γ (blrNormL E i x α
        ((L.map fun a => blrNormL E i a.1.val a.2).prod E.state)) := by
  let evalS (l : List ({z : Q i // ∃ q ∈ Φ.dist.support, q.fst i = z} × ZMod p)) : V ≃ₗ[ℂ] V :=
    (l.map fun a => blrNormL E i a.1.val a.2).prod
  obtain ⟨P_op, hP0, hPL, hPR⟩ := blrNorm_exists_other_op E hx α
  have hPop (l : List ({z : Q i // ∃ q ∈ Φ.dist.support, q.fst i = z} × ZMod p)) :
      blrNormL E i x α (evalS l E.state) = P_op (evalS l E.state) := by
    induction l using List.reverseRecOn with
    | nil =>
      simpa only [evalS, List.map_nil, List.prod_nil, one_apply_eq_self] using hP0.symm
    | append_singleton L' a ih =>
      have hcomm_L' : Commute (evalS L') (blrNormR E i a.1.val a.2) :=
        Commute.list_prod_left _ _ fun _ hmem => by
          rcases List.mem_map.mp hmem with ⟨b, -, rfl⟩
          exact commute_blrNormL_blrNormR E i i _ _ _ _
      have hstep : evalS (L' ++ [a]) E.state = blrNormR E i a.1.val a.2 (evalS L' E.state) := by
        simp only [evalS, List.map_append, List.map_singleton, List.prod_append,
          List.prod_singleton, mul_apply_eq_comp]
        rw [blrNormL_eq_blrNormR_state E a.1.property a.2]
        exact LinearEquiv.congr_fun hcomm_L'.eq E.state
      rw [hstep]
      have hcomm_step : blrNormL E i x α (blrNormR E i a.1.val a.2 (evalS L' E.state)) =
          blrNormR E i a.1.val a.2 (blrNormL E i x α (evalS L' E.state)) :=
        LinearEquiv.congr_fun (commute_blrNormL_blrNormR E i i x α a.1.val a.2).eq _
      rw [hcomm_step, ih, ← hPR]
  have h1 := hPop L
  have h2 := hPop ((⟨y, hy⟩, γ) :: L)
  simp only [evalS, List.map_cons, List.prod_cons, mul_apply_eq_comp] at h2
  rw [h2, hPL, ← h1]

private theorem blrNormL_comm_word (E : CommutingEmbedding Φ.blr V)
    (u₁ u₂ : SuppIdx Φ) (α γ : ZMod p) (L : List (SuppIdx Φ × ZMod p)) :
    blrNormL E u₁.1 u₁.2.val α (blrNormL E u₂.1 u₂.2.val γ (evalBlrWord E L E.state)) =
      blrNormL E u₂.1 u₂.2.val γ (blrNormL E u₁.1 u₁.2.val α (evalBlrWord E L E.state)) := by
  rcases u₁ with ⟨i, x⟩
  rcases u₂ with ⟨j, y⟩
  dsimp only
  by_cases hij : i = j
  · subst hij
    have hsplit : ∀ l : List (SuppIdx Φ × ZMod p),
        ∃ (Lneq : List (SuppIdx Φ × ZMod p))
          (Leq : List ({z : Q i // ∃ q ∈ Φ.dist.support, q.fst i = z} × ZMod p)),
          (∀ s ∈ Lneq, s.1.1 ≠ i) ∧
          evalBlrWord E l =
            evalBlrWord E Lneq * (Leq.map fun a => blrNormL E i a.1.val a.2).prod := by
      intro l
      induction l with
      | nil => exact ⟨[], [], (fun _ h => by cases h), by simp [evalBlrWord]⟩
      | cons a l' ih =>
        obtain ⟨Lneq, Leq, hneq, heq⟩ := ih
        by_cases hi : a.1.1 = i
        · rcases a with ⟨⟨k, z⟩, δ⟩
          dsimp only at hi
          subst hi
          have hcomm : Commute (blrNormL E k z.val δ) (evalBlrWord E Lneq) :=
            Commute.list_prod_right _ _ fun _ hmem => by
              rcases List.mem_map.mp hmem with ⟨b, hb, rfl⟩
              exact commute_blrNormL_blrNormL E (hneq b hb).symm _ _ _ _
          refine ⟨Lneq, (z, δ) :: Leq, hneq, ?_⟩
          change blrNormL E k z.val δ * evalBlrWord E l' =
            evalBlrWord E Lneq *
              (blrNormL E k z.val δ * (Leq.map fun a => blrNormL E k a.1.val a.2).prod)
          rw [heq, ← mul_assoc, hcomm.eq, mul_assoc]
        · refine ⟨a :: Lneq, Leq, fun s hs =>
            (List.mem_cons.mp hs).elim (· ▸ hi) (hneq s), ?_⟩
          change blrNormL E a.1.1 a.1.2.val a.2 * evalBlrWord E l' =
            (blrNormL E a.1.1 a.1.2.val a.2 * evalBlrWord E Lneq) * _
          rw [heq]
          exact (mul_assoc (blrNormL E a.1.1 a.1.2.val a.2) (evalBlrWord E Lneq) _).symm
    obtain ⟨Lneq, Leq, hneq, heq⟩ := hsplit L
    have hcomm (z : Q i) (δ : ZMod p) (w : V) :
        blrNormL E i z δ (evalBlrWord E Lneq w) = evalBlrWord E Lneq (blrNormL E i z δ w) := by
      have hc : Commute (blrNormL E i z δ) (evalBlrWord E Lneq) :=
        Commute.list_prod_right _ _ fun _ hmem => by
          rcases List.mem_map.mp hmem with ⟨b, hb, rfl⟩
          exact commute_blrNormL_blrNormL E (hneq b hb).symm z δ b.1.2.val b.2
      exact LinearEquiv.congr_fun hc.eq w
    rw [heq, mul_apply_eq_comp (evalBlrWord E Lneq), hcomm y.val γ, hcomm x.val α,
      blrNormL_comm_single E x.property y.property α γ Leq, ← hcomm y.val γ, ← hcomm x.val α]
  · exact LinearEquiv.congr_fun (commute_blrNormL_blrNormL E hij x.val α y.val γ).eq _

private theorem blrNormL_add_word (E : CommutingEmbedding Φ.blr V)
    (u : SuppIdx Φ) (α β : ZMod p) (L : List (SuppIdx Φ × ZMod p)) :
    blrNormL E u.1 u.2.val α (blrNormL E u.1 u.2.val β (evalBlrWord E L E.state)) =
      blrNormL E u.1 u.2.val (α + β) (evalBlrWord E L E.state) := by
  induction L with
  | nil =>
    simpa only [evalBlrWord, List.map_nil, List.prod_nil, one_apply_eq_self] using
      blrNormL_add_state E u.2.property α β
  | cons a L' ih =>
    change blrNormL E u.1 u.2.val α
        (blrNormL E u.1 u.2.val β (blrNormL E a.1.1 a.1.2.val a.2 (evalBlrWord E L' E.state))) =
      blrNormL E u.1 u.2.val (α + β) (blrNormL E a.1.1 a.1.2.val a.2 (evalBlrWord E L' E.state))
    have hcomm2 : blrNormL E u.1 u.2.val α
          (blrNormL E a.1.1 a.1.2.val a.2 (blrNormL E u.1 u.2.val β (evalBlrWord E L' E.state))) =
        blrNormL E a.1.1 a.1.2.val a.2
          (blrNormL E u.1 u.2.val α (blrNormL E u.1 u.2.val β (evalBlrWord E L' E.state))) :=
      blrNormL_comm_word E u a.1 α a.2 ((u, β) :: L')
    rw [blrNormL_comm_word E u a.1 β a.2 L', hcomm2, ih,
      ← blrNormL_comm_word E u a.1 (α + β) a.2 L']

private theorem blrOpList_add (E : CommutingEmbedding Φ.blr V)
    (l : List (SuppIdx Φ)) (a b : SuppIdx Φ → ZMod p) :
    evalBlrWord E (l.map fun u => (u, a u)) (evalBlrWord E (l.map fun u => (u, b u)) E.state) =
      evalBlrWord E (l.map fun u => (u, (a + b) u)) E.state := by
  have hcomm (u : SuppIdx Φ) (α : ZMod p) (l' : List (SuppIdx Φ)) (c : SuppIdx Φ → ZMod p)
      (L : List (SuppIdx Φ × ZMod p)) :
      blrNormL E u.1 u.2.val α
          (evalBlrWord E (l'.map fun v => (v, c v)) (evalBlrWord E L E.state)) =
        evalBlrWord E (l'.map fun v => (v, c v))
          (blrNormL E u.1 u.2.val α (evalBlrWord E L E.state)) := by
    induction l' with
    | nil => simp [evalBlrWord]
    | cons w t ih =>
      have harg : evalBlrWord E (t.map fun v => (v, c v)) (evalBlrWord E L E.state) =
          evalBlrWord E ((t.map fun v => (v, c v)) ++ L) E.state := by
        simp [evalBlrWord, List.map_append, List.prod_append]
      have hcons : evalBlrWord E ((w :: t).map fun v => (v, c v)) =
          blrNormL E w.1 w.2.val (c w) * evalBlrWord E (t.map fun v => (v, c v)) := by
        simp [evalBlrWord]
      rw [hcons, mul_apply_eq_comp (blrNormL E w.1 w.2.val (c w)),
        mul_apply_eq_comp (blrNormL E w.1 w.2.val (c w)), harg,
        blrNormL_comm_word E u w α (c w), ← harg, ih]
  induction l with
  | nil => simp [evalBlrWord]
  | cons u l' ih =>
    have h1 : evalBlrWord E ((u :: l').map fun v => (v, a v)) =
        blrNormL E u.1 u.2.val (a u) * evalBlrWord E (l'.map fun v => (v, a v)) := by
      simp [evalBlrWord]
    have h2 : evalBlrWord E ((u :: l').map fun v => (v, b v)) =
        blrNormL E u.1 u.2.val (b u) * evalBlrWord E (l'.map fun v => (v, b v)) := by
      simp [evalBlrWord]
    have h3 : evalBlrWord E ((u :: l').map fun v => (v, (a + b) v)) =
        blrNormL E u.1 u.2.val (a u + b u) * evalBlrWord E (l'.map fun v => (v, (a + b) v)) := by
      simp [evalBlrWord, Pi.add_apply]
    have harg : evalBlrWord E (l'.map fun v => (v, a v))
          (evalBlrWord E (l'.map fun v => (v, b v)) E.state) =
        evalBlrWord E ((l'.map fun v => (v, a v)) ++ (l'.map fun v => (v, b v))) E.state := by
      simp [evalBlrWord, List.map_append, List.prod_append]
    rw [h1, h2, h3, mul_apply_eq_comp (blrNormL E u.1 u.2.val (a u)),
      mul_apply_eq_comp (blrNormL E u.1 u.2.val (b u)),
      mul_apply_eq_comp (blrNormL E u.1 u.2.val (a u + b u)),
      ← hcomm u (b u) l' a (l'.map fun v => (v, b v)), harg, blrNormL_add_word E u (a u) (b u),
      ← harg, ih]

private theorem blrOpList_zero (E : CommutingEmbedding Φ.blr V) (l : List (SuppIdx Φ)) :
    evalBlrWord E (l.map fun u => (u, (0 : ZMod p))) E.state = E.state := by
  induction l with
  | nil => simp [evalBlrWord]
  | cons u l' ih =>
    have h1 : evalBlrWord E ((u :: l').map fun v => (v, (0 : ZMod p))) =
        blrNormL E u.1 u.2.val 0 * evalBlrWord E (l'.map fun v => (v, 0)) := by
      simp [evalBlrWord]
    rw [h1, blrNormL_zero, one_mul, ih]

private theorem blrOpList_indicator_state [∀ i, DecidableEq (Q i)]
    (E : CommutingEmbedding Φ.blr V)
    {q : (∀ i : P, Q i) × ZMod p} (hq : q ∈ Φ.dist.support)
    (idxList : List (SuppIdx Φ)) (hnodup : idxList.Nodup) (hmem : ∀ u : SuppIdx Φ, u ∈ idxList) :
    evalBlrWord E (idxList.map fun u => (u, if u.2.val = q.fst u.1 then (1 : ZMod p) else 0))
        E.state =
      ZMod.stdAddChar q.snd • E.state := by
  have hprod_filter (l : List (SuppIdx Φ)) :
      evalBlrWord E (l.map fun u => (u, if u.2.val = q.fst u.1 then (1 : ZMod p) else 0)) =
        ((l.filter fun u => decide (u.2.val = q.fst u.1)).map
          fun u => blrNormL E u.1 (q.fst u.1) 1).prod := by
    induction l with
    | nil => simp [evalBlrWord]
    | cons u l' ih =>
      dsimp only [evalBlrWord] at ih ⊢
      simp only [List.map_cons, List.prod_cons, List.filter_cons]
      by_cases hu : u.2.val = q.fst u.1
      · simp only [hu, ↓reduceIte, decide_true, List.map_cons, List.prod_cons, ih]
      · simp only [hu, ↓reduceIte, decide_false, Bool.false_eq_true, blrNormL_zero, one_mul, ih]
  let fl : List (SuppIdx Φ) := idxList.filter fun u => decide (u.2.val = q.fst u.1)
  have hmap_nodup : (fl.map Sigma.fst).Nodup := by
    rw [List.nodup_map_iff_inj_on (hnodup.filter _)]
    rintro ⟨i₁, ⟨x₁, hx₁⟩⟩ hu ⟨i₂, ⟨x₂, hx₂⟩⟩ hv heq
    have hu' : x₁ = q.fst i₁ := of_decide_eq_true (List.mem_filter.mp hu).2
    have hv' : x₂ = q.fst i₂ := of_decide_eq_true (List.mem_filter.mp hv).2
    dsimp only at heq
    subst heq
    subst hu'
    subst hv'
    rfl
  have htoFinset : (fl.map Sigma.fst).toFinset = Finset.univ := by
    ext i
    simp only [Finset.mem_univ, iff_true, List.mem_toFinset, List.mem_map]
    exact ⟨⟨i, ⟨q.fst i, ⟨q, hq, rfl⟩⟩⟩,
      List.mem_filter.mpr ⟨hmem _, decide_eq_true rfl⟩, rfl⟩
  have heq_prod :
      evalBlrWord E (idxList.map fun u => (u, if u.2.val = q.fst u.1 then (1 : ZMod p) else 0)) =
        Finset.univ.noncommProd (fun i : P => blrNormL E i (q.fst i) 1)
          (fun _ _ _ _ hab => commute_blrNormL_blrNormL E hab _ _ _ _) := by
    rw [hprod_filter idxList, show (fl.map fun u => blrNormL E u.1 (q.fst u.1) 1) =
        (fl.map Sigma.fst).map fun i => blrNormL E i (q.fst i) 1 from by rw [List.map_map]; rfl,
      ← Finset.noncommProd_toFinset _ _ (fun _ _ _ _ hab => commute_blrNormL_blrNormL E hab _ _ _ _)
        hmap_nodup]
    exact Finset.noncommProd_congr htoFinset (fun _ _ => rfl) _
  rw [heq_prod]
  have h := blrNorm_eigen E hq 1 (fun _ => 1)
  have hR1 : Finset.univ.noncommProd (fun i : P => blrNormR E i (q.fst i) (1 - 1))
      (fun _ _ _ _ hab => commute_blrNormR_blrNormR E hab _ _ _ _) = 1 :=
    (Finset.noncommProd_congr rfl (fun i _ => by rw [sub_self, blrNormR_zero]) _).trans
      ((Finset.noncommProd_eq_pow_card _ _ _ 1 fun _ _ => rfl).trans (one_pow _))
  rwa [hR1, mul_one, one_mul] at h

end BLRCommuting

/-- If a generalized XOR game `Φ` over `𝔽_p` satisfies `Φ.value < 1`, then its `2k`-player
BLR-transformed game `Φ.blr` admits no commuting embedding over any complex vector space `V`
([BravermanMinzer2026]). -/
theorem no_commutingEmbedding_blr_of_value_lt_one {p : ℕ} [Fact p.Prime]
    {P : Type*} [Fintype P] [DecidableEq P] {Q : P → Type*} [∀ i, Finite (Q i)]
    (Φ : GeneralizedXORGame p P Q) (hval : Φ.value < 1)
    {V : Type*} [AddCommGroup V] [Module ℂ V] :
    IsEmpty (CommutingEmbedding Φ.blr V) := by
  classical
  have (i : P) : Fintype (Q i) := Fintype.ofFinite (Q i)
  refine ⟨fun E => ?_⟩
  let Idx := SuppIdx Φ
  let idxList : List Idx := (Finset.univ : Finset Idx).toList
  let Op (a : Idx → ZMod p) : V ≃ₗ[ℂ] V := evalBlrWord E (idxList.map fun u => (u, a u))
  let vProj (f : Idx → ZMod p) : V :=
    ∑ a : Idx → ZMod p, ZMod.stdAddChar (- ∑ u : Idx, a u * f u) • Op a E.state
  have hsum_vProj : ∑ f : Idx → ZMod p, vProj f = ((p : ℂ) ^ Fintype.card Idx) • E.state := by
    dsimp only [vProj]
    rw [Finset.sum_comm]
    have hterm (a : Idx → ZMod p) :
        (∑ f : Idx → ZMod p, ZMod.stdAddChar (- ∑ u : Idx, a u * f u) • Op a E.state) =
          if a = 0 then ((p : ℂ) ^ Fintype.card Idx) • E.state else 0 := by
      rw [← Finset.sum_smul, sum_stdAddChar_neg_dotProduct a]
      split_ifs with ha
      · subst ha
        rw [show Op 0 E.state = E.state from blrOpList_zero E idxList]
      · exact zero_smul _ _
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  obtain ⟨f, hvf_ne⟩ : ∃ f : Idx → ZMod p, vProj f ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : ((p : ℂ) ^ Fintype.card Idx) • E.state = 0 :=
      hsum_vProj.symm.trans (Finset.sum_eq_zero fun f _ => hall f)
    have hpow_ne : ((p : ℂ) ^ Fintype.card Idx) ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    exact E.state_ne_zero ((smul_eq_zero.mp h0).resolve_left hpow_ne)
  have hOp_vProj (b : Idx → ZMod p) :
      Op b (vProj f) = ZMod.stdAddChar (∑ u : Idx, b u * f u) • vProj f := by
    dsimp only [vProj]
    rw [map_sum, Finset.smul_sum]
    simp_rw [map_smul, show ∀ a, Op b (Op a E.state) = Op (b + a) E.state from
      fun a => blrOpList_add E idxList b a]
    refine Fintype.sum_equiv (Equiv.addLeft b) _ _ fun a => ?_
    change ZMod.stdAddChar (- ∑ u : Idx, a u * f u) • Op (b + a) E.state =
      ZMod.stdAddChar (∑ u : Idx, b u * f u) •
        (ZMod.stdAddChar (- ∑ u : Idx, (b + a) u * f u) • Op (b + a) E.state)
    rw [smul_smul, ← AddChar.map_add_eq_mul]
    congr 2
    have hadd : ∑ u : Idx, (b + a) u * f u = (∑ u : Idx, b u * f u) + ∑ u : Idx, a u * f u := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ => by simp only [Pi.add_apply, add_mul]
    rw [hadd]
    ring
  let strat : ∀ i : P, Q i → ZMod p := fun i x =>
    if hx : ∃ q ∈ Φ.dist.support, q.fst i = x then f ⟨i, ⟨x, hx⟩⟩ else 0
  obtain ⟨q, hq, hne⟩ := (Φ.value_lt_one_iff.mp hval) strat
  apply hne
  let bq : Idx → ZMod p := fun u => if u.2.val = q.fst u.1 then 1 else 0
  have hOp_bq_vProj : Op bq (vProj f) = ZMod.stdAddChar q.snd • vProj f := by
    dsimp only [vProj]
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul, blrOpList_add E idxList bq a, add_comm bq a, ← blrOpList_add E idxList a bq,
      blrOpList_indicator_state E hq idxList (Finset.nodup_toList _)
        (fun u => Finset.mem_toList.mpr (Finset.mem_univ u)),
      map_smul, smul_comm]
  have hsub0 : (ZMod.stdAddChar (∑ u : Idx, bq u * f u) - ZMod.stdAddChar q.snd) • vProj f = 0 := by
    rw [sub_smul, (hOp_vProj bq).symm.trans hOp_bq_vProj, sub_self]
  have hsum_eq : ∑ u : Idx, bq u * f u = q.snd :=
    ZMod.injective_stdAddChar (sub_eq_zero.mp ((smul_eq_zero.mp hsub0).resolve_right hvf_ne))
  rw [← hsum_eq, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : ∃ q' ∈ Φ.dist.support, q'.fst i = q.fst i := ⟨q, hq, rfl⟩
  dsimp only [strat, bq]
  rw [dite_eq_left hi, Finset.sum_eq_single ⟨q.fst i, hi⟩]
  · simp only [↓reduceIte, one_mul]
  · intro y _ hy
    simp only [show y.val ≠ q.fst i from fun h => hy (Subtype.ext h), ↓reduceIte, zero_mul]
  · exact fun hmem => absurd (Finset.mem_univ _) hmem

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

