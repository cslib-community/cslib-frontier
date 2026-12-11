/-
Copyright (c) 2026 Josh Liebow-Feeser, Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser, Daniel M. Borkhus
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.SigmaPiSigma
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Foundations.Combinatorics.SmallSubsets
import CslibFrontier.Foundations.Data.BitString.ZModTwo
import CslibFrontier.Foundations.Data.Nat.Choose.Sum
import CslibFrontier.Foundations.LinearAlgebra.FiniteCount
import CslibFrontier.Foundations.LinearAlgebra.FinrankMap
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Multiplying by a `ΠΣ` circuit of large rank

A nonzero `ΠΣ` circuit `f = ∏ L_j` over `𝔽₂` is the indicator of the affine subspace
`A = {L_1 = ⋯ = L_s = 1}` of the cube. Multiplying by `f` only sees the restriction to `A`, and
`A` has an affine parametrisation by a cube of dimension at most `n - rank f`, under which
functions of degree at most `k` pull back to functions of degree at most `k`. Hence multiplication
by `f` maps the functions of degree at most `k` onto a space of dimension at most the number of
sets of at most `k` of `n - rank f` coordinates (`PiSigma.finrank_map_mulLeft_lowDegree_le`).

This is the per-circuit constraint count in the proof of Lemma 3.6 of
[AlekseevGryaznovItsyksonPitassiRobereTzameret2026] (p. 21), where the affine subspace is written
as `{a + A z}`. Here the parametrisation comes from a basis of the kernel of the matrix of linear
parts of the forms; its dimension is at most `n - rank f` because, `f` being nonzero, a relation
among the linear parts gives the same relation among the functions `L_j + 1`.

Adding these costs over a finite set `S` of circuits of rank at least `r` gives common annihilators:
if `L` is a linear map on a space `U` of functions of degree at most `k` and the rank of `L` exceeds
`|S|` times the cost of one circuit, some `f ∈ U` with `L f ≠ 0` annihilates every circuit in `S`.
This is Lemma 4.7 of the source (`Cslib.Logic.PL.SemanticPC.exists_annihilator_of_le_rank`), stated
over any such `U`; with the pigeon-linear functions and the identity it is the counting step of
Lemma 3.6.

## Main results

* `Cslib.Logic.PL.SemanticPC.PiSigma.finrank_map_mulLeft_lowDegree_le`.
* `Cslib.Logic.PL.SemanticPC.exists_annihilator_of_finrank_map_le`: Lemma 4.8, the common
  annihilator.
* `Cslib.Logic.PL.SemanticPC.exists_annihilator_of_le_rank`,
  `Cslib.Logic.PL.SemanticPC.exists_annihilator_of_two_mul_choose_lt`: the two forms of Lemma 4.7.

## References

* [Y. Alekseev, S. Gryaznov, D. Itsykson, T. Pitassi, R. Robere, I. Tzameret, *Hard Instances for
  Strong Semantic Proof Systems*][AlekseevGryaznovItsyksonPitassiRobereTzameret2026],
  proof of Lemma 3.6 (pp. 21–22), Lemma 4.7 and Lemma 4.8.
-/

@[expose] public section

namespace Cslib.Logic.PL.SemanticPC

open Finset Module Matrix Cslib.BitString

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The bits of a point of the cube, read as a vector over `𝔽₂`. -/
def bits (x : V → Bool) : V → ZMod 2 := fun v => bitVal (ZMod 2) (x v)

omit [Fintype V] [DecidableEq V] in
private theorem bits_injective : Function.Injective (bits (V := V)) :=
  fun _ _ h => funext fun v => bitVal_zmod_two_injective (congrFun h v)

/-- The linear part of an affine form, as a vector over `𝔽₂`. -/
def AffineForm.row (L : AffineForm V) : V → ZMod 2 := fun v => if v ∈ L.support then 1 else 0

theorem AffineForm.eval_eq_dotProduct (L : AffineForm V) (x : V → Bool) :
    L.eval x = L.row ⬝ᵥ bits x + L.const := by
  simp only [AffineForm.eval, AffineForm.row, dotProduct, bits, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_mem, univ_inter]

/-- The matrix of linear parts of the forms of a `ΠΣ` circuit. -/
def PiSigma.mat (f : PiSigma V) : Matrix (Fin f.length) V (ZMod 2) := fun j => (f.get j).row

/-- A point lies in the affine subspace of a `ΠΣ` circuit exactly when the linear parts take the
prescribed values. -/
theorem PiSigma.eval_eq_one_iff (f : PiSigma V) (x : V → Bool) :
    f.eval x = 1 ↔ f.mat *ᵥ bits x = fun j => 1 + (f.get j).const := by
  have key : ∀ a c : ZMod 2, a + c = 1 ↔ a = 1 + c := by decide
  rw [PiSigma.eval_eq_one_iff_forall, funext_iff]
  constructor
  · intro h j
    have := h _ (List.get_mem f j)
    rw [AffineForm.eval_eq_dotProduct, key] at this
    exact this
  · intro h L hL
    obtain ⟨j, rfl⟩ := List.get_of_mem hL
    rw [AffineForm.eval_eq_dotProduct, key]
    exact h j

omit [Fintype V] in
/-- **Rank against the matrix of linear parts.** For a nonzero `ΠΣ` circuit, a relation among the
linear parts is a relation among the functions `L + 1`, so its rank is at most the rank of the
matrix of linear parts. -/
theorem PiSigma.rank_le_rank_mat [Finite V] (f : PiSigma V) (hf : f.eval ≠ 0) :
    f.rank ≤ Matrix.rank f.mat := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨a, ha⟩ : ∃ a, f.eval a ≠ 0 := by
    by_contra h; push Not at h; exact hf (funext h)
  have ha1 := eq_one_of_ne_zero _ ha
  let g : Fin f.length → (V → Bool) → ZMod 2 := fun j => (f.get j).eval + 1
  let μ := Fintype.linearCombination (ZMod 2) g
  let ν := (f.mat)ᵀ.mulVecLin
  -- The rank of `f` is the dimension of the range of `μ`.
  have hspan : Submodule.span (ZMod 2) {h | ∃ L ∈ f, h = L.eval + 1} = LinearMap.range μ := by
    rw [Fintype.range_linearCombination]
    congr 1
    ext h
    simp only [Set.mem_ofPred_eq, Set.mem_range, g]
    constructor
    · rintro ⟨L, hL, rfl⟩
      obtain ⟨j, rfl⟩ := List.get_of_mem hL
      exact ⟨j, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨_, List.get_mem f j, rfl⟩
  have hrank : f.rank = finrank (ZMod 2) (LinearMap.range μ) := by
    simp only [PiSigma.rank, hf, ↓reduceIte]
    rw [hspan]
  -- Relations among the linear parts are relations among the `L + 1`.
  have hker : LinearMap.ker ν ≤ LinearMap.ker μ := by
    intro c hc
    rw [LinearMap.mem_ker] at hc ⊢
    have hvec : c ᵥ* f.mat = 0 := by
      rw [← mulVec_transpose]; exact hc
    have hval (x : V → Bool) :
        μ c x = ∑ j, c j * ((f.get j).const + 1) := by
      simp only [μ, g, Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply,
        Pi.add_apply, Pi.one_apply, smul_eq_mul, AffineForm.eval_eq_dotProduct]
      have hdot : ∑ j, c j * ((f.get j).row ⬝ᵥ bits x) = c ⬝ᵥ (f.mat *ᵥ bits x) := rfl
      rw [show (∑ j, c j * ((f.get j).row ⬝ᵥ bits x + (f.get j).const + 1)) =
          ∑ j, c j * ((f.get j).row ⬝ᵥ bits x) + ∑ j, c j * ((f.get j).const + 1) by
        rw [← Finset.sum_add_distrib]; congr 1; funext j; ring]
      rw [hdot, dotProduct_mulVec, hvec, zero_dotProduct, zero_add]
    -- At `a`, every `L + 1` vanishes.
    have h0 : μ c a = 0 := by
      have heach (j : Fin f.length) : (f.get j).eval a + 1 = 0 := by
        have := (PiSigma.eval_eq_one_iff f a).mp ha1
        rw [AffineForm.eval_eq_dotProduct]
        have hj := congrFun this j
        change f.mat j ⬝ᵥ bits a = _ at hj
        change (f.get j).row ⬝ᵥ bits a + (f.get j).const + 1 = 0
        rw [show f.mat j = (f.get j).row from rfl] at hj
        rw [hj]
        rw [show (1 : ZMod 2) + (f.get j).const + (f.get j).const + 1 =
            ((f.get j).const + (f.get j).const) + (1 + 1) by ring,
          CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero]
      simp only [μ, g, Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
      exact Finset.sum_eq_zero fun j _ => by
        rw [show ((f.get j).eval + 1) a = (f.get j).eval a + 1 from rfl, heach, mul_zero]
    funext x
    rw [hval x, ← hval a, h0]; rfl
  -- Compare ranks through rank–nullity on the common domain.
  have h1 := LinearMap.finrank_range_add_finrank_ker μ
  have h2 := LinearMap.finrank_range_add_finrank_ker ν
  have h3 := Submodule.finrank_mono hker
  have h4 : finrank (ZMod 2) (LinearMap.range ν) = Matrix.rank f.mat := by
    rw [← rank_transpose, ← finrank_range_mulVecLin]
  omega

omit [DecidableEq V] in
/-- **Multiplying by a `ΠΣ` circuit has small rank on low-degree functions.** Multiplication by
`f` maps the functions of degree at most `k` onto a space of dimension at most the number of sets
of at most `k` of `n - rank f` coordinates. -/
theorem PiSigma.finrank_map_mulLeft_lowDegree_le (f : PiSigma V) (k : ℕ) :
    finrank (ZMod 2) ((lowDegree (ZMod 2) V k).map (LinearMap.mulLeft (ZMod 2) f.eval)) ≤
      #{T : Finset (Fin (Fintype.card V - f.rank)) | #T ≤ k} := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_cases hf : f.eval = 0
  · have : (lowDegree (ZMod 2) V k).map (LinearMap.mulLeft (ZMod 2) f.eval) = ⊥ := by
      rw [eq_bot_iff]
      rintro _ ⟨q, -, rfl⟩
      simp [hf]
    rw [this, finrank_bot]; exact Nat.zero_le _
  obtain ⟨a, ha⟩ : ∃ a, f.eval a ≠ 0 := by
    by_contra h; push Not at h; exact hf (funext h)
  have ha1 := eq_one_of_ne_zero _ ha
  -- The kernel of the matrix of linear parts and its dimension.
  set Kr := LinearMap.ker f.mat.mulVecLin with hKr
  set d := finrank (ZMod 2) Kr with hd
  have hdle : d ≤ Fintype.card V - f.rank := by
    have h1 := Matrix.rank_add_finrank_ker_mulVecLin f.mat
    have h2 := f.rank_le_rank_mat hf
    rw [← hKr, ← hd] at h1
    omega
  let bK := Module.finBasis (ZMod 2) Kr
  -- The affine parametrisation of `{f = 1}` by the cube of dimension `d`.
  let φ : (Fin d → Bool) → V → Bool := fun z v =>
    bitEquiv (bits a v + ∑ i, bitVal (ZMod 2) (z i) * (bK i : V → ZMod 2) v)
  have hbitsφ (z : Fin d → Bool) (v : V) :
      bits (φ z) v = bits a v + ∑ i, bitVal (ZMod 2) (z i) * (bK i : V → ZMod 2) v := by
    simp only [bits, φ, ← bitEquiv_symm_apply, RingEquiv.symm_apply_apply]
  -- Every point of `{f = 1}` is reached.
  have hsurj (x : V → Bool) (hx : f.eval x ≠ 0) : ∃ z, φ z = x := by
    have hx1 := eq_one_of_ne_zero _ hx
    have hmem : bits x - bits a ∈ Kr := by
      rw [hKr, LinearMap.mem_ker, map_sub, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
        (PiSigma.eval_eq_one_iff f x).mp hx1, (PiSigma.eval_eq_one_iff f a).mp ha1, sub_self]
    let w : Kr := ⟨bits x - bits a, hmem⟩
    refine ⟨fun i => bitEquiv (bK.repr w i), bits_injective (funext fun v => ?_)⟩
    rw [hbitsφ]
    simp only [← bitEquiv_symm_apply, RingEquiv.symm_apply_apply]
    have hsum := congrArg (fun u : Kr => (u : V → ZMod 2) v) (bK.sum_repr w)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at hsum
    rw [hsum]
    simp [w]
  -- Pulling back along `φ` preserves degree at most `k`.
  let C := LinearMap.funLeft (ZMod 2) (ZMod 2) φ
  have hdeg : (lowDegree (ZMod 2) V k).map C ≤ lowDegree (ZMod 2) (Fin d) k := by
    rw [Submodule.map_le_iff_le_comap, lowDegree, Submodule.span_le]
    rintro _ ⟨S, hS, rfl⟩
    change monomial (ZMod 2) S ∘ φ ∈ lowDegree (ZMod 2) (Fin d) k
    let h : V → (Fin d → Bool) → ZMod 2 := fun v =>
      (fun _ => bits a v) +
        ∑ i, (bK i : V → ZMod 2) v • fun z : Fin d → Bool => bitVal (ZMod 2) (z i)
    have hprod : monomial (ZMod 2) S ∘ φ = ∏ v ∈ S, h v := by
      funext z
      rw [Function.comp_apply, monomial, Finset.prod_apply]
      apply Finset.prod_congr rfl
      intro v _
      rw [show bitVal (ZMod 2) (φ z v) = bits (φ z) v from rfl, hbitsφ]
      simp only [h, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      congr 1
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hprod]
    refine lowDegree_mono (show #S * 1 ≤ k by simpa using hS)
      (prod_mem_lowDegree (a := 1) S fun v _ => ?_)
    refine Submodule.add_mem _ (const_mem_lowDegree 1 _) (sum_mem_lowDegree _ fun i _ => ?_)
    exact Submodule.smul_mem _ _ (bitVal_mem_lowDegree (R := ZMod 2) i)
  -- Multiplication by `f` vanishes wherever the pull-back does.
  have hker (q : (V → Bool) → ZMod 2) (_ : q ∈ lowDegree (ZMod 2) V k) (hq : C q = 0) :
      LinearMap.mulLeft (ZMod 2) f.eval q = 0 := by
    funext x
    simp only [LinearMap.mulLeft_apply, Pi.mul_apply, Pi.zero_apply]
    by_cases hx : f.eval x = 0
    · rw [hx, zero_mul]
    · obtain ⟨z, rfl⟩ := hsurj x hx
      have := congrFun hq z
      simp only [C, LinearMap.funLeft_apply, Pi.zero_apply] at this
      rw [this, mul_zero]
  -- Multiplication by `f` loses no more than `C` does: its kernel on the low-degree functions is
  -- at least as large.
  have hmap : finrank (ZMod 2)
      ((lowDegree (ZMod 2) V k).map (LinearMap.mulLeft (ZMod 2) f.eval)) ≤
      finrank (ZMod 2) ((lowDegree (ZMod 2) V k).map C) := by
    have h1 := Cslib.ForMathlib.LinearMap.finrank_map_add_finrank_inf_ker
      (LinearMap.mulLeft (ZMod 2) f.eval) (lowDegree (ZMod 2) V k)
    have h2 := Cslib.ForMathlib.LinearMap.finrank_map_add_finrank_inf_ker C
      (lowDegree (ZMod 2) V k)
    have h3 := Submodule.finrank_mono (show lowDegree (ZMod 2) V k ⊓ LinearMap.ker C ≤
      lowDegree (ZMod 2) V k ⊓ LinearMap.ker (LinearMap.mulLeft (ZMod 2) f.eval) from
        fun q hq => ⟨hq.1, LinearMap.mem_ker.mpr (hker q hq.1 (LinearMap.mem_ker.mp hq.2))⟩)
    omega
  calc finrank (ZMod 2) ((lowDegree (ZMod 2) V k).map (LinearMap.mulLeft (ZMod 2) f.eval))
      ≤ finrank (ZMod 2) ((lowDegree (ZMod 2) V k).map C) := hmap
    _ ≤ finrank (ZMod 2) (lowDegree (ZMod 2) (Fin d) k) := Submodule.finrank_mono hdeg
    _ ≤ #{T : Finset (Fin d) | #T ≤ k} := finrank_lowDegree_le k
    _ ≤ #{T : Finset (Fin (Fintype.card V - f.rank)) | #T ≤ k} :=
        card_filter_card_le_mono hdle k

/-- The rank of a linear map into a finite product is at most the sum of the ranks of its
components. -/
private theorem finrank_range_pi_le {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    [Module.Finite K M] {ι N : Type*} [Fintype ι] [AddCommGroup N] [Module K N]
    (g : ι → M →ₗ[K] N) :
    finrank K (LinearMap.range (LinearMap.pi g)) ≤
      ∑ i, finrank K (LinearMap.range (g i)) := by
  have hmem (x : LinearMap.range (LinearMap.pi g)) (i : ι) :
      x.val i ∈ LinearMap.range (g i) := by
    obtain ⟨m, hm⟩ := x.property
    exact ⟨m, congrFun hm i⟩
  let φ : LinearMap.range (LinearMap.pi g) →ₗ[K] ∀ i, LinearMap.range (g i) :=
    { toFun := fun x i => ⟨x.val i, hmem x i⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hφ : Function.Injective φ := fun x y h =>
    Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))
  exact (LinearMap.finrank_le_finrank_of_injective hφ).trans_eq (finrank_pi_fintype K)

omit [Fintype V] [DecidableEq V] in
/-- **The common annihilator**, Lemma 4.8 of [AlekseevGryaznovItsyksonPitassiRobereTzameret2026],
for any finite set `S` of functions. Let `U` be a space of functions and `L` a linear map on `U`,
and let the multiples by `U` of every function in `S` span a space of dimension at most `c`. If the
rank of `L` exceeds `|S| c`, then some `f ∈ U` with `L f ≠ 0` annihilates every function in `S`.
Each function of `S` imposes at most `c` linear conditions. The source applies this to the errors
`T + a_T` of approximations of product terms, with `U` the functions of degree at most `k`. -/
theorem exists_annihilator_of_finrank_map_le [Finite V]
    {U : Submodule (ZMod 2) ((V → Bool) → ZMod 2)}
    {W : Type*} [AddCommGroup W] [Module (ZMod 2) W] (L : U →ₗ[ZMod 2] W)
    (S : Finset ((V → Bool) → ZMod 2)) {c : ℕ}
    (hS : ∀ g ∈ S, finrank (ZMod 2) (U.map (LinearMap.mulLeft (ZMod 2) g)) ≤ c)
    (h : #S * c < finrank (ZMod 2) (LinearMap.range L)) :
    ∃ f : U, L f ≠ 0 ∧ ∀ g ∈ S, g * (f : (V → Bool) → ZMod 2) = 0 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let φ (g : S) : U →ₗ[ZMod 2] (V → Bool) → ZMod 2 :=
    (LinearMap.mulLeft (ZMod 2) g.val).comp U.subtype
  have hcost (g : S) : finrank (ZMod 2) (LinearMap.range (φ g)) ≤ c := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
    exact hS g.val g.property
  have hrank : finrank (ZMod 2) (LinearMap.range (LinearMap.pi φ)) ≤ #S * c :=
    (finrank_range_pi_le φ).trans <| (sum_le_sum fun g _ => hcost g).trans_eq <| by
      rw [sum_const, card_univ, Fintype.card_coe, smul_eq_mul]
  -- the common annihilators are not all in the kernel of `L`
  have hker : ¬LinearMap.ker (LinearMap.pi φ) ≤ LinearMap.ker L := fun hle => by
    have h₁ := (LinearMap.pi φ).finrank_range_add_finrank_ker
    have h₂ := L.finrank_range_add_finrank_ker
    have h₃ := Submodule.finrank_mono hle
    omega
  obtain ⟨f, hf, hLf⟩ := not_le_iff_exists_mem_notMem.1 hker
  exact ⟨f, hLf, fun g hg => congrFun (LinearMap.mem_ker.1 hf) ⟨g, hg⟩⟩

omit [DecidableEq V] in
/-- **Lemma 4.7** of [AlekseevGryaznovItsyksonPitassiRobereTzameret2026], the annihilator count.
Let `S` be a finite set of functions computed by `ΠΣ` circuits of rank at least `r` on `n`
variables, `U` a space of functions of degree at most `k`, and `L` a linear map on `U` whose rank
exceeds `|S|` times the number of sets of at most `k` of `n - r` coordinates. Then some `f ∈ U`
with `L f ≠ 0` annihilates every function in `S`. The source takes for `U` all functions of degree
at most `k`. -/
theorem exists_annihilator_of_le_rank {k r : ℕ} (S : Finset ((V → Bool) → ZMod 2))
    (hS : ∀ g ∈ S, ∃ T : PiSigma V, T.eval = g ∧ r ≤ T.rank)
    {U : Submodule (ZMod 2) ((V → Bool) → ZMod 2)} (hU : U ≤ lowDegree (ZMod 2) V k)
    {W : Type*} [AddCommGroup W] [Module (ZMod 2) W] (L : U →ₗ[ZMod 2] W)
    (h : #S * #{T : Finset (Fin (Fintype.card V - r)) | #T ≤ k} <
      finrank (ZMod 2) (LinearMap.range L)) :
    ∃ f : U, L f ≠ 0 ∧ ∀ g ∈ S, g * (f : (V → Bool) → ZMod 2) = 0 := by
  refine exists_annihilator_of_finrank_map_le L S (fun g hg => ?_) h
  obtain ⟨T, rfl, hr⟩ := hS g hg
  exact (Submodule.finrank_mono (Submodule.map_mono hU)).trans <|
    (T.finrank_map_mulLeft_lowDegree_le k).trans
      (card_filter_card_le_mono (Nat.sub_le_sub_left hr _) k)

omit [DecidableEq V] in
/-- The second form of **Lemma 4.7** of [AlekseevGryaznovItsyksonPitassiRobereTzameret2026]: for
`3 k ≤ n - r` it suffices that the rank of `L` exceeds `2 |S| C(n - r, k)`. -/
theorem exists_annihilator_of_two_mul_choose_lt {k r : ℕ} (hk : 3 * k ≤ Fintype.card V - r)
    (S : Finset ((V → Bool) → ZMod 2))
    (hS : ∀ g ∈ S, ∃ T : PiSigma V, T.eval = g ∧ r ≤ T.rank)
    {U : Submodule (ZMod 2) ((V → Bool) → ZMod 2)} (hU : U ≤ lowDegree (ZMod 2) V k)
    {W : Type*} [AddCommGroup W] [Module (ZMod 2) W] (L : U →ₗ[ZMod 2] W)
    (h : 2 * #S * (Fintype.card V - r).choose k < finrank (ZMod 2) (LinearMap.range L)) :
    ∃ f : U, L f ≠ 0 ∧ ∀ g ∈ S, g * (f : (V → Bool) → ZMod 2) = 0 := by
  refine exists_annihilator_of_le_rank S hS hU L (lt_of_le_of_lt ?_ h)
  rw [card_filter_card_le_eq_sum_choose, Fintype.card_fin, Nat.mul_comm 2, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (sum_range_choose_le_two_mul_choose hk)

end Cslib.Logic.PL.SemanticPC
