/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.Fourier.Product
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Probability.Fooling.ModCompositePolyPRG.FourierGrowth.ModLowDegree
import CslibFrontier.Probability.Fooling.ModCompositePolyPRG.FourierGrowth.DerivativeStep
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Modulus reduction, domain reduction, and modular Fourier growth bounds

Combines the algebraic derivative decomposition (`ModLowDegree`) and the one-step derivative-graded
Fourier bound (`DerivativeStep`) to establish the exponential-in-`k` level-`k` Fourier `L₁` growth
bounds for low-degree modular polynomials following the public ECCC TR26-251 abstract of Lee,
Lovett, Nareddy, and Viola [LeeLovettNareddyViola2026]:

1. **Modulus reduction (`levelOneNorm_modulus_reduction`):** inductively applies
   `levelOneNorm_step_le` `d` times to peel off `d` directional derivatives and invoke
   `iterDeriv_eq_const_add_mul_modLowDegree`, passing from modulus `m = p * m'` (`p = m.minFac`)
   to modulus `m'` at cost `(2 ^ d * p) ^ k`.
2. **Domain reduction (`truncMod`, `levelOneNorm_domain_reduction`):** lifts `P : (ι → ZMod r) →
   ZMod m` (`2 ≤ r < p = m.minFac`) to `ι → ZMod p` via the truncated coordinate embedding
   `truncMod p r` with a random `ZMod r`-shift. By Parseval on `ZMod p`
   (`exists_freq_truncMod_norm_ge`), each nonzero `a : ZMod r` transfers to a nonzero `b : ZMod p`
   with 1D transfer norm at least `1 / p`, giving
   `L_{1,k}(Poly(r, m, d)) ≤ (p * (r - 1)) ^ k * L_{1,k}(Poly(p, m, d * (p - 1)))`.
3. **Strong induction and Boolean specialization (`levelOneNorm_modLowDegree_le`,
   `levelOneNorm_bool_lowDegree_le`):** proves the two-part inductive invariant
   `B(p, m, d) ≤ 2 ^ (2 * m * (m / p) * d)` and `B(r, m, d) ≤ 2 ^ (2 * m ^ 2 * d)` by strong
   induction on `m ≥ 2`, then specializes to `r = 2` on the Boolean cube via `zmodChi_two_eq_chi`.

## Implementation notes

* The 1D Fourier transfer coefficient `truncModTransfer p r a b` for `u ↦ e_r(a * truncMod p r u)`
  is factored once and shared across `exists_freq_truncMod_norm_ge`,
  `zmodFourierCoeff_truncMod_shift_avg`, and `levelOneNorm_domain_reduction`.
* The strong-induction hypothesis is packaged in the private `Prop`-valued structure
  `ModFourierGrowthBound` (with fields `at_minFac` and `of_le_minFac`), avoiding inline `haveI` in
  theorem statements and eliminating anonymous tuple projections on the induction hypothesis.

## Main definitions

* `Cslib.Probability.ModCompositePolyPRG.truncMod`: truncated coordinate embedding
  `ZMod p → ZMod r`.

## Main results

* `Cslib.Probability.ModCompositePolyPRG.levelOneNorm_modulus_reduction`: Fourier modulus reduction
  from `m = p * m'` to `m'`.
* `Cslib.Probability.ModCompositePolyPRG.sum_stdAddChar_truncMod`: character sum of `truncMod`.
* `Cslib.Probability.ModCompositePolyPRG.levelOneNorm_domain_reduction`: Fourier domain reduction
  from alphabet `r < m.minFac` to `m.minFac`.
* `Cslib.Probability.ModCompositePolyPRG.levelOneNorm_modLowDegree_le`: general `L_{1,k}` Fourier
  growth bound `(2 ^ (2 * m ^ 2 * d)) ^ k`.
* `Cslib.Probability.ModCompositePolyPRG.zmodChi_two_eq_chi`: agreement between `zmodPiChar` on
  `ZMod 2` and `Cslib.BitString.chi`.
* `Cslib.Probability.ModCompositePolyPRG.levelOneNorm_bool_lowDegree_le`: Boolean-cube Fourier
  growth bound for `lowDegree (ZMod m) ι d`.

## References

* [C. H. Lee, S. Lovett, T. Nareddy, E. Viola, *Pseudorandom Bits for Low-Degree Modular
  Polynomials*][LeeLovettNareddyViola2026], ECCC TR26-251 (2026).
-/

public section

namespace Cslib.Probability.ModCompositePolyPRG

open Finset Cslib.Fourier
open Cslib.BitString hiding fourierCoeff
open scoped BigOperators ComplexConjugate

/-! ### 1. Coordinate relabelling, nested splicing, and Fourier modulus reduction -/

private theorem sum_stdAddChar_mul (r : ℕ) [NeZero r] (a : ZMod r) :
    ∑ x : ZMod r, ZMod.stdAddChar (a * x) = if a = 0 then (r : ℂ) else 0 := by
  simpa only [mul_comm a, ZMod.card, Nat.cast_ite, Nat.cast_zero] using
    AddChar.sum_mulShift a (ZMod.isPrimitive_stdAddChar r)

private theorem iterAddDeriv_cast {G A : Type*} [AddCommMonoid G] [AddCommGroup A] {k₁ k₂ : ℕ}
    (h : k₁ = k₂) (y : Fin k₁ → G) (f : G → A) (x : G) :
    iterAddDeriv (y ∘ finCongr h.symm) f x = iterAddDeriv y f x := by
  subst h
  rfl

section NestedSplice

variable {ι : Type*} [DecidableEq ι]

/-- Relabelling coordinates by an equivalence preserves `levelL1`. -/
private theorem levelOneNorm_comp_equiv [Fintype ι] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (r : ℕ) [NeZero r] (e : ι ≃ κ) (F : (κ → ZMod r) → ℂ) (k : ℕ) :
    levelL1 (fun x : ι → ZMod r => F (x ∘ e.symm)) k = levelL1 F k := by
  let ef : (ι → ZMod r) ≃+ (κ → ZMod r) :=
    { toFun x := x ∘ e.symm
      invFun y := y ∘ e
      left_inv x := funext fun i => by simp
      right_inv y := funext fun j => by simp
      map_add' _ _ := rfl }
  have hcoeff (α : ι → ZMod r) :
      fourierCoeff (fun x => F (x ∘ e.symm)) (zmodPiChar α) =
        fourierCoeff F (zmodPiChar (ef α)) := by
    refine (fourierCoeff_comp_addEquiv ef F (zmodPiChar α)).trans
      (congrArg _ <| DFunLike.ext _ _ fun y => ?_)
    simp only [AddChar.compAddMonoidHom_apply, AddEquiv.coe_toAddMonoidHom, zmodPiChar_apply]
    congr 1
    exact Fintype.sum_equiv e _ _ fun i => by
      change α i * y (e i) = α (e.symm (e i)) * y (e i)
      rw [e.symm_apply_apply]
  have hsupp (α : ι → ZMod r) : #(freqSupp (ef α)) = #(freqSupp α) := by
    refine Finset.card_bij (fun j _ => e.symm j) ?_ (fun _ _ _ _ h => e.symm.injective h) ?_
    · intro j hj
      have h : ef α j ≠ 0 := mem_freqSupp.1 hj
      exact mem_freqSupp.2 h
    · intro i hi
      refine ⟨e i, mem_freqSupp.2 ?_, e.symm_apply_apply i⟩
      change α (e.symm (e i)) ≠ 0
      simpa using mem_freqSupp.1 hi
  simp only [levelL1_eq_sum, Finset.sum_filter]
  exact Fintype.sum_equiv ef.toEquiv
    (fun α => if #(freqSupp α) = k then
      ‖fourierCoeff (fun x => F (x ∘ e.symm)) (zmodPiChar α)‖ else 0)
    (fun β => if #(freqSupp β) = k then ‖fourierCoeff F (zmodPiChar β)‖ else 0)
    fun α => by
      change _ = if #(freqSupp (ef α)) = k then ‖fourierCoeff F (zmodPiChar (ef α))‖ else 0
      rw [hcoeff α, hsupp α]

/-- Union of a restricted coordinate set `I` with a further subset `J` of its complement. -/
private def nestedSpliceFinset (I : Finset ι) (J : Finset {i // i ∉ I}) : Finset ι :=
  I ∪ J.map (Function.Embedding.subtype _)

private theorem mem_nestedSpliceFinset_of_notMem (I : Finset ι) (J : Finset {i // i ∉ I})
    {i : ι} (hI : i ∉ I) :
    i ∈ nestedSpliceFinset I J ↔ (⟨i, hI⟩ : {i // i ∉ I}) ∈ J := by
  simp [nestedSpliceFinset, hI]

/-- Equivalence identifying the complement of `J` inside `{i // i ∉ I}` with the complement of
`nestedSpliceFinset I J` inside `ι`. -/
private def nestedSpliceEquiv (I : Finset ι) (J : Finset {i // i ∉ I}) :
    {j : {i // i ∉ I} // j ∉ J} ≃ {i : ι // i ∉ nestedSpliceFinset I J} where
  toFun a :=
    ⟨a.val.val, fun h => a.property ((mem_nestedSpliceFinset_of_notMem I J a.val.property).1 h)⟩
  invFun b := ⟨⟨b.val, fun hI => b.property (mem_union_left _ hI)⟩,
    fun hJ => b.property ((mem_nestedSpliceFinset_of_notMem I J _).2 hJ)⟩
  left_inv _ := rfl
  right_inv _ := rfl

end NestedSplice

/-- **Modulus reduction for Fourier growth** (original clean-room proof after the abstract of
[LeeLovettNareddyViola2026]):
for `m = p * m'` (`2 ≤ m`, `p = m.minFac`, `1 ≤ m'`), if every
`R ∈ modLowDegree p m' κ (d * (p - 1))` (over any finite coordinate type `κ`) satisfies
`levelL1 (fun x => ZMod.stdAddChar (R x)) k ≤ B₀ ^ k` with `1 ≤ B₀`, then every
`P ∈ modLowDegree p m ι d` satisfies
`levelL1 (fun x => ZMod.stdAddChar (P x)) k ≤ (2 ^ d * p * B₀) ^ k`. -/
theorem levelOneNorm_modulus_reduction.{u} {m p m' : ℕ} [NeZero m] [NeZero p] [NeZero m']
    (hm : 2 ≤ m) (hp : p = m.minFac) (hmp : m = p * m') {d : ℕ} {B₀ : ℝ} (hB₀ : 1 ≤ B₀)
    (hbase : ∀ (κ : Type u) [Fintype κ] [DecidableEq κ] (R : (κ → ZMod p) → ZMod m'),
      R ∈ modLowDegree p m' κ (d * (p - 1)) → ∀ k,
        levelL1 (fun x => ZMod.stdAddChar (R x)) k ≤ B₀ ^ k)
    {ι : Type u} [Fintype ι] [DecidableEq ι] {P : (ι → ZMod p) → ZMod m}
    (hP : P ∈ modLowDegree p m ι d) (k : ℕ) :
    levelL1 (fun x => ZMod.stdAddChar (P x)) k ≤ (2 ^ d * (p : ℝ) * B₀) ^ k := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hp ▸ Nat.minFac_prime (by omega)).two_le
  -- Recurrence `C (t + 1) = (p - 1) + 2 * C t` starting from `C 0 = B₀`.
  let C (t : ℕ) : ℝ := 2 ^ t * B₀ + (2 ^ t - 1) * ((p : ℝ) - 1)
  have hC_nonneg (t : ℕ) : 0 ≤ C t := by
    have : (1 : ℝ) ≤ 2 ^ t := one_le_pow₀ (by norm_num)
    nlinarith
  have hC_succ (t : ℕ) : ((p : ℝ) - 1) + 2 * C t = C (t + 1) := by
    simp only [C, pow_succ']
    ring
  -- Induct on `t ≤ d`: any `(d - t)`-th derivative of `P` restricted outside `I` has base `C t`.
  have hind : ∀ t ≤ d, ∀ (I : Finset ι) (y : Fin (d - t) → ι → ZMod p)
      (z : ι → ZMod p) (w : I → ZMod p) (k : ℕ),
      levelL1 (fun x' : {i // i ∉ I} → ZMod p =>
        ZMod.stdAddChar (iterAddDeriv y P (spliceFinset I w x' + z))) k ≤ (C t) ^ k := by
    intro t
    induction t with
    | zero =>
      intro _ I y z w k
      obtain ⟨c, R, hR, hReq⟩ := iterDeriv_eq_const_add_mul_modLowDegree hm hp hmp hP y z
      have hC0 : C 0 = B₀ := by simp [C]
      have hphase :
          (fun x' : {i // i ∉ I} → ZMod p =>
            (ZMod.stdAddChar (iterAddDeriv y P (spliceFinset I w x' + z)) : ℂ)) =
            fun x' => ZMod.stdAddChar c * ZMod.stdAddChar (R (spliceFinset I w x')) :=
        funext fun x' => by rw [hReq, AddChar.map_add_eq_mul, stdAddChar_mul_liftMod hmp]
      rw [hC0, hphase, levelL1_const_mul, AddChar.norm_apply, one_mul]
      exact hbase {i // i ∉ I} _ (spliceFinset_mem_modLowDegree I w hR) k
    | succ t ih =>
      intro ht I y z w k
      rw [← hC_succ t]
      refine levelOneNorm_step_le p _ (hC_nonneg t) (fun J u₁ u₂ δ s => ?_) k
      let I' : Finset ι := nestedSpliceFinset I J
      let eComp := nestedSpliceEquiv I J
      let w' : I' → ZMod p := fun i =>
        if hI : i.val ∈ I then w ⟨i.val, hI⟩
        else u₂ ⟨⟨i.val, hI⟩, (mem_nestedSpliceFinset_of_notMem I J hI).1 i.property⟩
      let Δy : ι → ZMod p := fun i =>
        if hI : i ∈ I then 0
        else if hJ : (⟨i, hI⟩ : {i // i ∉ I}) ∈ J then u₁ ⟨⟨i, hI⟩, hJ⟩ - u₂ ⟨⟨i, hI⟩, hJ⟩
        else δ ⟨⟨i, hI⟩, hJ⟩
      have hsplice2 (x'' : {j : {i // i ∉ I} // j ∉ J} → ZMod p) :
          spliceFinset I w (spliceFinset J u₂ x'') = spliceFinset I' w' (x'' ∘ eComp.symm) := by
        funext i
        dsimp only [spliceFinset, w', eComp, nestedSpliceEquiv, Function.comp_apply]
        by_cases hI : i ∈ I
        · have hi' : i ∈ I' := mem_union_left _ hI
          simp [hI, hi']
        · by_cases hJ : (⟨i, hI⟩ : {i // i ∉ I}) ∈ J <;>
            simp [hI, hJ, I', mem_nestedSpliceFinset_of_notMem I J hI]
      have hsplice1 (x'' : {j : {i // i ∉ I} // j ∉ J} → ZMod p) :
          spliceFinset I w (spliceFinset J u₁ (x'' + δ)) =
            spliceFinset I' w' (x'' ∘ eComp.symm) + Δy := by
        funext i
        rw [Pi.add_apply, ← hsplice2 x'']
        dsimp only [spliceFinset, Δy]
        by_cases hI : i ∈ I
        · simp [hI]
        · by_cases hJ : (⟨i, hI⟩ : {i // i ∉ I}) ∈ J <;> simp [hI, hJ, Pi.add_apply]
      have hlen : d - (t + 1) + 1 = d - t := by omega
      let y' : Fin (d - t) → ι → ZMod p := (Fin.cons Δy y) ∘ finCongr hlen.symm
      let g (x : {i : ι // i ∉ I'} → ZMod p) : ℂ :=
        ZMod.stdAddChar (iterAddDeriv y' P (spliceFinset I' w' x + z))
      have hderiv_eq :
          (fun x'' : {j : {i // i ∉ I} // j ∉ J} → ZMod p =>
            ZMod.stdAddChar
              (iterAddDeriv y P (spliceFinset I w (spliceFinset J u₁ (x'' + δ)) + z)) *
              star (ZMod.stdAddChar
                (iterAddDeriv y P (spliceFinset I w (spliceFinset J u₂ x'') + z)))) =
            fun x'' => g (x'' ∘ eComp.symm) := funext fun x'' => by
        rw [Complex.star_def, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul,
          ← sub_eq_add_neg, hsplice1, hsplice2]
        congr 1
        rw [add_right_comm, iterAddDeriv_cast hlen (Fin.cons Δy y) P,
          iterAddDeriv_succ, Fin.cons_zero]
        simp only [Fin.cons_succ, fwdDiff]
      rw [hderiv_eq, levelOneNorm_comp_equiv p eComp g]
      exact ih (by omega) I' y' z w' (2 * s)
  -- Specialize `hind` to `t = d`, `I = ∅`, `z = 0`, and upper-bound `C d ≤ 2 ^ d * p * B₀`.
  let y0 : Fin (d - d) → ι → ZMod p := Fin.elim0 ∘ finCongr (Nat.sub_self d)
  let eEmpty : ι ≃ {i : ι // i ∉ (∅ : Finset ι)} :=
    { toFun i := ⟨i, notMem_empty i⟩, invFun j := j.val, left_inv _ := rfl, right_inv _ := rfl }
  let w0 : (∅ : Finset ι) → ZMod p := fun i => absurd i.property (notMem_empty _)
  let g0 (x : {i : ι // i ∉ (∅ : Finset ι)} → ZMod p) : ℂ :=
    ZMod.stdAddChar (iterAddDeriv y0 P (spliceFinset (∅ : Finset ι) w0 x + 0))
  have hy0 : iterAddDeriv y0 P = P := funext fun u =>
    (iterAddDeriv_cast (Nat.sub_self d).symm Fin.elim0 P u).trans
      (congrFun (iterAddDeriv_zero Fin.elim0 P) u)
  have hP_eq :
      (fun x : ι → ZMod p => (ZMod.stdAddChar (P x) : ℂ)) = fun x => g0 (x ∘ eEmpty.symm) :=
    funext fun x => congrArg ZMod.stdAddChar <| by
      rw [add_zero, hy0]
      exact congrArg P (funext fun i => by simp [spliceFinset, eEmpty])
  rw [hP_eq, levelOneNorm_comp_equiv p eEmpty g0]
  refine (hind d le_rfl ∅ y0 0 w0 k).trans (pow_le_pow_left₀ (hC_nonneg d) ?_ k)
  have h2d : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
  have hpos1 : 0 ≤ (2 : ℝ) ^ d * (B₀ - 1) + 1 := by nlinarith
  have hpos2 : (0 : ℝ) ≤ p - 1 := by linarith
  nlinarith [mul_nonneg hpos1 hpos2]

/-! ### 2. Truncated coordinate embedding and Fourier domain reduction -/

/-- Truncated coordinate embedding `ZMod p → ZMod r` sending `u` with `u.val < r` to
`(u.val : ZMod r)` and `u` with `r ≤ u.val` to `0`. -/
@[expose] def truncMod (p r : ℕ) (u : ZMod p) : ZMod r :=
  if u.val < r then (u.val : ZMod r) else 0

/-- 1D Fourier transfer coefficient of the truncated embedding `u ↦ e_r(a * truncMod p r u)` at
frequency `b : ZMod p`. -/
private noncomputable def truncModTransfer (p r : ℕ) [NeZero p] [NeZero r]
    (a : ZMod r) (b : ZMod p) : ℂ :=
  (p : ℂ)⁻¹ *
    ∑ u : ZMod p, ZMod.stdAddChar (a * truncMod p r u) * star (ZMod.stdAddChar (b * u))

section TruncMod

variable {p r : ℕ} [NeZero p] [NeZero r]

/-- Sum of `ZMod.stdAddChar (a * truncMod p r u)` over `u : ZMod p` equals `p - r` for `a ≠ 0`
and `r ≤ p`. -/
theorem sum_stdAddChar_truncMod (hrp : r ≤ p) {a : ZMod r} (ha : a ≠ 0) :
    ∑ u : ZMod p, ZMod.stdAddChar (a * truncMod p r u) = ((p - r : ℕ) : ℂ) := by
  let e : {u : ZMod p // u.val < r} ≃ ZMod r :=
    { toFun u := (u.val.val : ZMod r)
      invFun b := ⟨(b.val : ZMod p), by
        rw [ZMod.val_natCast_of_lt ((ZMod.val_lt b).trans_le hrp)]
        exact ZMod.val_lt b⟩
      left_inv u := Subtype.ext (ZMod.val_injective p (by
        rw [ZMod.val_natCast_of_lt ((ZMod.val_lt _).trans_le hrp),
          ZMod.val_natCast_of_lt u.property]))
      right_inv b := by
        simp only [ZMod.val_natCast_of_lt ((ZMod.val_lt b).trans_le hrp), ZMod.natCast_zmod_val] }
  rw [← Finset.sum_filter_add_sum_filter_not (univ : Finset (ZMod p)) (fun u => u.val < r)]
  -- The `u.val < r` slice sums over a complete residue system mod `r`, hence vanishes for `a ≠ 0`.
  have hlt : ∑ u : ZMod p with u.val < r, ZMod.stdAddChar (a * truncMod p r u) = 0 := by
    rw [← Finset.sum_coe_sort,
      Fintype.sum_equiv (Equiv.subtypeEquivRight fun u => by simp)
        (fun u : {u : ZMod p // u ∈ univ.filter fun u : ZMod p => u.val < r} =>
          ZMod.stdAddChar (a * truncMod p r u.val))
        (fun u : {u : ZMod p // u.val < r} => ZMod.stdAddChar (a * truncMod p r u.val))
        (fun _ => rfl),
      Fintype.sum_equiv e _ (fun b => ZMod.stdAddChar (a * b))
        (fun u => by simp [truncMod, u.property, e]),
      sum_stdAddChar_mul, ite_eq_right ha]
  -- On the `p - r` truncated inputs `u.val ≥ r`, `truncMod p r u = 0` so each term equals `1`.
  have hge : ∑ u : ZMod p with ¬u.val < r, ZMod.stdAddChar (a * truncMod p r u) =
      ((p - r : ℕ) : ℂ) := by
    rw [sum_congr rfl fun u hu => by
        rw [truncMod, ite_eq_right (mem_filter.1 hu).2, mul_zero, AddChar.map_zero_eq_one],
      sum_const, nsmul_eq_mul, mul_one]
    have hcard_lt : #(univ.filter fun u : ZMod p => u.val < r) = r := by
      simpa only [Fintype.card_subtype, ZMod.card] using Fintype.card_congr e
    have hadd := Finset.card_filter_add_card_filter_not
      (s := (univ : Finset (ZMod p))) (fun u : ZMod p => u.val < r)
    rw [hcard_lt, card_univ, ZMod.card] at hadd
    have hcard_ge : #(univ.filter fun u : ZMod p => ¬u.val < r) = p - r := by omega
    rw [hcard_ge]
  rw [hlt, hge, zero_add]

private theorem truncModTransfer_zero_zero : truncModTransfer p r 0 0 = 1 := by
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne p)
  simp [truncModTransfer, ZMod.card, inv_mul_cancel₀ hp_ne]

private theorem truncModTransfer_zero_right (hrp : r ≤ p) {a : ZMod r} (ha : a ≠ 0) :
    truncModTransfer p r a 0 = ((p - r : ℕ) : ℂ) / p := by
  simp [truncModTransfer, sum_stdAddChar_truncMod hrp ha, div_eq_inv_mul]

/-- Every nonzero `a : ZMod r` (`1 ≤ r < p`) has some nonzero frequency `b : ZMod p` whose
1-variable Fourier coefficient of `u ↦ e_r(a * truncMod p r u)` has norm at least `1 / p`. -/
private theorem exists_freq_truncMod_norm_ge
    (hr : 1 ≤ r) (hrp : r < p) {a : ZMod r} (ha : a ≠ 0) :
    ∃ b : ZMod p, b ≠ 0 ∧ (p : ℝ)⁻¹ ≤ ‖truncModTransfer p r a b‖ := by
  let f : (Unit → ZMod p) → ℂ := fun x => ZMod.stdAddChar (a * truncMod p r (x ()))
  have hparseval := sum_norm_sq_fourierCoeff_zmodPiChar f
  have hcard_unit : Fintype.card (Unit → ZMod p) = p := by simp
  have hf_norm : ∑ x : Unit → ZMod p, ‖f x‖ ^ 2 = (p : ℝ) := by simp [f]
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast NeZero.pos p
  rw [Fintype.expect_eq_sum_div_card, hcard_unit, hf_norm, div_self hp_pos.ne'] at hparseval
  -- Identify `fourierCoeff f (zmodPiChar (fun _ => b))` with `truncModTransfer p r a b`.
  have hM_eq (b : ZMod p) :
      fourierCoeff f (zmodPiChar (fun _ => b)) = truncModTransfer p r a b := by
    simp only [fourierCoeff_eq_inv_mul_sum, truncModTransfer, hcard_unit, Complex.star_def]
    congr 1
    exact Fintype.sum_equiv (Equiv.funUnique Unit (ZMod p)) _ _ fun x => by
      simp [f, zmodPiChar_apply]
  have hsum_M : ∑ b : ZMod p, ‖truncModTransfer p r a b‖ ^ 2 = 1 := by
    rw [← hparseval]
    exact Fintype.sum_equiv (Equiv.funUnique Unit (ZMod p)).symm _ _ fun b => by
      rw [← hM_eq b]
      rfl
  have hnorm_M0 : ‖truncModTransfer p r a 0‖ = ((p - r : ℕ) : ℝ) / p := by
    rw [truncModTransfer_zero_right hrp.le ha, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  have hsum_nz :
      ∑ b ∈ univ.erase (0 : ZMod p), ‖truncModTransfer p r a b‖ ^ 2 =
        1 - (((p - r : ℕ) : ℝ) / p) ^ 2 := by
    have hsplit := Finset.add_sum_erase (univ : Finset (ZMod p))
      (fun b => ‖truncModTransfer p r a b‖ ^ 2) (mem_univ 0)
    rw [hsum_M, hnorm_M0] at hsplit
    linarith
  have hlb : (1 : ℝ) / p ≤ 1 - (((p - r : ℕ) : ℝ) / p) ^ 2 := by
    rw [Nat.cast_sub hrp.le]
    have hnum : (p : ℝ) ≤ (p : ℝ) ^ 2 - ((p : ℝ) - r) ^ 2 := by cast_nlinarith only [hr, hrp]
    have hdiv : (p : ℝ) / (p : ℝ) ^ 2 ≤ ((p : ℝ) ^ 2 - ((p : ℝ) - r) ^ 2) / (p : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right hnum (by positivity)
    have hl : (1 : ℝ) / p = (p : ℝ) / (p : ℝ) ^ 2 := by field_simp
    have hr' :
        1 - (((p : ℝ) - r) / p) ^ 2 = ((p : ℝ) ^ 2 - ((p : ℝ) - r) ^ 2) / (p : ℝ) ^ 2 := by
      field_simp
    linarith
  -- By averaging over the `p - 1` nonzero elements, some `b ≠ 0` has `‖M b‖ ^ 2 ≥ (p⁻¹) ^ 2`.
  by_contra hcontra
  push Not at hcontra
  have hcard_nz : #(univ.erase (0 : ZMod p)) = p - 1 := by
    rw [card_erase_of_mem (mem_univ 0), card_univ, ZMod.card]
  have hupper :
      ∑ b ∈ univ.erase (0 : ZMod p), ‖truncModTransfer p r a b‖ ^ 2 <
        ∑ _b ∈ univ.erase (0 : ZMod p), ((p : ℝ)⁻¹) ^ 2 := by
    refine Finset.sum_lt_sum_of_nonempty (Finset.card_pos.1 (by omega)) fun b hb => ?_
    exact sq_lt_sq' (by linarith [norm_nonneg (truncModTransfer p r a b), inv_pos.2 hp_pos])
      (hcontra b (mem_erase.1 hb).1)
  rw [sum_const, hcard_nz, nsmul_eq_mul, hsum_nz] at hupper
  have hle_inv : ((p - 1 : ℕ) : ℝ) * ((p : ℝ)⁻¹) ^ 2 ≤ 1 / p := by
    have hsub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    rw [hsub]
    have hfactor : ((p : ℝ) - 1) * ((p : ℝ)⁻¹) ^ 2 = (1 - (p : ℝ)⁻¹) * (1 / p) := by field_simp
    rw [hfactor]
    have h1p : (0 : ℝ) < 1 / p := by positivity
    have hinv : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 hp_pos
    nlinarith
  linarith

/-- Shift-averaging Fourier identity for the coordinatewise truncated embedding `truncMod p r`:
averaging the `ZMod p`-Fourier coefficient of `u ↦ F(z + truncMod p r ∘ u)` against `conj(χ_α(z))`
factors `F̂(α)` by the coordinatewise 1D transfer product
`∏ i, truncModTransfer p r (α i) (β i)`. -/
private theorem zmodFourierCoeff_truncMod_shift_avg
    {ι : Type*} [Fintype ι] [DecidableEq ι] (F : (ι → ZMod r) → ℂ)
    (α : ι → ZMod r) (β : ι → ZMod p) :
    (Fintype.card (ι → ZMod r) : ℂ)⁻¹ *
      ∑ z : ι → ZMod r,
        fourierCoeff (fun u => F (z + fun i => truncMod p r (u i))) (zmodPiChar β) *
          star (zmodPiChar α z) =
    fourierCoeff F (zmodPiChar α) *
      ∏ i : ι, truncModTransfer p r (α i) (β i) := by
  have hcard_r_ne : (Fintype.card (ι → ZMod r) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hcard_p_eq : (Fintype.card (ι → ZMod p) : ℂ) = (p : ℂ) ^ Fintype.card ι := by
    simp [Fintype.card_pi]
  -- Step 1: Expand the inner `ZMod p`-Fourier coefficient via Fourier inversion on `F`.
  have hG_coeff (z : ι → ZMod r) :
      fourierCoeff (fun u => F (z + fun i => truncMod p r (u i))) (zmodPiChar β) =
        ∑ γ : ι → ZMod r,
          fourierCoeff F (zmodPiChar γ) * zmodPiChar γ z *
            ∏ i : ι, truncModTransfer p r (γ i) (β i) := by
    rw [fourierCoeff_eq_inv_mul_sum]
    simp_rw [← Complex.star_def]
    have hexp (u : ι → ZMod p) :
        F (z + fun i => truncMod p r (u i)) = ∑ γ : ι → ZMod r,
          fourierCoeff F (zmodPiChar γ) * zmodPiChar γ z *
            ∏ i : ι, ZMod.stdAddChar (γ i * truncMod p r (u i)) := by
      rw [← sum_fourierCoeff_mul_zmodPiChar F]
      exact sum_congr rfl fun γ _ => by
        rw [AddChar.map_add_eq_mul, zmodPiChar_eq_prod γ (fun i => truncMod p r (u i)), mul_assoc]
    simp_rw [hexp, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine sum_congr rfl fun γ _ => ?_
    have hprod_u :
        ∑ u : ι → ZMod p,
          (fourierCoeff F (zmodPiChar γ) * zmodPiChar γ z *
            ∏ i : ι, ZMod.stdAddChar (γ i * truncMod p r (u i))) * star (zmodPiChar β u) =
        (fourierCoeff F (zmodPiChar γ) * zmodPiChar γ z) *
          ∏ i : ι, ∑ a : ZMod p,
            ZMod.stdAddChar (γ i * truncMod p r a) * star (ZMod.stdAddChar (β i * a)) := by
      have hterm (u : ι → ZMod p) :
          (fourierCoeff F (zmodPiChar γ) * zmodPiChar γ z *
            ∏ i : ι, ZMod.stdAddChar (γ i * truncMod p r (u i))) * star (zmodPiChar β u) =
          (fourierCoeff F (zmodPiChar γ) * zmodPiChar γ z) *
            ∏ i : ι, (ZMod.stdAddChar (γ i * truncMod p r (u i)) *
              star (ZMod.stdAddChar (β i * u i))) := by
        rw [zmodPiChar_eq_prod β u, star_prod, mul_assoc, ← Finset.prod_mul_distrib]
      simp_rw [hterm, ← Finset.mul_sum]
      exact congrArg _ (Fintype.prod_sum fun i a =>
        ZMod.stdAddChar (γ i * truncMod p r a) * star (ZMod.stdAddChar (β i * a))).symm
    rw [hprod_u, hcard_p_eq, ← inv_pow, ← mul_assoc, mul_comm ((p : ℂ)⁻¹ ^ Fintype.card ι),
      mul_assoc]
    congr 1
    simp only [truncModTransfer, Finset.prod_mul_distrib, Finset.prod_const, card_univ]
  -- Step 2: Average over the shift `z`; character orthogonality isolates the `γ = α` term.
  simp_rw [hG_coeff, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_eq_single α]
  · have hterm (z : ι → ZMod r) :
        fourierCoeff F (zmodPiChar α) * zmodPiChar α z *
            (∏ i, truncModTransfer p r (α i) (β i)) * star (zmodPiChar α z) =
        fourierCoeff F (zmodPiChar α) * ∏ i, truncModTransfer p r (α i) (β i) := by
      have h1 : zmodPiChar α z * star (zmodPiChar α z) = 1 := by
        rw [Complex.star_def, ← zmodPiChar_sub_left, sub_self, map_zero, AddChar.zero_apply]
      linear_combination
        (fourierCoeff F (zmodPiChar α) * ∏ i, truncModTransfer p r (α i) (β i)) * h1
    simp_rw [hterm]
    rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hcard_r_ne, one_mul]
  · intro γ _ hγα
    have hsum0 : ∑ z : ι → ZMod r,
        fourierCoeff F (zmodPiChar γ) * zmodPiChar γ z *
            (∏ i, truncModTransfer p r (γ i) (β i)) * star (zmodPiChar α z) =
        0 := by
      have hterm (z : ι → ZMod r) :
          fourierCoeff F (zmodPiChar γ) * zmodPiChar γ z *
              (∏ i, truncModTransfer p r (γ i) (β i)) * star (zmodPiChar α z) =
          (fourierCoeff F (zmodPiChar γ) * ∏ i, truncModTransfer p r (γ i) (β i)) *
            zmodPiChar (γ - α) z := by
        rw [zmodPiChar_sub_left, ← Complex.star_def]
        ring
      simp_rw [hterm, ← Finset.mul_sum, sum_zmodPiChar]
      simp [sub_ne_zero.2 hγα]
    rw [hsum0, mul_zero]
  · intro hα
    exact absurd (mem_univ α) hα

end TruncMod

/-- **Domain reduction for Fourier growth** (original clean-room proof after the abstract of
[LeeLovettNareddyViola2026]):
if `m ≥ 2`, `p = m.minFac`, `2 ≤ r < p`, and every `Q ∈ modLowDegree p m ι (d * (p - 1))`
satisfies `levelL1 (fun u => ZMod.stdAddChar (Q u)) k ≤ B ^ k`, then every
`P ∈ modLowDegree r m ι d` satisfies
`levelL1 (fun x => ZMod.stdAddChar (P x)) k ≤ (p * (r - 1) * B) ^ k`. -/
theorem levelOneNorm_domain_reduction {m p r : ℕ} [NeZero m] [NeZero p] [NeZero r]
    (hp : p = m.minFac) (hr : 2 ≤ r) (hrp : r < p) {d : ℕ} {B : ℝ}
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hupper : ∀ Q ∈ modLowDegree p m ι (d * (p - 1)), ∀ k,
      levelL1 (fun u => ZMod.stdAddChar (Q u)) k ≤ B ^ k)
    {P : (ι → ZMod r) → ZMod m} (hP : P ∈ modLowDegree r m ι d) (k : ℕ) :
    levelL1 (fun x => ZMod.stdAddChar (P x)) k ≤ ((p : ℝ) * ((r : ℝ) - 1) * B) ^ k := by
  let F : (ι → ZMod r) → ℂ := fun x => ZMod.stdAddChar (P x)
  -- Choose a support-preserving frequency lift `liftFreq : (ι → ZMod r) → (ι → ZMod p)` with
  -- coordinatewise transfer norm at least `1 / p` on nonzero coordinates.
  let bfreq (a : ZMod r) : ZMod p :=
    if h : a ≠ 0 then
      Classical.choose (exists_freq_truncMod_norm_ge (p := p) (r := r) (by omega) hrp h)
    else 0
  have hbfreq_spec {a : ZMod r} (ha : a ≠ 0) :
      bfreq a ≠ 0 ∧ (p : ℝ)⁻¹ ≤ ‖truncModTransfer p r a (bfreq a)‖ := by
    simpa only [bfreq, dite_eq_left ha] using
      Classical.choose_spec (exists_freq_truncMod_norm_ge (p := p) (r := r) (by omega) hrp ha)
  let liftFreq (α : ι → ZMod r) : ι → ZMod p := fun i => bfreq (α i)
  have hsupp_lift (α : ι → ZMod r) : freqSupp (liftFreq α) = freqSupp α := by
    ext i
    simp only [mem_freqSupp, liftFreq]
    exact ⟨fun hne ha0 => hne (by simp [bfreq, ha0]), fun ha => (hbfreq_spec ha).1⟩
  let G (z : ι → ZMod r) (u : ι → ZMod p) : ℂ := F (z + fun i => truncMod p r (u i))
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast NeZero.pos p
  have hcard_r_pos : (0 : ℝ) < Fintype.card (ι → ZMod r) := by exact_mod_cast Fintype.card_pos
  -- Step 1: Pointwise lower bound `p^(-k) * ‖F̂(α)‖ ≤ 𝔼_z ‖(G z)^(liftFreq α)‖`.
  have hpt (α : ι → ZMod r) (hα : #(freqSupp α) = k) :
      ((p : ℝ)⁻¹) ^ k * ‖fourierCoeff F (zmodPiChar α)‖ ≤
        (Fintype.card (ι → ZMod r) : ℝ)⁻¹ *
          ∑ z : ι → ZMod r, ‖fourierCoeff (G z) (zmodPiChar (liftFreq α))‖ := by
    have hprod_lb : ((p : ℝ)⁻¹) ^ k ≤ ‖∏ i : ι, truncModTransfer p r (α i) (liftFreq α i)‖ := by
      have h0 : ∏ i ∈ univ.filter (fun i => ¬ α i ≠ 0),
          ‖truncModTransfer p r (α i) (liftFreq α i)‖ = 1 :=
        prod_eq_one fun i hi => by
          have ha0 : α i = 0 := not_not.1 (mem_filter.1 hi).2
          simp [ha0, liftFreq, bfreq, truncModTransfer_zero_zero]
      have hsupp_eq : (univ.filter fun i => α i ≠ 0) = freqSupp α := rfl
      rw [norm_prod, ← Finset.prod_filter_mul_prod_filter_not univ (fun i => α i ≠ 0), h0, mul_one,
        hsupp_eq, ← hα, ← prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => by positivity)
        fun i hi => (hbfreq_spec (mem_freqSupp.1 hi)).2
    calc ((p : ℝ)⁻¹) ^ k * ‖fourierCoeff F (zmodPiChar α)‖
        ≤ ‖fourierCoeff F (zmodPiChar α) * ∏ i : ι, truncModTransfer p r (α i) (liftFreq α i)‖ := by
          rw [norm_mul, mul_comm ((p : ℝ)⁻¹ ^ k)]
          exact mul_le_mul_of_nonneg_left hprod_lb (norm_nonneg _)
      _ = ‖(Fintype.card (ι → ZMod r) : ℂ)⁻¹ *
            ∑ z : ι → ZMod r,
              fourierCoeff (G z) (zmodPiChar (liftFreq α)) * star (zmodPiChar α z)‖ := by
          rw [← zmodFourierCoeff_truncMod_shift_avg F α (liftFreq α)]
      _ ≤ (Fintype.card (ι → ZMod r) : ℝ)⁻¹ *
            ∑ z : ι → ZMod r, ‖fourierCoeff (G z) (zmodPiChar (liftFreq α))‖ := by
          rw [norm_mul, norm_inv, Complex.norm_natCast]
          exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans_eq
            (sum_congr rfl fun _ _ => by rw [norm_mul, norm_star, AddChar.norm_apply, mul_one]))
            (by positivity)
  -- Step 2: Sum over `#(freqSupp α) = k`, fiber over `liftFreq α`, and apply `hupper` to `G z`.
  have hfiber_card (β : ι → ZMod p) (hβ : #(freqSupp β) = k) :
      #((univ.filter fun α : ι → ZMod r => #(freqSupp α) = k).filter
        fun α => liftFreq α = β) ≤ (r - 1) ^ k := by
    refine (card_le_card (t := univ.filter fun α : ι → ZMod r => freqSupp α = freqSupp β)
      fun α hα => mem_filter.2 ⟨mem_univ _,
        (hsupp_lift α).symm.trans (congrArg freqSupp (mem_filter.1 hα).2)⟩).trans_eq ?_
    rw [card_filter_freqSupp_eq, hβ]
  rw [mul_assoc (p : ℝ), mul_pow, ← inv_mul_le_iff₀ (pow_pos hp_pos k), ← inv_pow,
    levelL1_eq_sum, Finset.mul_sum]
  calc ∑ α with #(freqSupp α) = k, ((p : ℝ)⁻¹) ^ k * ‖fourierCoeff F (zmodPiChar α)‖
      ≤ ∑ α with #(freqSupp α) = k, (Fintype.card (ι → ZMod r) : ℝ)⁻¹ *
          ∑ z : ι → ZMod r, ‖fourierCoeff (G z) (zmodPiChar (liftFreq α))‖ :=
        sum_le_sum fun α hα => hpt α (mem_filter.1 hα).2
    _ = (Fintype.card (ι → ZMod r) : ℝ)⁻¹ * ∑ z : ι → ZMod r,
          ∑ α with #(freqSupp α) = k, ‖fourierCoeff (G z) (zmodPiChar (liftFreq α))‖ := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (Fintype.card (ι → ZMod r) : ℝ)⁻¹ *
          ∑ z : ι → ZMod r, (((r : ℝ) - 1) ^ k * levelL1 (G z) k) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => ?_) (by positivity)
        rw [← Finset.sum_fiberwise_of_maps_to (g := liftFreq)
          (t := univ.filter fun β : ι → ZMod p => #(freqSupp β) = k)
          (fun α hα => mem_filter.2 ⟨mem_univ _, by rw [hsupp_lift, (mem_filter.1 hα).2]⟩),
          levelL1_eq_sum, Finset.mul_sum]
        refine sum_le_sum fun β hβ => ?_
        rw [sum_congr rfl fun α hα => by rw [(mem_filter.1 hα).2], sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        simpa [Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ r)] using
          Nat.cast_le (α := ℝ).2 (hfiber_card β (mem_filter.1 hβ).2)
    _ ≤ (Fintype.card (ι → ZMod r) : ℝ)⁻¹ *
          ∑ _z : ι → ZMod r, (((r : ℝ) - 1) ^ k * B ^ k) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
          (hupper _ (comp_coordwise_mem_modLowDegree (r := r) (m := m) (p := p) hp.le
            (fun i a => z i + truncMod p r a) hP) k)
          (pow_nonneg (by cast_linarith only [hr]) k)) (by positivity)
    _ = (((r : ℝ) - 1) * B) ^ k := by
        rw [sum_const, card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hcard_r_pos.ne', mul_pow]

/-! ### 3. Strong induction and Boolean-cube specialization -/

private theorem levelOneNorm_stdAddChar_modLowDegree_zero {r m : ℕ} [NeZero r] [NeZero m]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {P : (ι → ZMod r) → ZMod m}
    (hP : P ∈ modLowDegree r m ι 0) (k : ℕ) :
    levelL1 (fun x => ZMod.stdAddChar (P x)) k ≤ 1 := by
  obtain ⟨c, hc⟩ := modLowDegree_zero_const hP
  have hconst : (fun x : ι → ZMod r => (ZMod.stdAddChar (P x) : ℂ)) = fun _ => ZMod.stdAddChar c :=
    funext fun x => by rw [hc x]
  rw [hconst, levelL1_const, AddChar.norm_apply]
  split_ifs <;> norm_num

/-- Two-part strong-induction invariant at modulus `m`: the sharper bound at alphabet
`r = m.minFac` and the general bound for all `2 ≤ r ≤ m.minFac`. -/
private structure ModFourierGrowthBound.{u} (m : ℕ) [NeZero m] : Prop where
  /-- Sharper `L_{1,k}` growth bound when the alphabet size equals `m.minFac`. -/
  at_minFac :
    ∀ [NeZero m.minFac] (d : ℕ) (ι : Type u) [Fintype ι] [DecidableEq ι]
      (P : (ι → ZMod m.minFac) → ZMod m),
      P ∈ modLowDegree m.minFac m ι d → ∀ k,
        levelL1 (fun x => ZMod.stdAddChar (P x)) k ≤
          ((2 : ℝ) ^ (2 * m * (m / m.minFac) * d)) ^ k
  /-- General `L_{1,k}` growth bound for every alphabet size `2 ≤ r ≤ m.minFac`. -/
  of_le_minFac :
    ∀ (r : ℕ) [NeZero r], 2 ≤ r → r ≤ m.minFac →
      ∀ (d : ℕ) (ι : Type u) [Fintype ι] [DecidableEq ι] (P : (ι → ZMod r) → ZMod m),
        P ∈ modLowDegree r m ι d → ∀ k,
          levelL1 (fun x => ZMod.stdAddChar (P x)) k ≤
            ((2 : ℝ) ^ (2 * m ^ 2 * d)) ^ k

private theorem levelOneNorm_modLowDegree_le_aux.{u} :
    ∀ (m : ℕ), 2 ≤ m → ∀ [NeZero m], ModFourierGrowthBound.{u} m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm _
    set p := m.minFac
    have hp_prime : p.Prime := Nat.minFac_prime (by omega)
    have hp2 : 2 ≤ p := hp_prime.two_le
    have : NeZero p := ⟨hp_prime.ne_zero⟩
    set m' := m / p
    have hmp : m = p * m' := (Nat.mul_div_cancel' (Nat.minFac_dvd m)).symm
    have hm'_pos : 1 ≤ m' := Nat.div_pos (Nat.minFac_le (by omega)) hp_prime.pos
    have : NeZero m' := ⟨by omega⟩
    have hp_le : (p : ℝ) ≤ (2 : ℝ) ^ p := by exact_mod_cast Nat.lt_two_pow_self.le
    have hpm : m = (p - 1 + 1) * m' := by rw [Nat.sub_add_cancel hp_prime.pos, hmp]
    -- Part 1: Sharper bound at `r = p = m.minFac`, via prime base case or modulus reduction.
    have hpart1 :
        ∀ [NeZero p] (d : ℕ) (ι : Type u) [Fintype ι] [DecidableEq ι] (P : (ι → ZMod p) → ZMod m),
          P ∈ modLowDegree p m ι d → ∀ k,
            levelL1 (fun x => ZMod.stdAddChar (P x)) k ≤
              ((2 : ℝ) ^ (2 * m * m' * d)) ^ k := by
      intro _ d ι _ _ P hP k
      rcases eq_or_ne d 0 with rfl | hd0
      · simpa only [mul_zero, pow_zero, one_pow] using
          levelOneNorm_stdAddChar_modLowDegree_zero hP k
      · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
        rcases eq_or_lt_of_le hm'_pos with hm'1 | hm'2
        · -- Prime base case (`m' = 1`): `ZMod m'` is subsingleton, so the reduced phase is `1`.
          have hbase : ∀ (κ : Type u) [Fintype κ] [DecidableEq κ] (R : (κ → ZMod p) → ZMod m'),
              R ∈ modLowDegree p m' κ (d * (p - 1)) → ∀ s,
                levelL1 (fun x => ZMod.stdAddChar (R x)) s ≤ (1 : ℝ) ^ s := by
            intro κ _ _ R _ s
            have : Subsingleton (ZMod m') :=
              Fintype.card_le_one_iff_subsingleton.1 (by rw [ZMod.card, ← hm'1])
            have hconst : (fun x : κ → ZMod p => (ZMod.stdAddChar (R x) : ℂ)) = fun _ => 1 :=
              funext fun x => by rw [Subsingleton.elim (R x) 0, AddChar.map_zero_eq_one]
            rw [hconst, levelL1_const, norm_one, one_pow]
            split_ifs <;> norm_num
          refine (levelOneNorm_modulus_reduction.{u} (m := m) (p := p) (m' := m') hm rfl hmp le_rfl
            hbase hP k).trans (pow_le_pow_left₀ (by positivity) ?_ k)
          rw [mul_one]
          have hexp : d + p ≤ 2 * m * m' * d := by
            rw [hmp, ← hm'1, mul_one, mul_one]
            nlinarith
          calc (2 : ℝ) ^ d * (p : ℝ)
              ≤ (2 : ℝ) ^ d * (2 : ℝ) ^ p := by gcongr
            _ = (2 : ℝ) ^ (d + p) := (pow_add 2 d p).symm
            _ ≤ (2 : ℝ) ^ (2 * m * m' * d) := pow_le_pow_right₀ (by norm_num) hexp
        · -- Composite step (`2 ≤ m'`): apply strong IH at `m' < m` and modulus reduction.
          have hm'_lt : m' < m := by nlinarith
          have hp_le_minFac : p ≤ m'.minFac := Nat.minFac_le_of_dvd
            (Nat.minFac_prime (by omega)).two_le
            ((Nat.minFac_dvd m').trans (hmp ▸ dvd_mul_left m' p))
          have hpm'_le : p ≤ m' := hp_le_minFac.trans (Nat.minFac_le (by omega))
          have hbase := (ih m' hm'_lt hm'2).of_le_minFac p hp2 hp_le_minFac (d * (p - 1))
          refine (levelOneNorm_modulus_reduction.{u} (m := m) (p := p) (m' := m') hm rfl hmp
            (one_le_pow₀ (by norm_num)) (fun κ _ _ R hR s => hbase κ R hR s) hP k).trans
            (pow_le_pow_left₀ (by positivity) ?_ k)
          have hexp : d + p + 2 * m' ^ 2 * (d * (p - 1)) ≤ 2 * m * m' * d := by
            have hm_eq : 2 * m * m' * d = 2 * m' ^ 2 * (d * (p - 1)) + 2 * m' ^ 2 * d := by
              rw [hpm]
              ring
            have hpm2 : p ≤ m' ^ 2 := by nlinarith
            have hm2 : 2 ≤ m' ^ 2 := by nlinarith
            nlinarith
          calc (2 : ℝ) ^ d * (p : ℝ) * (2 : ℝ) ^ (2 * m' ^ 2 * (d * (p - 1)))
              ≤ (2 : ℝ) ^ d * (2 : ℝ) ^ p * (2 : ℝ) ^ (2 * m' ^ 2 * (d * (p - 1))) := by gcongr
            _ = (2 : ℝ) ^ (d + p + 2 * m' ^ 2 * (d * (p - 1))) := by rw [← pow_add, ← pow_add]
            _ ≤ (2 : ℝ) ^ (2 * m * m' * d) := pow_le_pow_right₀ (by norm_num) hexp
    -- Part 2: General alphabet `2 ≤ r ≤ p` via Part 1 (when `r = p`) or domain reduction (`r < p`).
    refine ⟨hpart1, fun r _ hr hrp d ι _ _ P hP k => ?_⟩
    rcases eq_or_ne d 0 with rfl | hd0
    · simpa only [mul_zero, pow_zero, one_pow] using levelOneNorm_stdAddChar_modLowDegree_zero hP k
    · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
      rcases eq_or_lt_of_le hrp with rfl | hr_lt
      · refine (hpart1 d ι P hP k).trans (pow_le_pow_left₀ (by positivity)
          (pow_le_pow_right₀ (by norm_num) ?_) k)
        have hm'_le_m : m' ≤ m := Nat.div_le_self m p
        rw [sq, ← mul_assoc 2 m m]
        gcongr
      · have hr1_nn : (0 : ℝ) ≤ (r : ℝ) - 1 := by cast_linarith only [hr]
        refine (levelOneNorm_domain_reduction (m := m) (p := p) (r := r) rfl hr hr_lt
          (B := (2 : ℝ) ^ (2 * m * m' * (d * (p - 1))))
          (fun Q hQ s => hpart1 (d * (p - 1)) ι Q hQ s) hP k).trans
          (pow_le_pow_left₀ (by positivity) ?_ k)
        have hpr_le : (p : ℝ) * ((r : ℝ) - 1) ≤ (2 : ℝ) ^ (2 * p) := by
          have hr1_le : (r : ℝ) - 1 ≤ p := by cast_linarith only [hr_lt]
          calc (p : ℝ) * ((r : ℝ) - 1)
              ≤ (p : ℝ) * p := mul_le_mul_of_nonneg_left hr1_le (by positivity)
            _ ≤ (2 : ℝ) ^ p * (2 : ℝ) ^ p := mul_le_mul hp_le hp_le (by positivity) (by positivity)
            _ = (2 : ℝ) ^ (2 * p) := by rw [← pow_add, two_mul]
        have hexp : 2 * p + 2 * m * m' * (d * (p - 1)) ≤ 2 * m ^ 2 * d := by
          have hsplit : 2 * m ^ 2 * d = 2 * m * m' * (d * (p - 1)) + 2 * m * m' * d := by
            rw [sq, hpm]
            ring
          nlinarith [Nat.minFac_le (by omega : 0 < m), Nat.mul_pos hm'_pos hd1]
        calc (p : ℝ) * ((r : ℝ) - 1) * (2 : ℝ) ^ (2 * m * m' * (d * (p - 1)))
            ≤ (2 : ℝ) ^ (2 * p) * (2 : ℝ) ^ (2 * m * m' * (d * (p - 1))) := by gcongr
          _ = (2 : ℝ) ^ (2 * p + 2 * m * m' * (d * (p - 1))) := (pow_add _ _ _).symm
          _ ≤ (2 : ℝ) ^ (2 * m ^ 2 * d) := pow_le_pow_right₀ (by norm_num) hexp

/-- **Fourier growth for modular polynomials** (original clean-room proof after the abstract of
[LeeLovettNareddyViola2026]):
for every modulus `m ≥ 2`, alphabet `2 ≤ r ≤ m.minFac`, degree `d : ℕ`, level `k : ℕ`, and
`P ∈ modLowDegree r m ι d`, the phase `x ↦ ZMod.stdAddChar (P x)` satisfies
`levelL1 (fun x => ZMod.stdAddChar (P x)) k ≤ (2 ^ (2 * m ^ 2 * d)) ^ k`. -/
theorem levelOneNorm_modLowDegree_le.{u} {m r : ℕ} [NeZero m] [NeZero r]
    (hm : 2 ≤ m) (hr : 2 ≤ r) (hrp : r ≤ m.minFac) {d : ℕ}
    {ι : Type u} [Fintype ι] [DecidableEq ι] {P : (ι → ZMod r) → ZMod m}
    (hP : P ∈ modLowDegree r m ι d) (k : ℕ) :
    levelL1 (fun x => ZMod.stdAddChar (P x)) k ≤ ((2 : ℝ) ^ (2 * m ^ 2 * d)) ^ k :=
  (levelOneNorm_modLowDegree_le_aux.{u} m hm).of_le_minFac r hr hrp d ι P hP k

/-- Boolean-cube character `chi ℂ S x` matches `zmodPiChar` under `Cslib.BitString.toZModSpace`. -/
theorem zmodChi_two_eq_chi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (x : ι → Bool) :
    zmodPiChar (fun i => if i ∈ S then (1 : ZMod 2) else 0) (toZModSpace ι x) = chi ℂ S x := by
  have h0 : (ZMod.stdAddChar (0 : ZMod 2) : ℂ) = 1 := ZMod.stdAddChar.map_zero_eq_one
  have h1 : (ZMod.stdAddChar (1 : ZMod 2) : ℂ) = -1 := by
    have hsum := sum_stdAddChar_mul 2 (1 : ZMod 2)
    simp only [one_ne_zero, ↓reduceIte, one_mul] at hsum
    have huniv : (univ : Finset (ZMod 2)) = {0, 1} := by decide
    rw [huniv, sum_pair (by decide : (0 : ZMod 2) ≠ 1), h0] at hsum
    linear_combination hsum
  rw [zmodPiChar_eq_prod, chi_eq_prod_univ]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte, one_mul, toZModSpace_apply]
    cases hxi : x i
    · simp only [bitEquiv_symm_false, Bool.toNat_false, pow_zero]
      exact h0
    · simp only [bitEquiv_symm_true, Bool.toNat_true, pow_one]
      exact h1
  · simp [hi, h0]

/-- **Boolean-cube Fourier growth for degree-`d` mod-`m` polynomials** (original clean-room proof
after the abstract of [LeeLovettNareddyViola2026]): for every modulus `m ≥ 2` (prime or composite),
degree `d`, level `k`, and `P ∈ lowDegree (ZMod m) ι d`,
`∑_{|S| = k} ‖(2 ^ |ι|)⁻¹ ∑_x e_m(P(x)) χ_S(x)‖ ≤ (2 ^ (2 * m ^ 2 * d)) ^ k`. -/
theorem levelOneNorm_bool_lowDegree_le.{u} {m : ℕ} [NeZero m] (hm : 2 ≤ m) {d : ℕ}
    {ι : Type u} [Fintype ι] [DecidableEq ι] {P : (ι → Bool) → ZMod m}
    (hP : P ∈ lowDegree (ZMod m) ι d) (k : ℕ) :
    ∑ S : Finset ι with #S = k,
      ‖((2 : ℂ) ^ Fintype.card ι)⁻¹ * ∑ x : ι → Bool, ZMod.stdAddChar (P x) * chi ℂ S x‖ ≤
      ((2 : ℝ) ^ (2 * m ^ 2 * d)) ^ k := by
  have h2le : 2 ≤ m.minFac := (Nat.minFac_prime (by omega)).two_le
  have hP2 : (fun y : ι → ZMod 2 => P ((toZModSpace ι).symm y)) ∈ modLowDegree 2 m ι d :=
    mem_lowDegree_iff_comp_mem_modLowDegree.1 hP
  have hbound := levelOneNorm_modLowDegree_le.{u} hm le_rfl h2le hP2 k
  -- Identify `Finset ι` with `ι → ZMod 2` via indicator vectors.
  let ind : Finset ι ≃ (ι → ZMod 2) :=
    { toFun S i := if i ∈ S then 1 else 0
      invFun α := freqSupp α
      left_inv S := by
        ext i
        simp [freqSupp]
      right_inv α := by
        funext i
        simp only [mem_freqSupp]
        rcases h : (α i).val with _ | _ | _
        · simp [(ZMod.val_eq_zero _).1 h]
        · have h1 : α i = 1 := by
            rw [← ZMod.natCast_zmod_val (α i), h, Nat.cast_one]
          simp [h1]
        · have := ZMod.val_lt (α i)
          omega }
  have hcard_eq : (Fintype.card (ι → ZMod 2) : ℂ) = (2 : ℂ) ^ Fintype.card ι := by
    simp [Fintype.card_pi]
  have hterm (S : Finset ι) :
      ((2 : ℂ) ^ Fintype.card ι)⁻¹ * ∑ x : ι → Bool, ZMod.stdAddChar (P x) * chi ℂ S x =
      fourierCoeff
        (fun y => ZMod.stdAddChar (P ((toZModSpace ι).symm y))) (zmodPiChar (ind S)) := by
    rw [fourierCoeff_eq_inv_mul_sum, hcard_eq]
    simp_rw [← Complex.star_def]
    congr 1
    refine Fintype.sum_equiv (toZModSpace ι).toEquiv _ _ fun x => ?_
    change ZMod.stdAddChar (P x) * chi ℂ S x =
      ZMod.stdAddChar (P ((toZModSpace ι).symm (toZModSpace ι x))) *
        star (zmodPiChar (ind S) (toZModSpace ι x))
    rw [LinearEquiv.symm_apply_apply]
    have hchi_real : star (zmodPiChar (ind S) (toZModSpace ι x)) = chi ℂ S x := by
      change star (zmodPiChar (fun i => if i ∈ S then (1 : ZMod 2) else 0) (toZModSpace ι x)) = _
      rw [zmodChi_two_eq_chi, chi_eq_neg_one_pow_parityOn]
      cases parityOn S x <;> simp
    rw [hchi_real]
  have hsum_eq :
      ∑ S : Finset ι with #S = k,
        ‖((2 : ℂ) ^ Fintype.card ι)⁻¹ * ∑ x : ι → Bool, ZMod.stdAddChar (P x) * chi ℂ S x‖ =
      levelL1 (fun y => ZMod.stdAddChar (P ((toZModSpace ι).symm y))) k := by
    simp only [levelL1_eq_sum, Finset.sum_filter]
    refine Fintype.sum_equiv ind _ _ fun S => ?_
    have hs : freqSupp (ind S) = S := ind.left_inv S
    rw [hs, hterm S]
  rw [hsum_eq]
  exact hbound

end Cslib.Probability.ModCompositePolyPRG
