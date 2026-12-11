/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.MIPStar.Defs
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.RE
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.BitsComputable
import CslibFrontier.Foundations.Computability.ComputablePred
import CslibFrontier.Foundations.Quantum.POVM.OutcomeVector

/-!
# `MIP* ⊆ RE`

Every problem in `Cslib.Complexity.MIPStar` is recursively enumerable
(`Cslib.Complexity.MIPStar_subset_isRE`): a polynomial-time two-prover one-round game verifier
whose entangled value is `1` on yes-instances and at most `1/2` on no-instances is semidecided by
searching over finite-dimensional quantum strategies with Gaussian-rational entries and testing
whether a sub-normalized Gram-matrix certificate witnesses entangled value strictly above `3/4`
([Ji, Natarajan, Vidick, Wright and Yuen, §1 and §5.3][JNVWY2020],
[arXiv:2001.04383v4](https://arxiv.org/pdf/2001.04383v4)).

A finite-dimensional strategy is witnessed by dimensions `(n, m)`, a positive common denominator
`q`, a nonzero Gaussian-integer state vector `v`, and Gaussian-integer Kraus-like factors `C`, `D`
for each distinct question and answer. The POVM constraint `∑_a (C_a / q)† (C_a / q) ≤ I` is
certified purely by an integer Frobenius-norm slack inequality around `(15 / 16) I`, which
guarantees that the remainder `I - ∑_a (C_a / q)† (C_a / q)` is positive semidefinite and can be
absorbed into a fixed outcome without decreasing any accepting probability. Conversely, any
entangled strategy of value `> 7/8` has square-root effects scaled by `√(15 / 16)` whose
Gaussian-rational approximations satisfy all strict inequalities for sufficiently large `q`, by
continuity.

## Main results

* `Cslib.Complexity.MIPStar_subset_isRE`: `MIP* ⊆ RE` under every encoding.

## References

* [Z. Ji, A. Natarajan, T. Vidick, J. Wright and H. Yuen, *MIP* = RE*
  (arXiv:2001.04383v4)][JNVWY2020]
-/

public section

namespace Cslib.Complexity

open Cslib.PCP Cslib.Quantum Cslib.Probability Matrix Turing.MultiTapeTM Filter Topology
open scoped Kronecker ComplexOrder

/-! ### Signed and Gaussian integers as `ℕ` pairs -/

private abbrev SignedNat := ℕ × ℕ
private abbrev GaussNat := SignedNat × SignedNat

private def sToReal (x : SignedNat) : ℝ := (x.1 : ℝ) - (x.2 : ℝ)
private def sAdd (x y : SignedNat) : SignedNat := (x.1 + y.1, x.2 + y.2)
private def sSub (x y : SignedNat) : SignedNat := (x.1 + y.2, x.2 + y.1)
private def sNeg (x : SignedNat) : SignedNat := (x.2, x.1)
private def sMul (x y : SignedNat) : SignedNat :=
  (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1)
private def sSq (x : SignedNat) : ℕ :=
  ((x.1 - x.2) + (x.2 - x.1)) * ((x.1 - x.2) + (x.2 - x.1))

private lemma sToReal_add (x y : SignedNat) : sToReal (sAdd x y) = sToReal x + sToReal y := by
  simp only [sToReal, sAdd, Nat.cast_add]; ring

private lemma sToReal_sub (x y : SignedNat) : sToReal (sSub x y) = sToReal x - sToReal y := by
  simp only [sToReal, sSub, Nat.cast_add]; ring

private lemma sToReal_neg (x : SignedNat) : sToReal (sNeg x) = -sToReal x := by
  simp only [sToReal, sNeg]; ring

private lemma sToReal_mul (x y : SignedNat) : sToReal (sMul x y) = sToReal x * sToReal y := by
  simp only [sToReal, sMul, Nat.cast_add, Nat.cast_mul]; ring

private lemma sSq_cast (x : SignedNat) : (sSq x : ℝ) = sToReal x ^ 2 := by
  unfold sSq sToReal
  rcases le_total x.1 x.2 with h | h
  · rw [Nat.sub_eq_zero_of_le h, zero_add]; push_cast [h]; ring
  · rw [Nat.sub_eq_zero_of_le h, add_zero]; push_cast [h]; ring

private def gToComplex (z : GaussNat) : ℂ := ⟨sToReal z.1, sToReal z.2⟩
private def gZero : GaussNat := ((0, 0), (0, 0))
private def gOfNat (n : ℕ) : GaussNat := ((n, 0), (0, 0))
private def gAdd (z w : GaussNat) : GaussNat := (sAdd z.1 w.1, sAdd z.2 w.2)
private def gSub (z w : GaussNat) : GaussNat := (sSub z.1 w.1, sSub z.2 w.2)
private def gMul (z w : GaussNat) : GaussNat :=
  (sSub (sMul z.1 w.1) (sMul z.2 w.2), sAdd (sMul z.1 w.2) (sMul z.2 w.1))
private def gConj (z : GaussNat) : GaussNat := (z.1, sNeg z.2)
private def gNormSq (z : GaussNat) : ℕ := sSq z.1 + sSq z.2
private def gScaleNat (k : ℕ) (z : GaussNat) : GaussNat :=
  ((k * z.1.1, k * z.1.2), (k * z.2.1, k * z.2.2))

private lemma gToComplex_zero : gToComplex gZero = 0 := by
  apply Complex.ext <;> simp [gToComplex, gZero, sToReal]

private lemma gToComplex_ofNat (n : ℕ) : gToComplex (gOfNat n) = (n : ℂ) := by
  apply Complex.ext <;> simp [gToComplex, gOfNat, sToReal]

private lemma gToComplex_add (z w : GaussNat) :
    gToComplex (gAdd z w) = gToComplex z + gToComplex w := by
  apply Complex.ext <;> simp [gToComplex, gAdd, sToReal_add]

private lemma gToComplex_sub (z w : GaussNat) :
    gToComplex (gSub z w) = gToComplex z - gToComplex w := by
  apply Complex.ext <;> simp [gToComplex, gSub, sToReal_sub]

private lemma gToComplex_mul (z w : GaussNat) :
    gToComplex (gMul z w) = gToComplex z * gToComplex w := by
  apply Complex.ext <;> simp [gToComplex, gMul, sToReal_sub, sToReal_add, sToReal_mul]

private lemma gToComplex_conj (z : GaussNat) :
    gToComplex (gConj z) = star (gToComplex z) := by
  apply Complex.ext <;> simp [gToComplex, gConj, sToReal_neg]

private lemma gNormSq_cast (z : GaussNat) : (gNormSq z : ℝ) = ‖gToComplex z‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, gNormSq, Nat.cast_add, sSq_cast, sSq_cast]
  simp [gToComplex, sq]

private lemma gToComplex_scaleNat (k : ℕ) (z : GaussNat) :
    gToComplex (gScaleNat k z) = (k : ℂ) * gToComplex z := by
  apply Complex.ext <;> simp [gToComplex, gScaleNat, sToReal] <;> ring

private def sumNat (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumNat f n + f n

private lemma sumNat_eq_sum (f : ℕ → ℕ) (n : ℕ) :
    sumNat f n = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih => rw [sumNat, ih, Fin.sum_univ_castSucc]; rfl

private def sumGauss (f : ℕ → GaussNat) : ℕ → GaussNat
  | 0 => gZero
  | n + 1 => gAdd (sumGauss f n) (f n)

private lemma gToComplex_sumGauss (f : ℕ → GaussNat) (n : ℕ) :
    gToComplex (sumGauss f n) = ∑ i : Fin n, gToComplex (f i.val) := by
  induction n with
  | zero => simp [sumGauss, gToComplex_zero]
  | succ n ih => rw [sumGauss, gToComplex_add, ih, Fin.sum_univ_castSucc]; rfl

/-! ### `Primrec` and `Computable` combinators -/

private lemma primrec_sAdd : Primrec₂ sAdd :=
  Primrec₂.mk <| Primrec.pair
    (Primrec.nat_add.comp (Primrec.fst.comp .fst) (Primrec.fst.comp .snd))
    (Primrec.nat_add.comp (Primrec.snd.comp .fst) (Primrec.snd.comp .snd))

private lemma primrec_sSub : Primrec₂ sSub :=
  Primrec₂.mk <| Primrec.pair
    (Primrec.nat_add.comp (Primrec.fst.comp .fst) (Primrec.snd.comp .snd))
    (Primrec.nat_add.comp (Primrec.snd.comp .fst) (Primrec.fst.comp .snd))

private lemma primrec_sNeg : Primrec sNeg :=
  Primrec.pair Primrec.snd Primrec.fst

private lemma primrec_sMul : Primrec₂ sMul :=
  Primrec₂.mk <| Primrec.pair
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.fst.comp .fst) (Primrec.fst.comp .snd))
      (Primrec.nat_mul.comp (Primrec.snd.comp .fst) (Primrec.snd.comp .snd)))
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.fst.comp .fst) (Primrec.snd.comp .snd))
      (Primrec.nat_mul.comp (Primrec.snd.comp .fst) (Primrec.fst.comp .snd)))

private lemma primrec_sSq : Primrec sSq :=
  let d := Primrec.nat_add.comp (Primrec.nat_sub.comp .fst .snd) (Primrec.nat_sub.comp .snd .fst)
  Primrec.nat_mul.comp d d

private lemma primrec_gOfNat : Primrec gOfNat :=
  Primrec.pair (Primrec.pair .id (.const 0)) (.const (0, 0))

private lemma primrec_gAdd : Primrec₂ gAdd :=
  Primrec₂.mk <| Primrec.pair
    (primrec_sAdd.comp (Primrec.fst.comp .fst) (Primrec.fst.comp .snd))
    (primrec_sAdd.comp (Primrec.snd.comp .fst) (Primrec.snd.comp .snd))

private lemma primrec_gSub : Primrec₂ gSub :=
  Primrec₂.mk <| Primrec.pair
    (primrec_sSub.comp (Primrec.fst.comp .fst) (Primrec.fst.comp .snd))
    (primrec_sSub.comp (Primrec.snd.comp .fst) (Primrec.snd.comp .snd))

private lemma primrec_gMul : Primrec₂ gMul :=
  Primrec₂.mk <| Primrec.pair
    (primrec_sSub.comp
      (primrec_sMul.comp (Primrec.fst.comp .fst) (Primrec.fst.comp .snd))
      (primrec_sMul.comp (Primrec.snd.comp .fst) (Primrec.snd.comp .snd)))
    (primrec_sAdd.comp
      (primrec_sMul.comp (Primrec.fst.comp .fst) (Primrec.snd.comp .snd))
      (primrec_sMul.comp (Primrec.snd.comp .fst) (Primrec.fst.comp .snd)))

private lemma primrec_gConj : Primrec gConj :=
  Primrec.pair Primrec.fst (primrec_sNeg.comp Primrec.snd)

private lemma primrec_gNormSq : Primrec gNormSq :=
  Primrec.nat_add.comp (primrec_sSq.comp .fst) (primrec_sSq.comp .snd)

private lemma primrec_gScaleNat : Primrec₂ gScaleNat :=
  Primrec₂.mk <| Primrec.pair
    (Primrec.pair
      (Primrec.nat_mul.comp .fst (Primrec.fst.comp (Primrec.fst.comp .snd)))
      (Primrec.nat_mul.comp .fst (Primrec.snd.comp (Primrec.fst.comp .snd))))
    (Primrec.pair
      (Primrec.nat_mul.comp .fst (Primrec.fst.comp (Primrec.snd.comp .snd)))
      (Primrec.nat_mul.comp .fst (Primrec.snd.comp (Primrec.snd.comp .snd))))

private lemma computable_sumNat {α : Type*} [Primcodable α] {n : α → ℕ} {f : α → ℕ → ℕ}
    (hn : Computable n) (hf : Computable₂ f) :
    Computable fun a => sumNat (f a) (n a) :=
  (Computable.nat_rec hn (Computable.const 0)
    (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
      (hf.comp Computable.fst (Computable.fst.comp Computable.snd))).to₂).of_eq fun a => by
    induction n a with
    | zero => rfl
    | succ k ih => simp [sumNat, ih]

private lemma computable_sumGauss {α : Type*} [Primcodable α] {n : α → ℕ} {f : α → ℕ → GaussNat}
    (hn : Computable n) (hf : Computable₂ f) :
    Computable fun a => sumGauss (f a) (n a) :=
  (Computable.nat_rec hn (Computable.const gZero)
    (primrec_gAdd.to_comp.comp (Computable.snd.comp Computable.snd)
      (hf.comp Computable.fst (Computable.fst.comp Computable.snd))).to₂).of_eq fun a => by
    induction n a with
    | zero => rfl
    | succ k ih => simp [sumGauss, ih]

private lemma primrec_nat_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.mk <| (Primrec.nat_rec' Primrec.snd (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.fst)).to₂).of_eq
    fun ⟨a, n⟩ => by
      induction n with
      | zero => rfl
      | succ k ih => simp [Nat.pow_succ, ih]

private lemma computable_poly_eval (p : Polynomial ℕ) :
    Computable fun n : ℕ => p.eval n := by
  let cs : List ℕ := (List.range (p.natDegree + 1)).map p.coeff
  have hcoeff : Computable fun i : ℕ => cs.getD i 0 :=
    (Primrec.option_getD.comp
      (Primrec.list_getElem?.comp (Primrec.const cs) Primrec.id) (Primrec.const 0)).to_comp
  have hterm : Computable₂ fun n i : ℕ => cs.getD i 0 * n ^ i :=
    Primrec.nat_mul.to_comp.comp (hcoeff.comp Computable.snd)
      (primrec_nat_pow.to_comp.comp Computable.fst Computable.snd)
  refine (computable_sumNat (Computable.const (p.natDegree + 1)) hterm).of_eq fun n => ?_
  rw [sumNat_eq_sum, Fin.sum_univ_eq_sum_range (fun i => cs.getD i 0 * n ^ i),
    Polynomial.eval_eq_sum_range]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hlt : i < p.natDegree + 1 := Finset.mem_range.mp hi
  simp [cs, hlt]

private def bitsOfNat (m k : ℕ) : List Bool :=
  (List.range m).map fun i => k.testBit i

private lemma bitsOfNat_eq_ofFn (m k : ℕ) :
    bitsOfNat m k = List.ofFn fun i : Fin m => k.testBit i.val := by
  apply List.ext_getElem
  · simp [bitsOfNat]
  · intro i h1 h2
    simp [bitsOfNat]

private lemma primrec_bitsOfNat : Primrec₂ bitsOfNat := by
  have hbit : Primrec₂ fun (p : ℕ × ℕ) (i : ℕ) => decide (p.2 / 2 ^ i % 2 = 1) :=
    Primrec₂.mk <| (Primrec.eq.comp
      (Primrec.nat_mod.comp
        (Primrec.nat_div.comp (Primrec.snd.comp Primrec.fst)
          (primrec_nat_pow.comp (Primrec.const 2) Primrec.snd))
        (Primrec.const 2))
      (Primrec.const 1)).decide
  exact Primrec₂.mk <| (Primrec.list_map (Primrec.list_range.comp Primrec.fst) hbit).of_eq
    fun ⟨m, k⟩ => by
      simp only [bitsOfNat, List.map_inj_left]
      intro i _
      rcases Nat.mod_two_eq_zero_or_one (k / 2 ^ i) with h | h <;>
        simp [Nat.testBit, Nat.shiftRight_eq_div_pow, h]

private noncomputable def bitVecEquiv (m : ℕ) : Fin (2 ^ m) ≃ (Fin m → Bool) :=
  Equiv.ofBijective (fun k i => k.val.testBit i.val) <| by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b h => Fin.ext ?_, by simp⟩
    refine Nat.eq_of_testBit_eq fun i => ?_
    by_cases hi : i < m
    · exact congrFun h ⟨i, hi⟩
    · rw [Nat.testBit_lt_two_pow (a.isLt.trans_le (Nat.pow_le_pow_right (by omega) (by omega))),
        Nat.testBit_lt_two_pow (b.isLt.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))]

private def firstMatch (f : ℕ → List Bool) (target : List Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    let prev := firstMatch f target k
    if prev < k then prev else if f k = target then k else k + 1

private lemma firstMatch_eq_of_lt {f : ℕ → List Bool} {target : List Bool} {k : ℕ}
    (h : firstMatch f target k < k) : f (firstMatch f target k) = target := by
  induction k with
  | zero => omega
  | succ k ih =>
    dsimp only [firstMatch] at h ⊢
    split_ifs at h ⊢ with h1 h2
    · exact ih h1
    · exact h2
    · omega

private lemma firstMatch_lt_and_eq {f : ℕ → List Bool} {target : List Bool} {k r : ℕ}
    (hr : r < k) (heq : f r = target) :
    firstMatch f target k < k ∧ f (firstMatch f target k) = target := by
  have hlt : firstMatch f target k < k := by
    induction k with
    | zero => omega
    | succ k ih =>
      dsimp only [firstMatch]
      split_ifs with h1 h2
      · omega
      · exact Nat.lt_succ_self k
      · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hr) with hr' | rfl
        · exact absurd (ih hr') h1
        · exact absurd heq h2
  exact ⟨hlt, firstMatch_eq_of_lt hlt⟩

private lemma computable_firstMatch {α : Type*} [Primcodable α]
    {f : α → ℕ → List Bool} {target : α → List Bool} {n : α → ℕ}
    (hf : Computable₂ f) (ht : Computable target) (hn : Computable n) :
    Computable fun a => firstMatch (f a) (target a) (n a) := by
  have hstep : Computable fun p : α × ℕ × ℕ =>
      bif decide (p.2.2 < p.2.1) then p.2.2
      else bif decide (f p.1 p.2.1 = target p.1) then p.2.1 else p.2.1 + 1 :=
    Computable.cond
      (Primrec.nat_lt.decide.to_comp.comp (Computable.snd.comp Computable.snd)
        (Computable.fst.comp Computable.snd))
      (Computable.snd.comp Computable.snd)
      (Computable.cond
        (Primrec.eq.decide.to_comp.comp
          (hf.comp Computable.fst (Computable.fst.comp Computable.snd))
          (ht.comp Computable.fst))
        (Computable.fst.comp Computable.snd)
        (Primrec.succ.to_comp.comp (Computable.fst.comp Computable.snd)))
  refine (Computable.nat_rec hn (Computable.const 0) hstep.to₂).of_eq fun a => ?_
  induction n a with
  | zero => rfl
  | succ k ih =>
    simp only [firstMatch, ih]
    by_cases h1 : firstMatch (f a) (target a) k < k
    · simp [h1]
    · by_cases h2 : f a k = target a <;> simp [h1, h2]

/-! ### Rounding approximation and finite-sum limits -/

private lemma tendsto_sum_finset {ι α E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] {l : Filter α} {s : Finset ι} {f : ι → α → E} {a : ι → E}
    (h : ∀ i ∈ s, Tendsto (f i) l (nhds (a i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private noncomputable def roundSigned (x : ℝ) : SignedNat :=
  if 0 ≤ ⌊x⌋ then (⌊x⌋.toNat, 0) else (0, (-⌊x⌋).toNat)

private lemma sToReal_roundSigned (x : ℝ) : sToReal (roundSigned x) = (⌊x⌋ : ℝ) := by
  unfold roundSigned sToReal
  split_ifs with h
  · have hcast : ((⌊x⌋.toNat : ℕ) : ℝ) = (⌊x⌋ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h
    simp [hcast]
  · have hneg : 0 ≤ -⌊x⌋ := by omega
    have hcast : (((-⌊x⌋).toNat : ℕ) : ℝ) = (-⌊x⌋ : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hneg
    simp [hcast]

private noncomputable def roundGauss (q : ℕ) (z : ℂ) : GaussNat :=
  (roundSigned ((q : ℝ) * z.re), roundSigned ((q : ℝ) * z.im))

private lemma tendsto_roundReal (x : ℝ) :
    Tendsto (fun q : ℕ => ((q : ℝ)⁻¹) * sToReal (roundSigned ((q : ℝ) * x))) atTop (nhds x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 1] with q hq
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  rw [sToReal_roundSigned, Real.norm_eq_abs]
  have h1 : (⌊(q : ℝ) * x⌋ : ℝ) ≤ (q : ℝ) * x := Int.floor_le _
  have h2 : (q : ℝ) * x - 1 < (⌊(q : ℝ) * x⌋ : ℝ) := Int.sub_one_lt_floor _
  have hmul : ((q : ℝ)⁻¹) * (⌊(q : ℝ) * x⌋ : ℝ) - x =
      ((q : ℝ)⁻¹) * ((⌊(q : ℝ) * x⌋ : ℝ) - (q : ℝ) * x) := by
    field_simp [hqpos.ne']
  rw [hmul, abs_mul, abs_of_pos (inv_pos.mpr hqpos)]
  have habs : |(⌊(q : ℝ) * x⌋ : ℝ) - (q : ℝ) * x| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith
  calc (q : ℝ)⁻¹ * |(⌊(q : ℝ) * x⌋ : ℝ) - (q : ℝ) * x|
      ≤ (q : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left habs (inv_nonneg.mpr hqpos.le)
    _ = (q : ℝ)⁻¹ := mul_one _

private lemma tendsto_roundGauss (z : ℂ) :
    Tendsto (fun q : ℕ => (((q : ℝ)⁻¹ : ℂ) * gToComplex (roundGauss q z))) atTop (nhds z) := by
  have hre := (Complex.continuous_ofReal.tendsto z.re).comp (tendsto_roundReal z.re)
  have him := (Complex.continuous_ofReal.tendsto z.im).comp (tendsto_roundReal z.im)
  have hcomb := hre.add (him.mul (tendsto_const_nhds (x := Complex.I)))
  rw [Complex.re_add_im] at hcomb
  refine hcomb.congr fun q => ?_
  apply Complex.ext <;> simp [gToComplex, roundGauss]

/-! ### Frobenius-norm slack POVM and Kronecker lower bound -/

private lemma posSemidef_smul_one_add_of_frobenius_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : Matrix ι ι ℂ} (hE : E.IsHermitian) {c : ℝ} (hc : 0 ≤ c)
    (hF : ∑ i, ∑ j, ‖E i j‖ ^ 2 ≤ c ^ 2) :
    ((c : ℂ) • (1 : Matrix ι ι ℂ) + E).PosSemidef := by
  have hHerm : ((c : ℂ) • (1 : Matrix ι ι ℂ) + E).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, hE.eq, Complex.star_def, Complex.conj_ofReal]
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hHerm, fun u => ?_⟩
  have hstar : star (star u ⬝ᵥ (((c : ℂ) • (1 : Matrix ι ι ℂ) + E) *ᵥ u)) =
      star u ⬝ᵥ (((c : ℂ) • (1 : Matrix ι ι ℂ) + E) *ᵥ u) := by
    simp only [dotProduct, mulVec, Pi.star_apply, star_sum, star_mul', star_star, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hij : star (((c : ℂ) • (1 : Matrix ι ι ℂ) + E) j i) =
        ((c : ℂ) • (1 : Matrix ι ι ℂ) + E) i j := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hHerm.eq i) j
    rw [hij]; ring
  have him : (0 : ℝ) = (star u ⬝ᵥ (((c : ℂ) • (1 : Matrix ι ι ℂ) + E) *ᵥ u)).im := by
    have h := congrArg Complex.im hstar
    simp only [Complex.star_def, Complex.conj_im] at h
    linarith
  refine Complex.nonneg_iff.mpr ⟨?_, him⟩
  have hnorm : (star u ⬝ᵥ u).re = ∑ i, ‖u i‖ ^ 2 := by
    simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def, Complex.conj_mul',
      ← Complex.ofReal_pow, Complex.ofReal_re]
  have hsplit : (star u ⬝ᵥ (((c : ℂ) • (1 : Matrix ι ι ℂ) + E) *ᵥ u)).re =
      c * (∑ i, ‖u i‖ ^ 2) + (star u ⬝ᵥ (E *ᵥ u)).re := by
    rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, hnorm]
  rw [hsplit]
  have hbound : |(star u ⬝ᵥ (E *ᵥ u)).re| ≤ c * ∑ i, ‖u i‖ ^ 2 := by
    have h1 : |(star u ⬝ᵥ (E *ᵥ u)).re| ≤ ‖star u ⬝ᵥ (E *ᵥ u)‖ := Complex.abs_re_le_norm _
    have h2 : ‖star u ⬝ᵥ (E *ᵥ u)‖ ≤ ∑ p : ι × ι, ‖E p.1 p.2‖ * (‖u p.1‖ * ‖u p.2‖) := by
      simp only [dotProduct, mulVec, Finset.mul_sum]
      calc ‖∑ i, ∑ j, star (u i) * (E i j * u j)‖
          ≤ ∑ i, ‖∑ j, star (u i) * (E i j * u j)‖ := norm_sum_le _ _
        _ ≤ ∑ i, ∑ j, ‖star (u i) * (E i j * u j)‖ :=
            Finset.sum_le_sum fun i _ => norm_sum_le _ _
        _ = ∑ p : ι × ι, ‖E p.1 p.2‖ * (‖u p.1‖ * ‖u p.2‖) := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            simp only [norm_mul, norm_star]
            ring
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι × ι))
      (fun p => ‖E p.1 p.2‖) (fun p => ‖u p.1‖ * ‖u p.2‖)
    have hsumU : (∑ p : ι × ι, (‖u p.1‖ * ‖u p.2‖) ^ 2) = (∑ i, ‖u i‖ ^ 2) ^ 2 := by
      rw [Fintype.sum_prod_type, sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hsumE : (∑ p : ι × ι, ‖E p.1 p.2‖ ^ 2) ≤ c ^ 2 := by
      rwa [Fintype.sum_prod_type]
    have hsq : (∑ p : ι × ι, ‖E p.1 p.2‖ * (‖u p.1‖ * ‖u p.2‖)) ^ 2 ≤
        (c * ∑ i, ‖u i‖ ^ 2) ^ 2 := by
      rw [mul_pow]
      rw [hsumU] at hcs
      exact hcs.trans (mul_le_mul_of_nonneg_right hsumE (sq_nonneg _))
    have hle : ∑ p : ι × ι, ‖E p.1 p.2‖ * (‖u p.1‖ * ‖u p.2‖) ≤ c * ∑ i, ‖u i‖ ^ 2 :=
      le_of_sq_le_sq hsq (mul_nonneg hc (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    exact h1.trans (h2.trans hle)
  linarith [(abs_le.mp hbound).1]

private lemma posSemidef_rem_of_frob_le {A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq ι]
    (C : A → Matrix ι ι ℂ)
    (hC : ∑ i, ∑ j, ‖(((15 / 16 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) -
      ∑ a, (C a)ᴴ * C a) i j‖ ^ 2 ≤ (1 / 16 : ℝ) ^ 2) :
    ((1 : Matrix ι ι ℂ) - ∑ a, (C a)ᴴ * C a).PosSemidef := by
  have hE : (((15 / 16 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - ∑ a, (C a)ᴴ * C a).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal, Matrix.conjTranspose_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ => by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hrem : (1 : Matrix ι ι ℂ) - ∑ a, (C a)ᴴ * C a =
      ((1 / 16 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) +
        (((15 / 16 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - ∑ a, (C a)ᴴ * C a) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    split_ifs <;> push_cast <;> ring
  rw [hrem]
  exact posSemidef_smul_one_add_of_frobenius_le hE (by norm_num) hC

private noncomputable def povmOfGramSlack {A ι : Type*} [Fintype A] [DecidableEq A]
    [Fintype ι] [DecidableEq ι] (a₀ : A) (C : A → Matrix ι ι ℂ)
    (hC : ∑ i, ∑ j, ‖(((15 / 16 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) -
      ∑ a, (C a)ᴴ * C a) i j‖ ^ 2 ≤ (1 / 16 : ℝ) ^ 2) :
    POVM A ι where
  effect a := (C a)ᴴ * C a + if a = a₀ then 1 - ∑ a', (C a')ᴴ * C a' else 0
  posSemidef a := by
    refine (Matrix.posSemidef_conjTranspose_mul_self (C a)).add ?_
    split_ifs
    · exact posSemidef_rem_of_frob_le C hC
    · exact Matrix.PosSemidef.zero
  sum_effect := by
    simp [Finset.sum_add_distrib]

private lemma gram_kronecker_le_povm_prob {A B ι κ : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (a₀ : A) (b₀ : B) (C : A → Matrix ι ι ℂ) (D : B → Matrix κ κ ℂ)
    (hC : ∑ i, ∑ j, ‖(((15 / 16 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) -
      ∑ a, (C a)ᴴ * C a) i j‖ ^ 2 ≤ (1 / 16 : ℝ) ^ 2)
    (hD : ∑ i, ∑ j, ‖(((15 / 16 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) -
      ∑ b, (D b)ᴴ * D b) i j‖ ^ 2 ≤ (1 / 16 : ℝ) ^ 2)
    (ψ : EuclideanSpace ℂ (ι × κ)) (a : A) (b : B) :
    ∑ k : ι, ∑ l : κ, ‖∑ i : ι, ∑ j : κ, C a k i * D b l j * ψ.ofLp (i, j)‖ ^ 2 ≤
      ((povmOfGramSlack a₀ C hC).kronecker (povmOfGramSlack b₀ D hD)).prob ψ (a, b) := by
  let M := povmOfGramSlack a₀ C hC
  let N := povmOfGramSlack b₀ D hD
  let RA := if a = a₀ then (1 : Matrix ι ι ℂ) - ∑ a', (C a')ᴴ * C a' else 0
  let RB := if b = b₀ then (1 : Matrix κ κ ℂ) - ∑ b', (D b')ᴴ * D b' else 0
  have hRA : RA.PosSemidef := by
    dsimp only [RA]; split_ifs
    · exact posSemidef_rem_of_frob_le C hC
    · exact Matrix.PosSemidef.zero
  have hRB : RB.PosSemidef := by
    dsimp only [RB]; split_ifs
    · exact posSemidef_rem_of_frob_le D hD
    · exact Matrix.PosSemidef.zero
  have hdiff : M.effect a ⊗ₖ N.effect b =
      ((C a)ᴴ * C a) ⊗ₖ ((D b)ᴴ * D b) + (RA ⊗ₖ N.effect b + ((C a)ᴴ * C a) ⊗ₖ RB) := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp only [M, N, povmOfGramSlack, RA, RB, Matrix.add_apply, kronecker_apply]
    ring
  have hpsd_rem : (RA ⊗ₖ N.effect b + ((C a)ᴴ * C a) ⊗ₖ RB).PosSemidef :=
    (hRA.kronecker (N.posSemidef b)).add
      ((Matrix.posSemidef_conjTranspose_mul_self (C a)).kronecker hRB)
  have hnonneg : 0 ≤ (star ψ.ofLp ⬝ᵥ
      ((RA ⊗ₖ N.effect b + ((C a)ᴴ * C a) ⊗ₖ RB) *ᵥ ψ.ofLp)).re :=
    (Complex.nonneg_iff.mp (hpsd_rem.dotProduct_mulVec_nonneg ψ.ofLp)).1
  have hgram : (star ψ.ofLp ⬝ᵥ ((((C a)ᴴ * C a) ⊗ₖ ((D b)ᴴ * D b)) *ᵥ ψ.ofLp)).re =
      ∑ k : ι, ∑ l : κ, ‖∑ i : ι, ∑ j : κ, C a k i * D b l j * ψ.ofLp (i, j)‖ ^ 2 := by
    have hkron : ((C a)ᴴ * C a) ⊗ₖ ((D b)ᴴ * D b) = (C a ⊗ₖ D b)ᴴ * (C a ⊗ₖ D b) := by
      rw [Matrix.conjTranspose_kronecker, Matrix.mul_kronecker_mul]
    rw [hkron, ← Matrix.mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]
    simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def, Complex.conj_mul',
      ← Complex.ofReal_pow, Complex.ofReal_re, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    congr 2
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, kronecker_apply]
  change _ ≤ (star ψ.ofLp ⬝ᵥ ((M.effect a ⊗ₖ N.effect b) *ᵥ ψ.ofLp)).re
  rw [hdiff, Matrix.add_mulVec, dotProduct_add, Complex.add_re, hgram]
  linarith

/-! ### Polynomial-time verifier extraction and game winning probability -/

private lemma exists_computable_of_computableInPolyTime {α β : Type*} {f : α → β}
    {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    (hf : ComputableInPolyTime f encIn encOut) :
    ∃ g : List Bool → List Bool, Computable g ∧ ∀ a, g (encIn a) = encOut (f a) := by
  obtain ⟨t, s, ht, -, k, State, hfin, tm, htm⟩ := hf.exists_bounds
  obtain ⟨c, d, hbound⟩ := polynomiallyBounded_iff_le.mp ht
  let stepBound : List Bool → ℕ := fun w => c * (w.length + 1) ^ d
  let g : List Bool → List Bool := fun w => (tm.runFor w (stepBound w)).getD []
  have hstep : Primrec stepBound :=
    Primrec.nat_mul.comp (Primrec.const c)
      (primrec_nat_pow.comp (Primrec.succ.comp Primrec.list_length) (Primrec.const d))
  have hg : Computable g :=
    (Primrec.option_getD.comp (tm.primrec_runFor.comp Primrec.id hstep) (Primrec.const [])).to_comp
  refine ⟨g, hg, fun a => ?_⟩
  obtain ⟨hcomp, htime, -⟩ := htm a
  let p := Turing.MultiTapeNTM.ComputationPath.ofDeterministic tm (encIn a) (stepBound (encIn a))
  have hh : (tm.runFrom (tm.initCfg (encIn a)) (stepBound (encIn a))).Halted :=
    htime p (hbound (encIn a).length)
  have hmem : encOut (f a) ∈ tm.runFor (encIn a) (stepBound (encIn a)) :=
    tm.mem_runFor_iff.mpr ⟨hh, hcomp.output_eq_of_halted hh⟩
  simp [g, Option.mem_def.mp hmem]

private lemma game_quantumWinProb_eq_sum {α : Type} (V : GameVerifier α) (enc : α ↪ List Bool)
    (a : α) {n m : ℕ}
    (S : QuantumStrategy (List Bool) (List Bool)
      (Fin (V.bound enc a) → Bool) (Fin (V.bound enc a) → Bool) (Fin n) (Fin m)) :
    (V.game enc a).quantumWinProb S =
      ((2 ^ V.bound enc a : ℕ) : ℝ)⁻¹ *
        ∑ r : Fin (2 ^ V.bound enc a), ∑ u : Fin (2 ^ V.bound enc a),
          ∑ v : Fin (2 ^ V.bound enc a),
            let q := V.sample (a, bitsOfNat (V.bound enc a) r.val)
            if V.decide (a, q, (bitsOfNat (V.bound enc a) u.val,
                bitsOfNat (V.bound enc a) v.val)) = true then
              S.prob q.1 q.2 (bitVecEquiv (V.bound enc a) u) (bitVecEquiv (V.bound enc a) v)
            else 0 := by
  classical
  let bLen := V.bound enc a
  let f : (Fin bLen → Bool) → List Bool × List Bool := fun r => V.sample (a, List.ofFn r)
  let law : PMF (Fin bLen → Bool) := PMF.uniformOfFintype (Fin bLen → Bool)
  have hpull := (V.game enc a).toSeeded.answersWinProb_pullbackSeed law f S.answers
  have heq : (V.game enc a).quantumWinProb S =
      ((V.game enc a).toSeeded.pullbackSeed law f).answersWinProb S.answers := by
    rw [TwoProverGame.quantumWinProb, TwoProverGame.answersWinProb, hpull]
    rfl
  rw [heq, SeededGame.answersWinProb_eq_sum]
  have hcard : Fintype.card (Fin bLen → Bool) = 2 ^ bLen := by simp
  simp only [SeededGame.pullbackSeed, TwoProverGame.toSeeded, GameVerifier.game, f, law,
    PMF.uniformOfFintype_apply, hcard, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ← Finset.mul_sum, Function.comp_apply, id_eq]
  congr 1
  rw [← (bitVecEquiv bLen).sum_comp]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← (bitVecEquiv bLen).sum_comp]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← (bitVecEquiv bLen).sum_comp]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [bitVecEquiv, Equiv.ofBijective_apply, bitsOfNat_eq_ofFn, Prod.mk.eta]
  split_ifs
  · rw [QuantumStrategy.answers_apply, ← QuantumStrategy.prob_eq,
      ENNReal.toReal_ofReal (S.prob_nonneg _ _ _ _)]
  · rfl

private lemma exists_quantumStrategy_lt_quantumWinProb {X Y A B : Type} [Fintype A] [Fintype B]
    (G : TwoProverGame X Y A B) {c : ℝ} (hc : 0 ≤ c) (hlt : c < G.quantumValue) :
    ∃ (n m : ℕ) (S : QuantumStrategy X Y A B (Fin n) (Fin m)), c < G.quantumWinProb S := by
  by_contra hall
  push Not at hall
  have hle : G.quantumValue ≤ c := G.quantumValue_le hc fun {ι κ} _ _ _ _ S => by
    rw [← G.quantumWinProb_reindex S (Fintype.equivFin ι) (Fintype.equivFin κ)]
    exact hall (Fintype.card ι) (Fintype.card κ) _
  linarith

/-! ### Shared 4D matrix table packing, Frobenius norm, and integer witness -/

private def entry4D (l : List GaussNat) (N d r u i j : ℕ) : GaussNat :=
  l.getD (((r * N + u) * d + i) * d + j) gZero

private def gram4D (l : List GaussNat) (N d r i j : ℕ) : GaussNat :=
  sumGauss (fun u => sumGauss (fun k =>
    gMul (gConj (entry4D l N d r u k i)) (entry4D l N d r u k j)) d) N

private def frob4D (l : List GaussNat) (N d q r : ℕ) : ℕ :=
  sumNat (fun i => sumNat (fun j =>
    gNormSq (gSub (if i = j then gOfNat (15 * q * q) else gZero)
      (gScaleNat 16 (gram4D l N d r i j)))) d) d

private lemma mul_add_div_right (a b d : ℕ) (hb : b < d) : (a * d + b) / d = a := by
  rw [mul_comm, Nat.mul_add_div (Nat.zero_lt_of_lt hb), Nat.div_eq_of_lt hb, add_zero]

private lemma mul_add_mod_right (a b d : ℕ) (hb : b < d) : (a * d + b) % d = b := by
  rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]

private lemma div_lt_of_lt_mul_right {a b c : ℕ} (h : a < b * c) : a / c < b :=
  Nat.div_lt_of_lt_mul (by rwa [mul_comm])

private def pack2D (n m : ℕ) (f : Fin n → Fin m → GaussNat) : List GaussNat :=
  List.ofFn fun idx : Fin (n * m) =>
    if h : m = 0 then gZero else
      f ⟨idx.val / m, div_lt_of_lt_mul_right idx.isLt⟩
        ⟨idx.val % m, Nat.mod_lt _ (Nat.pos_of_ne_zero h)⟩

private def pack4D (N d : ℕ) (f : Fin N → Fin N → Fin d → Fin d → GaussNat) : List GaussNat :=
  List.ofFn fun idx : Fin (N * N * d * d) =>
    if h : d = 0 ∨ N = 0 then gZero else
      have hd0 : 0 < d := Nat.pos_of_ne_zero (mt Or.inl h)
      have hN0 : 0 < N := Nat.pos_of_ne_zero (mt Or.inr h)
      let t1 := idx.val / d
      let t2 := t1 / d
      have ht1 : t1 < N * N * d := div_lt_of_lt_mul_right idx.isLt
      have ht2 : t2 < N * N := div_lt_of_lt_mul_right ht1
      f ⟨t2 / N, div_lt_of_lt_mul_right ht2⟩ ⟨t2 % N, Nat.mod_lt _ hN0⟩
        ⟨t1 % d, Nat.mod_lt _ hd0⟩ ⟨idx.val % d, Nat.mod_lt _ hd0⟩

private lemma entry4D_pack4D {N d : ℕ} (f : Fin N → Fin N → Fin d → Fin d → GaussNat)
    (r u : Fin N) (i j : Fin d) :
    entry4D (pack4D N d f) N d r.val u.val i.val j.val = f r u i j := by
  have hd0 : d ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)
  have hN0 : N ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt r.isLt)
  have hne : ¬(d = 0 ∨ N = 0) := by tauto
  have ht2_lt : r.val * N + u.val < N * N := by
    calc r.val * N + u.val < r.val * N + N := Nat.add_lt_add_left u.isLt _
      _ = (r.val + 1) * N := by ring
      _ ≤ N * N := Nat.mul_le_mul_right N r.isLt
  have ht1_lt : (r.val * N + u.val) * d + i.val < N * N * d := by
    calc (r.val * N + u.val) * d + i.val < (r.val * N + u.val) * d + d :=
          Nat.add_lt_add_left i.isLt _
      _ = (r.val * N + u.val + 1) * d := by ring
      _ ≤ N * N * d := Nat.mul_le_mul_right d ht2_lt
  have hidx : ((r.val * N + u.val) * d + i.val) * d + j.val < N * N * d * d := by
    calc ((r.val * N + u.val) * d + i.val) * d + j.val <
          ((r.val * N + u.val) * d + i.val) * d + d := Nat.add_lt_add_left j.isLt _
      _ = ((r.val * N + u.val) * d + i.val + 1) * d := by ring
      _ ≤ N * N * d * d := Nat.mul_le_mul_right d ht1_lt
  simp only [entry4D, pack4D, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hidx, ↓reduceDIte,
    Option.getD_some, hne]
  simp only [mul_add_div_right _ _ _ j.isLt, mul_add_mod_right _ _ _ j.isLt,
    mul_add_div_right _ _ _ i.isLt, mul_add_mod_right _ _ _ i.isLt,
    mul_add_div_right _ _ _ u.isLt, mul_add_mod_right _ _ _ u.isLt, Fin.eta]

private lemma frob4D_eq_complex (l : List GaussNat) (N d q r : ℕ) (hq : 0 < q) :
    (frob4D l N d q r : ℝ) = (16 * (q : ℝ) ^ 2) ^ 2 *
      ∑ i : Fin d, ∑ j : Fin d,
        ‖(((15 / 16 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) -
          ∑ u : Fin N,
            (Matrix.of fun a b : Fin d =>
                ((q : ℝ)⁻¹ : ℂ) * gToComplex (entry4D l N d r u.val a.val b.val))ᴴ *
            (Matrix.of fun a b : Fin d =>
                ((q : ℝ)⁻¹ : ℂ) * gToComplex (entry4D l N d r u.val a.val b.val))) i j‖ ^ 2 := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  simp only [frob4D, sumNat_eq_sum, Nat.cast_sum, Finset.mul_sum, gNormSq_cast]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hcentry : gToComplex (gSub (if i.val = j.val then gOfNat (15 * q * q) else gZero)
      (gScaleNat 16 (gram4D l N d r i.val j.val))) =
      ((16 * (q : ℝ) ^ 2 : ℝ) : ℂ) *
        (((15 / 16 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) -
          ∑ u : Fin N,
            (Matrix.of fun a b : Fin d =>
                ((q : ℝ)⁻¹ : ℂ) * gToComplex (entry4D l N d r u.val a.val b.val))ᴴ *
            (Matrix.of fun a b : Fin d =>
                ((q : ℝ)⁻¹ : ℂ) * gToComplex (entry4D l N d r u.val a.val b.val))) i j := by
    have hgram : gToComplex (gram4D l N d r i.val j.val) =
        ((q : ℝ) ^ 2 : ℂ) *
          (∑ u : Fin N,
            (Matrix.of fun a b : Fin d =>
                ((q : ℝ)⁻¹ : ℂ) * gToComplex (entry4D l N d r u.val a.val b.val))ᴴ *
            (Matrix.of fun a b : Fin d =>
                ((q : ℝ)⁻¹ : ℂ) * gToComplex (entry4D l N d r u.val a.val b.val))) i j := by
      simp only [gram4D, gToComplex_sumGauss, gToComplex_mul, gToComplex_conj, Matrix.sum_apply,
        Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun k _ => ?_
      simp only [star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal]
      field_simp [hq_pos.ne']
    rw [gToComplex_sub, gToComplex_scaleNat, hgram, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, gToComplex_ofNat, smul_eq_mul, mul_one]
      push_cast; ring
    · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      simp only [hij, hne, ↓reduceIte, gToComplex_zero, smul_eq_mul, mul_zero]
      push_cast; ring
  rw [hcentry, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow]

private abbrev StrategyWitness :=
  (ℕ × ℕ × ℕ) × (List GaussNat × List GaussNat × List GaussNat)

private def vAt (W : StrategyWitness) (i j : ℕ) : GaussNat :=
  W.2.1.getD (i * W.1.2.1 + j) gZero

private lemma getD_pack2D {n m : ℕ} (f : Fin n → Fin m → GaussNat) (i : Fin n) (j : Fin m) :
    (pack2D n m f).getD (i.val * m + j.val) gZero = f i j := by
  have hm0 : m ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt j.isLt)
  have hidx : i.val * m + j.val < n * m := by
    calc i.val * m + j.val < i.val * m + m := Nat.add_lt_add_left j.isLt _
      _ = (i.val + 1) * m := by ring
      _ ≤ n * m := Nat.mul_le_mul_right m i.isLt
  simp only [pack2D, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hidx, ↓reduceDIte,
    Option.getD_some, hm0]
  simp only [mul_add_div_right _ _ _ j.isLt, mul_add_mod_right _ _ _ j.isLt, Fin.eta]

private def rawPairEntry (N : ℕ) (W : StrategyWitness) (ra rb u v k l : ℕ) : ℕ :=
  gNormSq (sumGauss (fun i => sumGauss (fun j =>
    gMul (gMul (entry4D W.2.2.1 N W.1.1 ra u k i) (entry4D W.2.2.2 N W.1.2.1 rb v l j))
      (vAt W i j)) W.1.2.1) W.1.1)

private def rawPairTerm (N : ℕ) (W : StrategyWitness) (ra rb u v : ℕ) : ℕ :=
  sumNat (fun k => sumNat (fun l => rawPairEntry N W ra rb u v k l) W.1.2.1) W.1.1

private def rawScore (lenFn : List Bool → ℕ)
    (sampleBit : List Bool → List Bool → List Bool × List Bool)
    (decBit : List Bool → (List Bool × List Bool) × (List Bool × List Bool) → Bool)
    (w : List Bool) (W : StrategyWitness) : ℕ :=
  let bLen := lenFn w
  let N := 2 ^ bLen
  let qx : ℕ → List Bool := fun r => (sampleBit w (bitsOfNat bLen r)).1
  let qy : ℕ → List Bool := fun r => (sampleBit w (bitsOfNat bLen r)).2
  sumNat (fun r =>
    let ra := firstMatch qx (qx r) N
    let rb := firstMatch qy (qy r) N
    let qr := (qx r, qy r)
    sumNat (fun u =>
      sumNat (fun v =>
        if decBit w (qr, (bitsOfNat bLen u, bitsOfNat bLen v)) then
          rawPairTerm N W ra rb u v
        else 0) N) N) N

private def ValidWitness (lenFn : List Bool → ℕ)
    (sampleBit : List Bool → List Bool → List Bool × List Bool)
    (decBit : List Bool → (List Bool × List Bool) × (List Bool × List Bool) → Bool)
    (w : List Bool) (W : StrategyWitness) : Prop :=
  let N := 2 ^ lenFn w
  let q := W.1.2.2 + 1
  0 < sumNat (fun i => sumNat (fun j => gNormSq (vAt W i j)) W.1.2.1) W.1.1 ∧
    (∀ r < N, frob4D W.2.2.1 N W.1.1 q r ≤ q ^ 4) ∧
    (∀ r < N, frob4D W.2.2.2 N W.1.2.1 q r ≤ q ^ 4) ∧
    3 * N * q ^ 4 * sumNat (fun i => sumNat (fun j => gNormSq (vAt W i j)) W.1.2.1) W.1.1 <
      4 * rawScore lenFn sampleBit decBit w W

private lemma computable_list_getD_gZero {α : Type} [Primcodable α]
    {l : α → List GaussNat} {idx : α → ℕ} (hl : Computable l) (hi : Computable idx) :
    Computable fun a => (l a).getD (idx a) gZero :=
  (Primrec.option_getD.to_comp.comp
    (Primrec.list_getElem?.to_comp.comp hl hi) (Computable.const gZero)).of_eq fun a => by
    simp [List.getD]

private lemma computable_entry4D {γ : Type} [Primcodable γ]
    {l : γ → List GaussNat} {N d r u i j : γ → ℕ}
    (hl : Computable l) (hN : Computable N) (hd : Computable d)
    (hr : Computable r) (hu : Computable u) (hi : Computable i) (hj : Computable j) :
    Computable fun x => entry4D (l x) (N x) (d x) (r x) (u x) (i x) (j x) :=
  computable_list_getD_gZero hl <|
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp
        (Primrec.nat_add.to_comp.comp
          (Primrec.nat_mul.to_comp.comp
            (Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp hr hN) hu) hd)
          hi) hd) hj

private lemma computable_frob4D {γ : Type} [Primcodable γ]
    {l : γ → List GaussNat} {N d q r : γ → ℕ}
    (hl : Computable l) (hN : Computable N) (hd : Computable d)
    (hq : Computable q) (hr : Computable r) :
    Computable fun x => frob4D (l x) (N x) (d x) (q x) (r x) := by
  have hgram : Computable fun p : (γ × ℕ) × ℕ =>
      gram4D (l p.1.1) (N p.1.1) (d p.1.1) (r p.1.1) p.1.2 p.2 :=
    computable_sumGauss (hN.comp (Computable.fst.comp Computable.fst)) <| Computable₂.mk <|
      computable_sumGauss
        (hd.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))) <| Computable₂.mk <|
        primrec_gMul.to_comp.comp
          (primrec_gConj.to_comp.comp
            (computable_entry4D
              (hl.comp (Computable.fst.comp (Computable.fst.comp
                (Computable.fst.comp Computable.fst))))
              (hN.comp (Computable.fst.comp (Computable.fst.comp
                (Computable.fst.comp Computable.fst))))
              (hd.comp (Computable.fst.comp (Computable.fst.comp
                (Computable.fst.comp Computable.fst))))
              (hr.comp (Computable.fst.comp (Computable.fst.comp
                (Computable.fst.comp Computable.fst))))
              (Computable.snd.comp Computable.fst) Computable.snd
              (Computable.snd.comp (Computable.fst.comp (Computable.fst.comp Computable.fst)))))
          (computable_entry4D
            (hl.comp (Computable.fst.comp (Computable.fst.comp
              (Computable.fst.comp Computable.fst))))
            (hN.comp (Computable.fst.comp (Computable.fst.comp
              (Computable.fst.comp Computable.fst))))
            (hd.comp (Computable.fst.comp (Computable.fst.comp
              (Computable.fst.comp Computable.fst))))
            (hr.comp (Computable.fst.comp (Computable.fst.comp
              (Computable.fst.comp Computable.fst))))
            (Computable.snd.comp Computable.fst) Computable.snd
            (Computable.snd.comp (Computable.fst.comp Computable.fst)))
  exact computable_sumNat hd <| Computable₂.mk <|
    computable_sumNat (hd.comp Computable.fst) <| Computable₂.mk <|
      primrec_gNormSq.to_comp.comp <| primrec_gSub.to_comp.comp
        ((Computable.cond
          (Primrec.eq.decide.to_comp.comp (Computable.snd.comp Computable.fst) Computable.snd)
          (primrec_gOfNat.to_comp.comp
            (Primrec.nat_mul.to_comp.comp
              (Primrec.nat_mul.to_comp.comp (Computable.const 15)
                (hq.comp (Computable.fst.comp Computable.fst)))
              (hq.comp (Computable.fst.comp Computable.fst))))
          (Computable.const gZero)).of_eq fun p => by
            by_cases hij : p.1.2 = p.2 <;> simp [hij])
        (primrec_gScaleNat.to_comp.comp (Computable.const 16) hgram)

private lemma computable_vAt {γ : Type} [Primcodable γ]
    {W : γ → StrategyWitness} {i j : γ → ℕ}
    (hW : Computable W) (hi : Computable i) (hj : Computable j) :
    Computable fun x => vAt (W x) (i x) (j x) :=
  computable_list_getD_gZero (Computable.fst.comp (Computable.snd.comp hW))
    (Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp hi
        (Computable.fst.comp (Computable.snd.comp (Computable.fst.comp hW)))) hj)

private lemma computable_rawPairEntry {γ : Type} [Primcodable γ]
    {N : γ → ℕ} {W : γ → StrategyWitness} {ra rb u v k l : γ → ℕ}
    (hN : Computable N) (hW : Computable W) (hra : Computable ra) (hrb : Computable rb)
    (hu : Computable u) (hv : Computable v) (hk : Computable k) (hl : Computable l) :
    Computable fun x => rawPairEntry (N x) (W x) (ra x) (rb x) (u x) (v x) (k x) (l x) := by
  have hn : Computable fun x => (W x).1.1 := Computable.fst.comp (Computable.fst.comp hW)
  have hm : Computable fun x => (W x).1.2.1 :=
    Computable.fst.comp (Computable.snd.comp (Computable.fst.comp hW))
  have hx : Computable fun q : (γ × ℕ) × ℕ => q.1.1 := Computable.fst.comp Computable.fst
  have hWx := hW.comp hx
  exact primrec_gNormSq.to_comp.comp <| computable_sumGauss hn <| Computable₂.mk <|
    computable_sumGauss (hm.comp Computable.fst) <| Computable₂.mk <|
      primrec_gMul.to_comp.comp
        (primrec_gMul.to_comp.comp
          (computable_entry4D
            (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp hWx)))
            (hN.comp hx) (hn.comp hx) (hra.comp hx) (hu.comp hx) (hk.comp hx)
            (Computable.snd.comp Computable.fst))
          (computable_entry4D
            (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp hWx)))
            (hN.comp hx) (hm.comp hx) (hrb.comp hx) (hv.comp hx) (hl.comp hx)
            Computable.snd))
        (computable_vAt hWx (Computable.snd.comp Computable.fst) Computable.snd)

private lemma computable_rawPairTerm {γ : Type} [Primcodable γ]
    {N : γ → ℕ} {W : γ → StrategyWitness} {ra rb u v : γ → ℕ}
    (hN : Computable N) (hW : Computable W) (hra : Computable ra) (hrb : Computable rb)
    (hu : Computable u) (hv : Computable v) :
    Computable fun x => rawPairTerm (N x) (W x) (ra x) (rb x) (u x) (v x) := by
  have hn : Computable fun x => (W x).1.1 := Computable.fst.comp (Computable.fst.comp hW)
  have hm : Computable fun x => (W x).1.2.1 :=
    Computable.fst.comp (Computable.snd.comp (Computable.fst.comp hW))
  have hx : Computable fun q : (γ × ℕ) × ℕ => q.1.1 := Computable.fst.comp Computable.fst
  exact computable_sumNat hn <| Computable₂.mk <|
    computable_sumNat (hm.comp Computable.fst) <| Computable₂.mk <|
      computable_rawPairEntry (hN.comp hx) (hW.comp hx) (hra.comp hx) (hrb.comp hx)
        (hu.comp hx) (hv.comp hx) (Computable.snd.comp Computable.fst) Computable.snd

private lemma computable_rawScore {lenFn : List Bool → ℕ}
    {sampleBit : List Bool → List Bool → List Bool × List Bool}
    {decBit : List Bool → (List Bool × List Bool) × (List Bool × List Bool) → Bool}
    (hlen : Computable lenFn) (hsamp : Computable₂ sampleBit) (hdec : Computable₂ decBit) :
    Computable fun p : List Bool × StrategyWitness => rawScore lenFn sampleBit decBit p.1 p.2 := by
  have hN : Computable fun p : List Bool × StrategyWitness => 2 ^ lenFn p.1 :=
    primrec_nat_pow.to_comp.comp (Computable.const 2) (hlen.comp Computable.fst)
  have hqx : Computable₂ fun (w : List Bool) (r : ℕ) => (sampleBit w (bitsOfNat (lenFn w) r)).1 :=
    Computable₂.mk <| Computable.fst.comp <|
      hsamp.comp Computable.fst (primrec_bitsOfNat.to_comp.comp (hlen.comp Computable.fst)
        Computable.snd)
  have hqy : Computable₂ fun (w : List Bool) (r : ℕ) => (sampleBit w (bitsOfNat (lenFn w) r)).2 :=
    Computable₂.mk <| Computable.snd.comp <|
      hsamp.comp Computable.fst (primrec_bitsOfNat.to_comp.comp (hlen.comp Computable.fst)
        Computable.snd)
  have mkFirstMatch : ∀ {f : List Bool → ℕ → List Bool}, Computable₂ f →
      Computable fun q : (List Bool × StrategyWitness) × ℕ =>
        firstMatch (f q.1.1) (f q.1.1 q.2) (2 ^ lenFn q.1.1) := fun hf =>
    computable_firstMatch
      (hf.comp (Computable.fst.comp (Computable.fst.comp Computable.fst)) Computable.snd).to₂
      (hf.comp (Computable.fst.comp Computable.fst) Computable.snd)
      (hN.comp Computable.fst)
  have hra := mkFirstMatch hqx
  have hrb := mkFirstMatch hqy
  refine computable_sumNat hN <| Computable₂.mk <|
    computable_sumNat (hN.comp Computable.fst) <| Computable₂.mk <|
      computable_sumNat (hN.comp (Computable.fst.comp Computable.fst)) <| Computable₂.mk ?_
  let Q := (((List Bool × StrategyWitness) × ℕ) × ℕ) × ℕ
  have hp : Computable fun q : Q => q.1.1.1 :=
    Computable.fst.comp (Computable.fst.comp Computable.fst)
  have hpr : Computable fun q : Q => q.1.1 := Computable.fst.comp Computable.fst
  have hw : Computable fun q : Q => q.1.1.1.1 := Computable.fst.comp hp
  have hr : Computable fun q : Q => q.1.1.2 := Computable.snd.comp hpr
  have hu : Computable fun q : Q => q.1.2 := Computable.snd.comp Computable.fst
  have hv : Computable fun q : Q => q.2 := Computable.snd
  have hcond : Computable fun q : Q =>
      decBit q.1.1.1.1
        (((sampleBit q.1.1.1.1 (bitsOfNat (lenFn q.1.1.1.1) q.1.1.2)).1,
          (sampleBit q.1.1.1.1 (bitsOfNat (lenFn q.1.1.1.1) q.1.1.2)).2),
         (bitsOfNat (lenFn q.1.1.1.1) q.1.2, bitsOfNat (lenFn q.1.1.1.1) q.2)) :=
    hdec.comp hw <| Computable.pair
      (Computable.pair (hqx.comp hw hr) (hqy.comp hw hr))
      (Computable.pair (primrec_bitsOfNat.to_comp.comp (hlen.comp hw) hu)
        (primrec_bitsOfNat.to_comp.comp (hlen.comp hw) hv))
  have hpair : Computable fun q : Q =>
      rawPairTerm (2 ^ lenFn q.1.1.1.1) q.1.1.1.2
        (firstMatch (fun r' => (sampleBit q.1.1.1.1 (bitsOfNat (lenFn q.1.1.1.1) r')).1)
          (sampleBit q.1.1.1.1 (bitsOfNat (lenFn q.1.1.1.1) q.1.1.2)).1 (2 ^ lenFn q.1.1.1.1))
        (firstMatch (fun r' => (sampleBit q.1.1.1.1 (bitsOfNat (lenFn q.1.1.1.1) r')).2)
          (sampleBit q.1.1.1.1 (bitsOfNat (lenFn q.1.1.1.1) q.1.1.2)).2 (2 ^ lenFn q.1.1.1.1))
        q.1.2 q.2 :=
    computable_rawPairTerm (hN.comp hp) (Computable.snd.comp hp)
      (hra.comp hpr) (hrb.comp hpr) hu hv
  exact (Computable.cond hcond hpair (Computable.const 0)).of_eq fun q => by
    cases decBit q.1.1.1.1 _ <;> rfl

private lemma computablePred_frob4D_forall {γ : Type} [Primcodable γ]
    {l : γ → List GaussNat} {N d q : γ → ℕ}
    (hl : Computable l) (hN : Computable N) (hd : Computable d) (hq : Computable q) :
    ComputablePred fun x => ∀ r < N x, frob4D (l x) (N x) (d x) (q x) r ≤ (q x) ^ 4 :=
  ComputablePred.forall_lt
    (p := fun x r => frob4D (l x) (N x) (d x) (q x) r ≤ (q x) ^ 4)
    ((ComputablePred.nat_le
      (computable_frob4D (hl.comp Computable.fst) (hN.comp Computable.fst)
        (hd.comp Computable.fst) (hq.comp Computable.fst) Computable.snd)
      ((primrec_nat_pow.to_comp.comp hq (Computable.const 4)).comp Computable.fst)).of_eq
      fun ⟨_, _⟩ => Iff.rfl) hN

private lemma computable_validWitness {lenFn : List Bool → ℕ}
    {sampleBit : List Bool → List Bool → List Bool × List Bool}
    {decBit : List Bool → (List Bool × List Bool) × (List Bool × List Bool) → Bool}
    (hlen : Computable lenFn) (hsamp : Computable₂ sampleBit) (hdec : Computable₂ decBit) :
    ComputablePred (Function.uncurry (ValidWitness lenFn sampleBit decBit)) := by
  have hN : Computable fun p : List Bool × StrategyWitness => 2 ^ lenFn p.1 :=
    primrec_nat_pow.to_comp.comp (Computable.const 2) (hlen.comp Computable.fst)
  have hq : Computable fun p : List Bool × StrategyWitness => p.2.1.2.2 + 1 :=
    Primrec.succ.to_comp.comp
      (Computable.snd.comp (Computable.snd.comp (Computable.fst.comp Computable.snd)))
  have hq4 : Computable fun p : List Bool × StrategyWitness => (p.2.1.2.2 + 1) ^ 4 :=
    primrec_nat_pow.to_comp.comp hq (Computable.const 4)
  have hn : Computable fun p : List Bool × StrategyWitness => p.2.1.1 :=
    Computable.fst.comp (Computable.fst.comp Computable.snd)
  have hm : Computable fun p : List Bool × StrategyWitness => p.2.1.2.1 :=
    Computable.fst.comp (Computable.snd.comp (Computable.fst.comp Computable.snd))
  have hstateNorm : Computable fun p : List Bool × StrategyWitness =>
      sumNat (fun i => sumNat (fun j => gNormSq (vAt p.2 i j)) p.2.1.2.1) p.2.1.1 :=
    computable_sumNat hn <| Computable₂.mk <|
      computable_sumNat (hm.comp Computable.fst) <| Computable₂.mk <|
        primrec_gNormSq.to_comp.comp
          (computable_vAt (Computable.snd.comp (Computable.fst.comp Computable.fst))
            (Computable.snd.comp Computable.fst) Computable.snd)
  have h1 : ComputablePred fun p : List Bool × StrategyWitness =>
      0 < sumNat (fun i => sumNat (fun j => gNormSq (vAt p.2 i j)) p.2.1.2.1) p.2.1.1 :=
    ComputablePred.nat_lt (Computable.const 0) hstateNorm
  have h2 := computablePred_frob4D_forall
    (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))) hN hn hq
  have h3 := computablePred_frob4D_forall
    (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))) hN hm hq
  have h4 : ComputablePred fun p : List Bool × StrategyWitness =>
      3 * 2 ^ lenFn p.1 * (p.2.1.2.2 + 1) ^ 4 *
        sumNat (fun i => sumNat (fun j => gNormSq (vAt p.2 i j)) p.2.1.2.1) p.2.1.1 <
        4 * rawScore lenFn sampleBit decBit p.1 p.2 :=
    ComputablePred.nat_lt
      (Primrec.nat_mul.to_comp.comp
        (Primrec.nat_mul.to_comp.comp
          (Primrec.nat_mul.to_comp.comp (Computable.const 3) hN) hq4)
        hstateNorm)
      (Primrec.nat_mul.to_comp.comp (Computable.const 4) (computable_rawScore hlen hsamp hdec))
  exact (h1.and (h2.and (h3.and h4))).of_eq fun ⟨w, W⟩ => by
    simp only [ValidWitness, Function.uncurry]

/-! ### Soundness and completeness of the integer witness -/

private lemma slack_of_frob4D_le {bLen d q : ℕ} (hq : 0 < q) (l : List GaussNat) (r : ℕ)
    (hfrob : frob4D l (2 ^ bLen) d q r ≤ q ^ 4) :
    ∑ i : Fin d, ∑ j : Fin d,
      ‖(((15 / 16 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) -
        ∑ u : Fin bLen → Bool,
          (Matrix.of fun a b : Fin d => ((q : ℝ)⁻¹ : ℂ) *
            gToComplex (entry4D l (2 ^ bLen) d r ((bitVecEquiv bLen).symm u).val a.val b.val))ᴴ *
          (Matrix.of fun a b : Fin d => ((q : ℝ)⁻¹ : ℂ) *
            gToComplex (entry4D l (2 ^ bLen) d r ((bitVecEquiv bLen).symm u).val a.val b.val)))
        i j‖ ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hsum_eq : (∑ u : Fin bLen → Bool,
      (Matrix.of fun a b : Fin d => ((q : ℝ)⁻¹ : ℂ) *
        gToComplex (entry4D l (2 ^ bLen) d r ((bitVecEquiv bLen).symm u).val a.val b.val))ᴴ *
      (Matrix.of fun a b : Fin d => ((q : ℝ)⁻¹ : ℂ) *
        gToComplex (entry4D l (2 ^ bLen) d r ((bitVecEquiv bLen).symm u).val a.val b.val))) =
      ∑ u : Fin (2 ^ bLen),
        (Matrix.of fun a b : Fin d => ((q : ℝ)⁻¹ : ℂ) *
          gToComplex (entry4D l (2 ^ bLen) d r u.val a.val b.val))ᴴ *
        (Matrix.of fun a b : Fin d => ((q : ℝ)⁻¹ : ℂ) *
          gToComplex (entry4D l (2 ^ bLen) d r u.val a.val b.val)) := by
    rw [← (bitVecEquiv bLen).sum_comp]
    simp only [Equiv.symm_apply_apply]
  rw [hsum_eq]
  set S : ℝ := ∑ i : Fin d, ∑ j : Fin d,
    ‖(((15 / 16 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) -
      ∑ u : Fin (2 ^ bLen),
        (Matrix.of fun a b : Fin d => ((q : ℝ)⁻¹ : ℂ) *
          gToComplex (entry4D l (2 ^ bLen) d r u.val a.val b.val))ᴴ *
        (Matrix.of fun a b : Fin d => ((q : ℝ)⁻¹ : ℂ) *
          gToComplex (entry4D l (2 ^ bLen) d r u.val a.val b.val))) i j‖ ^ 2
  have hmul : (16 * (q : ℝ) ^ 2) ^ 2 * S ≤ (16 * (q : ℝ) ^ 2) ^ 2 * (1 / 16 : ℝ) ^ 2 := by
    rw [← frob4D_eq_complex l (2 ^ bLen) d q r hq]
    have hle : (frob4D l (2 ^ bLen) d q r : ℝ) ≤ (q : ℝ) ^ 4 := by exact_mod_cast hfrob
    calc (frob4D l (2 ^ bLen) d q r : ℝ) ≤ (q : ℝ) ^ 4 := hle
      _ = (16 * (q : ℝ) ^ 2) ^ 2 * (1 / 16 : ℝ) ^ 2 := by ring
  exact le_of_mul_le_mul_left hmul (by positivity)

private lemma frob4D_le_pow_four_of_slack_le {N d q r : ℕ} (hq : 0 < q) (l : List GaussNat)
    (M : Fin N → Matrix (Fin d) (Fin d) ℂ)
    (hmat : ∀ u : Fin N,
      (Matrix.of fun i j : Fin d =>
        ((q : ℝ)⁻¹ : ℂ) * gToComplex (entry4D l N d r u.val i.val j.val)) = M u)
    (hslack : ∑ i : Fin d, ∑ j : Fin d,
      ‖(((15 / 16 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) -
        ∑ u : Fin N, (M u)ᴴ * M u) i j‖ ^ 2 ≤ (1 / 16 : ℝ) ^ 2) :
    frob4D l N d q r ≤ q ^ 4 := by
  have hle : (frob4D l N d q r : ℝ) ≤ (q : ℝ) ^ 4 := by
    rw [frob4D_eq_complex l N d q r hq]
    simp_rw [hmat]
    calc (16 * (q : ℝ) ^ 2) ^ 2 * _ ≤ (16 * (q : ℝ) ^ 2) ^ 2 * (1 / 16 : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hslack (by positivity)
      _ = (q : ℝ) ^ 4 := by ring
  exact_mod_cast hle

private lemma rawPairTerm_div_le_kronecker_prob {bLen : ℕ} (W : StrategyWitness)
    (ra rb : ℕ) (u v : Fin (2 ^ bLen))
    (CA : (Fin bLen → Bool) → Matrix (Fin W.1.1) (Fin W.1.1) ℂ)
    (DB : (Fin bLen → Bool) → Matrix (Fin W.1.2.1) (Fin W.1.2.1) ℂ)
    (hCA_def : ∀ w i j, CA w i j = (((W.1.2.2 + 1 : ℕ) : ℝ)⁻¹ : ℂ) *
      gToComplex (entry4D W.2.2.1 (2 ^ bLen) W.1.1 ra
        ((bitVecEquiv bLen).symm w).val i.val j.val))
    (hDB_def : ∀ w i j, DB w i j = (((W.1.2.2 + 1 : ℕ) : ℝ)⁻¹ : ℂ) *
      gToComplex (entry4D W.2.2.2 (2 ^ bLen) W.1.2.1 rb
        ((bitVecEquiv bLen).symm w).val i.val j.val))
    (hCA_slack : ∑ i : Fin W.1.1, ∑ j : Fin W.1.1,
      ‖(((15 / 16 : ℝ) : ℂ) • (1 : Matrix (Fin W.1.1) (Fin W.1.1) ℂ) -
        ∑ w, (CA w)ᴴ * CA w) i j‖ ^ 2 ≤ (1 / 16 : ℝ) ^ 2)
    (hDB_slack : ∑ i : Fin W.1.2.1, ∑ j : Fin W.1.2.1,
      ‖(((15 / 16 : ℝ) : ℂ) • (1 : Matrix (Fin W.1.2.1) (Fin W.1.2.1) ℂ) -
        ∑ w, (DB w)ᴴ * DB w) i j‖ ^ 2 ≤ (1 / 16 : ℝ) ^ 2)
    (a₀ : Fin bLen → Bool) :
    let stateSq := sumNat (fun i => sumNat (fun j => gNormSq (vAt W i j)) W.1.2.1) W.1.1
    let vVec : EuclideanSpace ℂ (Fin W.1.1 × Fin W.1.2.1) :=
      WithLp.toLp 2 fun p => gToComplex (vAt W p.1.val p.2.val)
    let ψ : EuclideanSpace ℂ (Fin W.1.1 × Fin W.1.2.1) := (‖vVec‖⁻¹ : ℝ) • vVec
    ((rawPairTerm (2 ^ bLen) W ra rb u.val v.val : ℝ) /
      ((((W.1.2.2 + 1 : ℕ) : ℝ) ^ 4) * (stateSq : ℝ))) ≤
      ((povmOfGramSlack a₀ CA hCA_slack).kronecker (povmOfGramSlack a₀ DB hDB_slack)).prob ψ
        (bitVecEquiv bLen u, bitVecEquiv bLen v) := by
  intro stateSq vVec ψ
  have hq_pos : (0 : ℝ) < (W.1.2.2 + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hvNormSq : ‖vVec‖ ^ 2 = (stateSq : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    simp only [stateSq, sumNat_eq_sum, Nat.cast_sum, gNormSq_cast, vVec]
  have hprob := gram_kronecker_le_povm_prob a₀ a₀ CA DB hCA_slack hDB_slack ψ
    (bitVecEquiv bLen u) (bitVecEquiv bLen v)
  refine le_trans (le_of_eq ?_) hprob
  simp only [rawPairTerm, rawPairEntry, sumNat_eq_sum, Nat.cast_sum, Finset.sum_div, gNormSq_cast]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  have hinner : ∑ i : Fin W.1.1, ∑ j : Fin W.1.2.1,
      CA (bitVecEquiv bLen u) k i * DB (bitVecEquiv bLen v) l j * ψ.ofLp (i, j) =
      (((((W.1.2.2 + 1 : ℕ) : ℝ) ^ 2 * ‖vVec‖)⁻¹ : ℝ) : ℂ) *
        gToComplex (sumGauss (fun i => sumGauss (fun j =>
          gMul (gMul (entry4D W.2.2.1 (2 ^ bLen) W.1.1 ra u.val k.val i)
            (entry4D W.2.2.2 (2 ^ bLen) W.1.2.1 rb v.val l.val j))
            (vAt W i j)) W.1.2.1) W.1.1) := by
    simp only [hCA_def, hDB_def, Equiv.symm_apply_apply, ψ, vVec, WithLp.ofLp_smul,
      Pi.smul_apply, Complex.real_smul, gToComplex_sumGauss, gToComplex_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_pow, mul_inv]
    ring
  rw [hinner, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
    inv_pow, mul_pow, ← pow_mul, hvNormSq, div_eq_inv_mul]

private lemma soundness_of_validWitness {α : Type} (V : GameVerifier α) (enc : α ↪ List Bool)
    {lenFn : List Bool → ℕ}
    {sampleBit : List Bool → List Bool → List Bool × List Bool}
    {decBit : List Bool → (List Bool × List Bool) × (List Bool × List Bool) → Bool}
    (hlen : ∀ a, lenFn (enc a) = V.bound enc a)
    (hsamp : ∀ a r, sampleBit (enc a) r = V.sample (a, r))
    (hdec : ∀ a q uv, decBit (enc a) (q, uv) = V.decide (a, q, uv))
    {a : α} {W : StrategyWitness}
    (hW : ValidWitness lenFn sampleBit decBit (enc a) W) :
    3 / 4 < (V.game enc a).quantumValue := by
  classical
  rcases hW with ⟨hnorm_pos, hfrobA, hfrobB, hscore⟩
  let bLen := V.bound enc a
  let N := 2 ^ bLen
  let n := W.1.1
  let m := W.1.2.1
  let q := W.1.2.2 + 1
  let stateSq := sumNat (fun i => sumNat (fun j => gNormSq (vAt W i j)) m) n
  have hN_eq : 2 ^ lenFn (enc a) = N := by simp [N, bLen, hlen a]
  rw [hN_eq] at hfrobA hfrobB hscore
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pow_pos (by omega))
  let vVec : EuclideanSpace ℂ (Fin n × Fin m) :=
    WithLp.toLp 2 fun p => gToComplex (vAt W p.1.val p.2.val)
  have hvNorm_pos : 0 < ‖vVec‖ := by
    have hsq : ‖vVec‖ ^ 2 = (stateSq : ℝ) := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      simp only [stateSq, sumNat_eq_sum, Nat.cast_sum, gNormSq_cast, vVec]
    have hpos : (0 : ℝ) < ‖vVec‖ ^ 2 := hsq ▸ Nat.cast_pos.mpr hnorm_pos
    exact lt_of_le_of_ne (norm_nonneg _) (fun h => by simp [← h] at hpos)
  let ψ : EuclideanSpace ℂ (Fin n × Fin m) := (‖vVec‖⁻¹ : ℝ) • vVec
  let CA (r : Fin N) (u : Fin bLen → Bool) : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.of fun i j => ((q : ℝ)⁻¹ : ℂ) *
      gToComplex (entry4D W.2.2.1 N n r.val ((bitVecEquiv bLen).symm u).val i.val j.val)
  let DB (r : Fin N) (v : Fin bLen → Bool) : Matrix (Fin m) (Fin m) ℂ :=
    Matrix.of fun i j => ((q : ℝ)⁻¹ : ℂ) *
      gToComplex (entry4D W.2.2.2 N m r.val ((bitVecEquiv bLen).symm v).val i.val j.val)
  have hCA_slack (r : Fin N) :=
    slack_of_frob4D_le (Nat.succ_pos _) W.2.2.1 r.val (hfrobA r.val r.isLt)
  have hDB_slack (r : Fin N) :=
    slack_of_frob4D_le (Nat.succ_pos _) W.2.2.2 r.val (hfrobB r.val r.isLt)
  let qx : ℕ → List Bool := fun r => (V.sample (a, bitsOfNat bLen r)).1
  let qy : ℕ → List Bool := fun r => (V.sample (a, bitsOfNat bLen r)).2
  let a₀ : Fin bLen → Bool := fun _ => false
  let S : QuantumStrategy (List Bool) (List Bool)
      (Fin bLen → Bool) (Fin bLen → Bool) (Fin n) (Fin m) :=
    { state := ψ
      norm_state := by simp [ψ, norm_smul, hvNorm_pos.ne']
      alice := fun x =>
        if h : firstMatch qx x N < N then
          povmOfGramSlack a₀ (CA ⟨firstMatch qx x N, h⟩) (hCA_slack ⟨firstMatch qx x N, h⟩)
        else POVM.const a₀
      bob := fun y =>
        if h : firstMatch qy y N < N then
          povmOfGramSlack a₀ (DB ⟨firstMatch qy y N, h⟩) (hDB_slack ⟨firstMatch qy y N, h⟩)
        else POVM.const a₀ }
  have hwin : (rawScore lenFn sampleBit decBit (enc a) W : ℝ) /
      ((N : ℝ) * (q : ℝ) ^ 4 * (stateSq : ℝ)) ≤ (V.game enc a).quantumWinProb S := by
    rw [game_quantumWinProb_eq_sum V enc a S]
    simp only [rawScore, hlen a, hsamp a, hdec a, sumNat_eq_sum, Nat.cast_sum]
    rw [div_eq_inv_mul, mul_assoc (N : ℝ), mul_inv, mul_assoc, Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => ?_) (by positivity)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    simp only [Nat.cast_ite, Nat.cast_zero]
    split_ifs with hd
    · have hra_lt : firstMatch qx (qx r.val) N < N := (firstMatch_lt_and_eq r.isLt rfl).1
      have hrb_lt : firstMatch qy (qy r.val) N < N := (firstMatch_lt_and_eq r.isLt rfl).1
      have hterm := rawPairTerm_div_le_kronecker_prob W
        (firstMatch qx (qx r.val) N) (firstMatch qy (qy r.val) N) u v
        (CA ⟨firstMatch qx (qx r.val) N, hra_lt⟩) (DB ⟨firstMatch qy (qy r.val) N, hrb_lt⟩)
        (fun _ _ _ => rfl) (fun _ _ _ => rfl)
        (hCA_slack ⟨firstMatch qx (qx r.val) N, hra_lt⟩)
        (hDB_slack ⟨firstMatch qy (qy r.val) N, hrb_lt⟩) a₀
      have hS_prob : S.prob (qx r.val) (qy r.val) (bitVecEquiv bLen u) (bitVecEquiv bLen v) =
          ((povmOfGramSlack a₀ (CA ⟨firstMatch qx (qx r.val) N, hra_lt⟩)
              (hCA_slack ⟨firstMatch qx (qx r.val) N, hra_lt⟩)).kronecker
            (povmOfGramSlack a₀ (DB ⟨firstMatch qy (qy r.val) N, hrb_lt⟩)
              (hDB_slack ⟨firstMatch qy (qy r.val) N, hrb_lt⟩))).prob ψ
            (bitVecEquiv bLen u, bitVecEquiv bLen v) := by
        simp [QuantumStrategy.prob, S, hra_lt, hrb_lt]
      rw [show S.prob (V.sample (a, bitsOfNat bLen r.val)).1
          (V.sample (a, bitsOfNat bLen r.val)).2 (bitVecEquiv bLen u) (bitVecEquiv bLen v) =
        S.prob (qx r.val) (qy r.val) (bitVecEquiv bLen u) (bitVecEquiv bLen v) from rfl, hS_prob]
      simpa only [div_eq_inv_mul] using hterm
    · simp
  have hscore_real : (3 : ℝ) * N * (q : ℝ) ^ 4 * (stateSq : ℝ) <
      4 * (rawScore lenFn sampleBit decBit (enc a) W : ℝ) := by exact_mod_cast hscore
  have hden_pos : (0 : ℝ) < N * (q : ℝ) ^ 4 * (stateSq : ℝ) :=
    mul_pos (mul_pos hN_pos (pow_pos hq_pos 4)) (Nat.cast_pos.mpr hnorm_pos)
  have h34 : (3 / 4 : ℝ) < (rawScore lenFn sampleBit decBit (enc a) W : ℝ) /
      ((N : ℝ) * (q : ℝ) ^ 4 * (stateSq : ℝ)) := by
    rw [div_lt_div_iff₀ (by norm_num) hden_pos]; linarith
  exact h34.trans_le (hwin.trans ((V.game enc a).quantumWinProb_le_quantumValue S))

private lemma tendsto_frob_of_povm {bLen d : ℕ} (M : POVM (Fin bLen → Bool) (Fin d)) :
    let αc : ℝ := Real.sqrt (15 / 16)
    let A₀ (u : Fin (2 ^ bLen)) : Matrix (Fin d) (Fin d) ℂ :=
      (αc : ℂ) • M.sqrtEffect (bitVecEquiv bLen u)
    let Aq (q : ℕ) (u : Fin (2 ^ bLen)) : Matrix (Fin d) (Fin d) ℂ :=
      Matrix.of fun i j => ((q : ℝ)⁻¹ : ℂ) * gToComplex (roundGauss q (A₀ u i j))
    Tendsto (fun q => ∑ i : Fin d, ∑ j : Fin d,
      ‖(((15 / 16 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) -
        ∑ u, (Aq q u)ᴴ * Aq q u) i j‖ ^ 2) atTop (nhds 0) := by
  intro αc A₀ Aq
  have hαc_sq : αc ^ 2 = 15 / 16 := Real.sq_sqrt (by norm_num)
  have hA_lim : ∀ u i j, Tendsto (fun q => Aq q u i j) atTop (nhds (A₀ u i j)) :=
    fun u i j => tendsto_roundGauss (A₀ u i j)
  have hzero : ∑ i : Fin d, ∑ j : Fin d,
      ‖(((15 / 16 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) -
        ∑ u, (A₀ u)ᴴ * A₀ u) i j‖ ^ 2 = 0 := by
    have hsumA : ∑ u : Fin (2 ^ bLen), (A₀ u)ᴴ * A₀ u =
        ((15 / 16 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
      have h1 : ∀ u : Fin (2 ^ bLen), (A₀ u)ᴴ * A₀ u =
          ((15 / 16 : ℝ) : ℂ) • M.effect (bitVecEquiv bLen u) := fun u => by
        dsimp only [A₀]
        rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul, POVM.conjTranspose_sqrtEffect,
          POVM.sqrtEffect_mul_self, ← Complex.ofReal_mul, ← sq, hαc_sq]
      simp_rw [h1, ← Finset.smul_sum]
      rw [(bitVecEquiv bLen).sum_comp, M.sum_effect]
    simp [hsumA]
  rw [← hzero]
  refine tendsto_sum_finset fun i _ => tendsto_sum_finset fun j _ => ?_
  refine (Tendsto.norm ?_).pow 2
  simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  refine tendsto_const_nhds.sub (tendsto_sum_finset fun u _ => tendsto_sum_finset fun k _ => ?_)
  exact ((hA_lim u k i).star).mul (hA_lim u k j)

private lemma tendsto_rounded_score_of_strategy {α : Type}
    (V : GameVerifier α) (enc : α ↪ List Bool) (a : α) {n m : ℕ}
    (S : QuantumStrategy (List Bool) (List Bool)
      (Fin (V.bound enc a) → Bool) (Fin (V.bound enc a) → Bool) (Fin n) (Fin m)) :
    let bLen := V.bound enc a
    let N := 2 ^ bLen
    let qx : ℕ → List Bool := fun r => (V.sample (a, bitsOfNat bLen r)).1
    let qy : ℕ → List Bool := fun r => (V.sample (a, bitsOfNat bLen r)).2
    let αc : ℝ := Real.sqrt (15 / 16)
    let v₀ : Fin n → Fin m → ℂ := fun i j => S.state.ofLp (i, j)
    let A₀ (r u : Fin N) : Matrix (Fin n) (Fin n) ℂ :=
      (αc : ℂ) • (S.alice (qx r.val)).sqrtEffect (bitVecEquiv bLen u)
    let B₀ (r v : Fin N) : Matrix (Fin m) (Fin m) ℂ :=
      (αc : ℂ) • (S.bob (qy r.val)).sqrtEffect (bitVecEquiv bLen v)
    let vq (q : ℕ) (i : Fin n) (j : Fin m) : ℂ :=
      ((q : ℝ)⁻¹ : ℂ) * gToComplex (roundGauss q (v₀ i j))
    let Aq (q : ℕ) (r u : Fin N) : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.of fun i j => ((q : ℝ)⁻¹ : ℂ) * gToComplex (roundGauss q (A₀ r u i j))
    let Bq (q : ℕ) (r v : Fin N) : Matrix (Fin m) (Fin m) ℂ :=
      Matrix.of fun i j => ((q : ℝ)⁻¹ : ℂ) * gToComplex (roundGauss q (B₀ r v i j))
    let raIdx (r : Fin N) : Fin N :=
      ⟨firstMatch qx (qx r.val) N, (firstMatch_lt_and_eq r.isLt rfl).1⟩
    let rbIdx (r : Fin N) : Fin N :=
      ⟨firstMatch qy (qy r.val) N, (firstMatch_lt_and_eq r.isLt rfl).1⟩
    Tendsto (fun q =>
      ∑ r : Fin N, ∑ u : Fin N, ∑ v : Fin N,
        if V.decide (a, V.sample (a, bitsOfNat bLen r.val),
            (bitsOfNat bLen u.val, bitsOfNat bLen v.val)) = true then
          ∑ k : Fin n, ∑ l : Fin m,
            ‖∑ i : Fin n, ∑ j : Fin m,
              Aq q (raIdx r) u k i * Bq q (rbIdx r) v l j * vq q i j‖ ^ 2
        else 0)
      atTop (nhds ((15 / 16 : ℝ) ^ 2 * (N : ℝ) * (V.game enc a).quantumWinProb S)) := by
  intro bLen N qx qy αc v₀ A₀ B₀ vq Aq Bq raIdx rbIdx
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pow_pos (by omega))
  have hαc_sq : αc ^ 2 = 15 / 16 := Real.sq_sqrt (by norm_num)
  have htarget : ∑ r : Fin N, ∑ u : Fin N, ∑ v : Fin N,
      (if V.decide (a, V.sample (a, bitsOfNat bLen r.val),
          (bitsOfNat bLen u.val, bitsOfNat bLen v.val)) = true then
        ∑ k : Fin n, ∑ l : Fin m,
          ‖∑ i : Fin n, ∑ j : Fin m,
            A₀ (raIdx r) u k i * B₀ (rbIdx r) v l j * v₀ i j‖ ^ 2
      else 0) = (15 / 16 : ℝ) ^ 2 * (N : ℝ) * (V.game enc a).quantumWinProb S := by
    rw [game_quantumWinProb_eq_sum V enc a S, mul_assoc ((15 / 16 : ℝ) ^ 2),
      ← mul_assoc (N : ℝ), mul_inv_cancel₀ hN_pos.ne', one_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    dsimp only [bLen]
    split_ifs with hd
    · have hqx_eq : qx (raIdx r).val = qx r.val := (firstMatch_lt_and_eq r.isLt rfl).2
      have hqy_eq : qy (rbIdx r).val = qy r.val := (firstMatch_lt_and_eq r.isLt rfl).2
      have hvec : ∀ k l,
          ∑ i : Fin n, ∑ j : Fin m, A₀ (raIdx r) u k i * B₀ (rbIdx r) v l j * v₀ i j =
          ((15 / 16 : ℝ) : ℂ) *
            (((S.alice (qx r.val)).kronecker (S.bob (qy r.val))).outcomeVector S.state
              (bitVecEquiv bLen u, bitVecEquiv bLen v)).ofLp (k, l) := fun k l => by
        simp only [A₀, B₀, hqx_eq, hqy_eq, v₀, POVM.outcomeVector, POVM.sqrtEffect_kronecker,
          WithLp.ofLp_toLp, mulVec, dotProduct, Fintype.sum_prod_type, kronecker_apply,
          Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hα : (αc : ℂ) * (αc : ℂ) = ((15 / 16 : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, ← sq, hαc_sq]
        calc (αc : ℂ) * (S.alice (qx r.val)).sqrtEffect (bitVecEquiv bLen u) k i *
              ((αc : ℂ) * (S.bob (qy r.val)).sqrtEffect (bitVecEquiv bLen v) l j) *
              S.state.ofLp (i, j)
            = ((αc : ℂ) * (αc : ℂ)) *
              ((S.alice (qx r.val)).sqrtEffect (bitVecEquiv bLen u) k i *
                (S.bob (qy r.val)).sqrtEffect (bitVecEquiv bLen v) l j *
                S.state.ofLp (i, j)) := by ring
          _ = _ := by rw [hα]
      have hnorm15 : ‖((15 / 16 : ℝ) : ℂ)‖ = (15 / 16 : ℝ) := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
      simp_rw [hvec, norm_mul, hnorm15, mul_pow, ← Finset.mul_sum]
      congr 1
      have hsum_out :
          ∑ p : Fin n × Fin m,
            ‖(((S.alice (qx r.val)).kronecker (S.bob (qy r.val))).outcomeVector S.state
              (bitVecEquiv bLen u, bitVecEquiv bLen v)).ofLp p‖ ^ 2 =
          S.prob (qx r.val) (qy r.val) (bitVecEquiv bLen u) (bitVecEquiv bLen v) := by
        rw [← EuclideanSpace.norm_sq_eq, POVM.norm_outcomeVector_sq]; rfl
      simpa only [Fintype.sum_prod_type] using hsum_out
    · simp
  rw [← htarget]
  refine tendsto_sum_finset fun r _ => tendsto_sum_finset fun u _ =>
    tendsto_sum_finset fun v _ => ?_
  split_ifs
  · refine tendsto_sum_finset fun k _ => tendsto_sum_finset fun l _ => (Tendsto.norm ?_).pow 2
    exact tendsto_sum_finset fun i _ => tendsto_sum_finset fun j _ =>
      (((tendsto_roundGauss (A₀ (raIdx r) u k i)).mul
        (tendsto_roundGauss (B₀ (rbIdx r) v l j))).mul (tendsto_roundGauss (v₀ i j)))
  · exact tendsto_const_nhds

private lemma rawScore_eq_pow_six_mul_rounded {α : Type} (V : GameVerifier α) (enc : α ↪ List Bool)
    {lenFn : List Bool → ℕ}
    {sampleBit : List Bool → List Bool → List Bool × List Bool}
    {decBit : List Bool → (List Bool × List Bool) × (List Bool × List Bool) → Bool}
    (hlen : ∀ a, lenFn (enc a) = V.bound enc a)
    (hsamp : ∀ a r, sampleBit (enc a) r = V.sample (a, r))
    (hdec : ∀ a q uv, decBit (enc a) (q, uv) = V.decide (a, q, uv))
    (a : α) {n m q : ℕ} (hq : 0 < q) (W : StrategyWitness)
    (hnW : W.1.1 = n) (hmW : W.1.2.1 = m)
    (v₀ : Fin n → Fin m → ℂ)
    (A₀ : Fin (2 ^ V.bound enc a) → Fin (2 ^ V.bound enc a) → Matrix (Fin n) (Fin n) ℂ)
    (B₀ : Fin (2 ^ V.bound enc a) → Fin (2 ^ V.bound enc a) → Matrix (Fin m) (Fin m) ℂ)
    (hvAt : ∀ (i : Fin n) (j : Fin m), vAt W i.val j.val = roundGauss q (v₀ i j))
    (haAt : ∀ (r u : Fin (2 ^ V.bound enc a)) (i j : Fin n),
      entry4D W.2.2.1 (2 ^ V.bound enc a) n r.val u.val i.val j.val = roundGauss q (A₀ r u i j))
    (hbAt : ∀ (r v : Fin (2 ^ V.bound enc a)) (i j : Fin m),
      entry4D W.2.2.2 (2 ^ V.bound enc a) m r.val v.val i.val j.val = roundGauss q (B₀ r v i j)) :
    let bLen := V.bound enc a
    let N := 2 ^ bLen
    let qx : ℕ → List Bool := fun r => (V.sample (a, bitsOfNat bLen r)).1
    let qy : ℕ → List Bool := fun r => (V.sample (a, bitsOfNat bLen r)).2
    let raIdx (r : Fin N) : Fin N :=
      ⟨firstMatch qx (qx r.val) N, (firstMatch_lt_and_eq r.isLt rfl).1⟩
    let rbIdx (r : Fin N) : Fin N :=
      ⟨firstMatch qy (qy r.val) N, (firstMatch_lt_and_eq r.isLt rfl).1⟩
    (rawScore lenFn sampleBit decBit (enc a) W : ℝ) = (q : ℝ) ^ 6 *
      ∑ r : Fin N, ∑ u : Fin N, ∑ v : Fin N,
        if V.decide (a, V.sample (a, bitsOfNat bLen r.val),
            (bitsOfNat bLen u.val, bitsOfNat bLen v.val)) = true then
          ∑ k : Fin n, ∑ l : Fin m,
            ‖∑ i : Fin n, ∑ j : Fin m,
              (((q : ℝ)⁻¹ : ℂ) * gToComplex (roundGauss q (A₀ (raIdx r) u k i))) *
                (((q : ℝ)⁻¹ : ℂ) * gToComplex (roundGauss q (B₀ (rbIdx r) v l j))) *
                (((q : ℝ)⁻¹ : ℂ) * gToComplex (roundGauss q (v₀ i j)))‖ ^ 2
        else 0 := by
  intro bLen N qx qy raIdx rbIdx
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hnorm_q : ‖((q : ℝ) : ℂ)‖ = (q : ℝ) := by rw [Complex.norm_real, Real.norm_natCast]
  simp only [rawScore, hlen a, hsamp a, hdec a, sumNat_eq_sum, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun u _ =>
    Finset.sum_congr rfl fun v _ => ?_
  simp only [Nat.cast_ite, Nat.cast_zero]
  split_ifs
  · simp only [rawPairTerm, rawPairEntry, hnW, hmW, sumNat_eq_sum, Nat.cast_sum, Finset.mul_sum,
      gNormSq_cast]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    have hterm : gToComplex (sumGauss (fun i => sumGauss (fun j =>
        gMul (gMul (entry4D W.2.2.1 N n (raIdx r).val u.val k.val i)
          (entry4D W.2.2.2 N m (rbIdx r).val v.val l.val j)) (vAt W i j)) m) n) =
        ((q : ℝ) ^ 3 : ℂ) * ∑ i : Fin n, ∑ j : Fin m,
          (((q : ℝ)⁻¹ : ℂ) * gToComplex (roundGauss q (A₀ (raIdx r) u k i))) *
            (((q : ℝ)⁻¹ : ℂ) * gToComplex (roundGauss q (B₀ (rbIdx r) v l j))) *
            (((q : ℝ)⁻¹ : ℂ) * gToComplex (roundGauss q (v₀ i j))) := by
      simp only [gToComplex_sumGauss, gToComplex_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [haAt (raIdx r) u k i, hbAt (rbIdx r) v l j, hvAt i j]
      field_simp [hq_pos.ne']
    rw [hterm, norm_mul, norm_pow, hnorm_q, mul_pow, ← pow_mul]
  · simp

private lemma completeness_exists_validWitness {α : Type} (V : GameVerifier α) (enc : α ↪ List Bool)
    {lenFn : List Bool → ℕ}
    {sampleBit : List Bool → List Bool → List Bool × List Bool}
    {decBit : List Bool → (List Bool × List Bool) × (List Bool × List Bool) → Bool}
    (hlen : ∀ a, lenFn (enc a) = V.bound enc a)
    (hsamp : ∀ a r, sampleBit (enc a) r = V.sample (a, r))
    (hdec : ∀ a q uv, decBit (enc a) (q, uv) = V.decide (a, q, uv))
    {a : α} (hval : (V.game enc a).quantumValue = 1) :
    ∃ W : StrategyWitness, ValidWitness lenFn sampleBit decBit (enc a) W := by
  obtain ⟨n, m, S, hS⟩ := exists_quantumStrategy_lt_quantumWinProb (V.game enc a) (c := 7 / 8)
    (by norm_num) (by linarith)
  let bLen := V.bound enc a
  let N := 2 ^ bLen
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pow_pos (by omega))
  let qx : ℕ → List Bool := fun r => (V.sample (a, bitsOfNat bLen r)).1
  let qy : ℕ → List Bool := fun r => (V.sample (a, bitsOfNat bLen r)).2
  let αc : ℝ := Real.sqrt (15 / 16)
  let v₀ : Fin n → Fin m → ℂ := fun i j => S.state.ofLp (i, j)
  let A₀ (r u : Fin N) : Matrix (Fin n) (Fin n) ℂ :=
    (αc : ℂ) • (S.alice (qx r.val)).sqrtEffect (bitVecEquiv bLen u)
  let B₀ (r v : Fin N) : Matrix (Fin m) (Fin m) ℂ :=
    (αc : ℂ) • (S.bob (qy r.val)).sqrtEffect (bitVecEquiv bLen v)
  let vq (q : ℕ) (i : Fin n) (j : Fin m) : ℂ := ((q : ℝ)⁻¹ : ℂ) * gToComplex (roundGauss q (v₀ i j))
  let Aq (q : ℕ) (r u : Fin N) : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.of fun i j => ((q : ℝ)⁻¹ : ℂ) * gToComplex (roundGauss q (A₀ r u i j))
  let Bq (q : ℕ) (r v : Fin N) : Matrix (Fin m) (Fin m) ℂ :=
    Matrix.of fun i j => ((q : ℝ)⁻¹ : ℂ) * gToComplex (roundGauss q (B₀ r v i j))
  have hnorm_lim : Tendsto (fun q => ∑ i : Fin n, ∑ j : Fin m, ‖vq q i j‖ ^ 2) atTop (nhds 1) := by
    have hsum1 : ∑ i : Fin n, ∑ j : Fin m, ‖v₀ i j‖ ^ 2 = 1 := by
      rw [← sq_eq_one_iff.mpr (Or.inl S.norm_state), EuclideanSpace.norm_sq_eq,
        Fintype.sum_prod_type]
    rw [← hsum1]
    exact tendsto_sum_finset fun i _ => tendsto_sum_finset fun j _ =>
      ((tendsto_roundGauss (v₀ i j)).norm).pow 2
  let scoreFn (q : ℕ) : ℝ :=
    ∑ r : Fin N, ∑ u : Fin N, ∑ v : Fin N,
      if V.decide (a, V.sample (a, bitsOfNat bLen r.val),
          (bitsOfNat bLen u.val, bitsOfNat bLen v.val)) = true then
        ∑ k : Fin n, ∑ l : Fin m,
          ‖∑ i : Fin n, ∑ j : Fin m,
            Aq q ⟨firstMatch qx (qx r.val) N, (firstMatch_lt_and_eq r.isLt rfl).1⟩ u k i *
              Bq q ⟨firstMatch qy (qy r.val) N, (firstMatch_lt_and_eq r.isLt rfl).1⟩ v l j *
              vq q i j‖ ^ 2
      else 0
  have hscore_lim : Tendsto scoreFn atTop
      (nhds ((15 / 16 : ℝ) ^ 2 * (N : ℝ) * (V.game enc a).quantumWinProb S)) :=
    tendsto_rounded_score_of_strategy V enc a S
  have hev_A := eventually_all.mpr fun r : Fin N =>
    (tendsto_frob_of_povm (S.alice (qx r.val))).eventually
      (Iio_mem_nhds (show (0 : ℝ) < (1 / 16 : ℝ) ^ 2 by norm_num))
  have hev_B := eventually_all.mpr fun r : Fin N =>
    (tendsto_frob_of_povm (S.bob (qy r.val))).eventually
      (Iio_mem_nhds (show (0 : ℝ) < (1 / 16 : ℝ) ^ 2 by norm_num))
  have hev_score : ∀ᶠ q : ℕ in atTop,
      3 * (N : ℝ) * (∑ i : Fin n, ∑ j : Fin m, ‖vq q i j‖ ^ 2) < 4 * scoreFn q := by
    have hdiff_lim := (hscore_lim.const_mul 4).sub (hnorm_lim.const_mul (3 * (N : ℝ)))
    filter_upwards [hdiff_lim.eventually (Ioi_mem_nhds
      (show (0 : ℝ) < 4 * ((15 / 16 : ℝ) ^ 2 * (N : ℝ) * (V.game enc a).quantumWinProb S) -
        3 * (N : ℝ) * 1 by nlinarith))] with q hq
    linarith
  obtain ⟨q, hq1, hq_norm, hq_A, hq_B, hq_score⟩ := ((eventually_ge_atTop 1).and
    ((hnorm_lim.eventually (Ioi_mem_nhds zero_lt_one)).and
      (hev_A.and (hev_B.and hev_score)))).exists
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  let W : StrategyWitness := ((n, m, q - 1),
    (pack2D n m fun i j => roundGauss q (v₀ i j),
      pack4D N n fun r u i j => roundGauss q (A₀ r u i j),
      pack4D N m fun r v i j => roundGauss q (B₀ r v i j)))
  have hq_eq : W.1.2.2 + 1 = q := Nat.sub_add_cancel hq1
  have hvAt_eq (i : Fin n) (j : Fin m) : vAt W i.val j.val = roundGauss q (v₀ i j) := by
    dsimp only [vAt, W]
    exact getD_pack2D _ i j
  have haAt_eq (r u : Fin N) (i j : Fin n) :
      entry4D W.2.2.1 N n r.val u.val i.val j.val = roundGauss q (A₀ r u i j) := by
    dsimp only [W]
    exact entry4D_pack4D _ r u i j
  have hbAt_eq (r v : Fin N) (i j : Fin m) :
      entry4D W.2.2.2 N m r.val v.val i.val j.val = roundGauss q (B₀ r v i j) := by
    dsimp only [W]
    exact entry4D_pack4D _ r v i j
  have hnorm_rel : (sumNat (fun i => sumNat (fun j => gNormSq (vAt W i j)) m) n : ℝ) =
      (q : ℝ) ^ 2 * ∑ i : Fin n, ∑ j : Fin m, ‖vq q i j‖ ^ 2 := by
    have hnorm_q : ‖((q : ℝ) : ℂ)‖ = (q : ℝ) := by rw [Complex.norm_real, Real.norm_natCast]
    simp only [sumNat_eq_sum, Nat.cast_sum, Finset.mul_sum, gNormSq_cast, vq]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hvAt_eq i j, norm_mul, norm_inv, hnorm_q, mul_pow, inv_pow, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero 2 hq_pos.ne'), one_mul]
  have hscore_rel : (rawScore lenFn sampleBit decBit (enc a) W : ℝ) = (q : ℝ) ^ 6 * scoreFn q :=
    rawScore_eq_pow_six_mul_rounded V enc hlen hsamp hdec a (by omega) W
      rfl rfl v₀ A₀ B₀ hvAt_eq haAt_eq hbAt_eq
  have hN_eq : 2 ^ lenFn (enc a) = N := by simp [N, bLen, hlen a]
  refine ⟨W, ?_, ?_, ?_, ?_⟩
  · exact Nat.cast_pos.mp (hnorm_rel ▸ mul_pos (pow_pos hq_pos 2) hq_norm)
  · intro r hr; rw [hN_eq] at hr ⊢; rw [hq_eq]
    exact frob4D_le_pow_four_of_slack_le (d := n) (by omega) W.2.2.1 (Aq q ⟨r, hr⟩)
      (fun u => by ext i j; simp only [Matrix.of_apply, Aq, haAt_eq ⟨r, hr⟩ u i j])
      (hq_A ⟨r, hr⟩).le
  · intro r hr; rw [hN_eq] at hr ⊢; rw [hq_eq]
    exact frob4D_le_pow_four_of_slack_le (d := m) (by omega) W.2.2.2 (Bq q ⟨r, hr⟩)
      (fun v => by ext i j; simp only [Matrix.of_apply, Bq, hbAt_eq ⟨r, hr⟩ v i j])
      (hq_B ⟨r, hr⟩).le
  · rw [hN_eq, hq_eq]
    have hlt : ((3 * N * q ^ 4 *
        sumNat (fun i => sumNat (fun j => gNormSq (vAt W i j)) m) n : ℕ) : ℝ) <
        ((4 * rawScore lenFn sampleBit decBit (enc a) W : ℕ) : ℝ) := by
      push_cast; rw [hnorm_rel, hscore_rel]
      calc (3 : ℝ) * N * (q : ℝ) ^ 4 * ((q : ℝ) ^ 2 * ∑ i : Fin n, ∑ j : Fin m, ‖vq q i j‖ ^ 2)
          = (q : ℝ) ^ 6 * (3 * N * ∑ i : Fin n, ∑ j : Fin m, ‖vq q i j‖ ^ 2) := by ring
        _ < (q : ℝ) ^ 6 * (4 * scoreFn q) := mul_lt_mul_of_pos_left hq_score (pow_pos hq_pos 6)
        _ = 4 * ((q : ℝ) ^ 6 * scoreFn q) := by ring
    exact Nat.cast_lt.mp hlt

/-! ### Main inclusion: `MIP* ⊆ RE` -/

private lemma exists_computable_gameVerifier {α : Type} (V : GameVerifier α) (enc : α ↪ List Bool)
    (hV : V.IsPolyTime enc) :
    ∃ (lenFn : List Bool → ℕ)
      (sampleBit : List Bool → List Bool → List Bool × List Bool)
      (decBit : List Bool → (List Bool × List Bool) × (List Bool × List Bool) → Bool),
      Computable lenFn ∧ Computable₂ sampleBit ∧ Computable₂ decBit ∧
        (∀ a, lenFn (enc a) = V.bound enc a) ∧
        (∀ a r, sampleBit (enc a) r = V.sample (a, r)) ∧
        (∀ a q uv, decBit (enc a) (q, uv) = V.decide (a, q, uv)) := by
  obtain ⟨gS, hgS, hS_eq⟩ := exists_computable_of_computableInPolyTime hV.sample
  obtain ⟨gD, hgD, hD_eq⟩ := exists_computable_of_computableInPolyTime hV.decide
  have hundelim : Computable Cslib.Encoding.undelimit :=
    ComputableInPolyTime.undelimit.isComputable.computable_bits
  have hdrop : Computable Cslib.Encoding.dropDelimited :=
    ComputableInPolyTime.dropDelimited.isComputable.computable_bits
  let lenFn : List Bool → ℕ := fun w => V.length.eval w.length
  let sampleBit : List Bool → List Bool → List Bool × List Bool := fun w r =>
    let out := gS (Cslib.Encoding.delimit w ++ r)
    (Cslib.Encoding.undelimit out, Cslib.Encoding.dropDelimited out)
  let decBit : List Bool → (List Bool × List Bool) × (List Bool × List Bool) → Bool :=
    fun w quv =>
      let inp := Cslib.Encoding.delimit w ++
        (Cslib.Encoding.delimit (Cslib.Encoding.delimit quv.1.1 ++ quv.1.2) ++
          (Cslib.Encoding.delimit quv.2.1 ++ quv.2.2))
      (gD inp).headD false
  refine ⟨lenFn, sampleBit, decBit,
    (computable_poly_eval V.length).comp Primrec.list_length.to_comp, ?_, ?_,
    fun _ => rfl, ?_, ?_⟩
  · have hout : Computable fun p : List Bool × List Bool =>
        gS (Cslib.Encoding.delimit p.1 ++ p.2) :=
      hgS.comp (Primrec.list_append.to_comp.comp
        (computable_delimit.comp Computable.fst) Computable.snd)
    exact Computable₂.mk (Computable.pair (hundelim.comp hout) (hdrop.comp hout))
  · have hinp : Computable fun p :
        List Bool × ((List Bool × List Bool) × (List Bool × List Bool)) =>
        Cslib.Encoding.delimit p.1 ++
          (Cslib.Encoding.delimit (Cslib.Encoding.delimit p.2.1.1 ++ p.2.1.2) ++
            (Cslib.Encoding.delimit p.2.2.1 ++ p.2.2.2)) :=
      Primrec.list_append.to_comp.comp (computable_delimit.comp Computable.fst) <|
        Primrec.list_append.to_comp.comp
          (computable_delimit.comp (Primrec.list_append.to_comp.comp
            (computable_delimit.comp (Computable.fst.comp (Computable.fst.comp Computable.snd)))
            (Computable.snd.comp (Computable.fst.comp Computable.snd))))
          (Primrec.list_append.to_comp.comp
            (computable_delimit.comp (Computable.fst.comp (Computable.snd.comp Computable.snd)))
            (Computable.snd.comp (Computable.snd.comp Computable.snd)))
    have hhead : Computable fun l : List Bool => l.headD false :=
      (Primrec.option_getD.comp Primrec.list_head? (Primrec.const false)).to_comp.of_eq fun l => by
        cases l <;> rfl
    exact Computable₂.mk (hhead.comp (hgD.comp hinp))
  · intro a r
    have h := hS_eq (a, r)
    simp only [sampleBit, encProd_apply, encBits_apply] at h ⊢
    rw [h]
    simp [Cslib.Encoding.undelimit_delimit_append, Cslib.Encoding.dropDelimited_delimit_append]
  · intro a q uv
    have h := hD_eq (a, q, uv)
    simp only [decBit, encProd_apply, encBits_apply, encBool_apply] at h ⊢
    rw [h]; rfl

/-- **`MIP* ⊆ RE`** ([Ji, Natarajan, Vidick, Wright and Yuen, §1 and §5.3][JNVWY2020],
[arXiv:2001.04383v4](https://arxiv.org/pdf/2001.04383v4)): every problem in `MIP*` is recursively
enumerable under the same encoding. -/
theorem MIPStar_subset_isRE {α : Type} (enc : α ↪ List Bool) :
    MIPStar enc ⊆ {A | IsRE A enc} := by
  intro A hA
  obtain ⟨V, hV, hgame⟩ := mem_MIPStar.mp hA
  obtain ⟨lenFn, sampleBit, decBit, hlen_comp, hsamp_comp, hdec_comp, hlen_eq, hsamp_eq, hdec_eq⟩ :=
    exists_computable_gameVerifier V enc hV
  let P : List Bool → Prop :=
    fun w => ∃ W : StrategyWitness, ValidWitness lenFn sampleBit decBit w W
  have hP : REPred P :=
    (computable_validWitness hlen_comp hsamp_comp hdec_comp).rePred_exists
  exact isRE_of_rePred_enc P hP fun a => ⟨fun ha =>
      completeness_exists_validWitness V enc hlen_eq hsamp_eq hdec_eq ((hgame a).1 ha),
    fun ⟨W, hW⟩ => by
      by_contra hna
      have hgt := soundness_of_validWitness V enc hlen_eq hsamp_eq hdec_eq hW
      have hle := (hgame a).2 hna
      linarith⟩

end Cslib.Complexity
