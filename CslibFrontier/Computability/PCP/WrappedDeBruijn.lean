/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.Basic
import CslibFrontier.Foundations.FieldTheory.Finite.BinaryField
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Fin.VecNotation
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Minpoly.Finite

/-!
# Affine representation of wrapped de Bruijn neighbors

Represent a vertex by a binary payload and a cyclic layer. Pack the layer into the low
coefficients of a polynomial and the payload into the high coefficients. For a primitive
binary polynomial of degree `s`, there are `2^s - 1` nonzero powers of its root. Inserting
zero completes the `2^s` layers. The two transitions involving zero can be represented by
an extra constant term in the affine shifts.

The resulting injective representation sends both wrapped de Bruijn neighbors into a
family of at most sixteen affine shifts in a larger polynomial quotient. This is the
algebraic step toward the short PCP construction in [BenSassonSudan2008], §5.2.
The source's count of distinct nonzero clock powers is off by one. Inserting zero
uses sixteen shifts in place of eight. The remaining construction is tracked in #8457.
The maps are given by polynomial formulas. Their encoded implementations remain
part of that construction.

## Main results

* `Cslib.PCP.exists_wrappedDeBruijnClock`: an irreducible binary modulus of any positive
  degree whose root generates the nonzero clock states.
* `Cslib.PCP.wrappedDeBruijnEmbedding_injective`: injectivity of the packed vertices.
* `Cslib.PCP.wrappedDeBruijnEmbedding_step`: the two neighbors use explicitly indexed shifts.
* `Cslib.PCP.wrappedDeBruijnEmbedding_evaluationDomain`: the packed vertices and their disjoint
  translate form the subspace of one wider coefficient block in the target quotient.
-/

public section

namespace Cslib.PCP

open Polynomial in
/-- A clock with `2 ^ s` layers has a monic irreducible binary modulus of degree `s`.
Its root generates the `2 ^ s - 1` nonzero layers. This supplies the primitive-modulus
premise of the wrapped de Bruijn embedding in [BenSassonSudan2008], §5.2. -/
theorem exists_wrappedDeBruijnClock {s : ℕ} (hs : s ≠ 0) :
    ∃ p : (ZMod 2)[X], p.Monic ∧ Irreducible p ∧ p.natDegree = s ∧
      ∃ g : (AdjoinRoot p)ˣ, (g : AdjoinRoot p) = AdjoinRoot.root p ∧ orderOf g + 1 = 2 ^ s := by
  obtain ⟨u, hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (GaloisField 2 s)ˣ)
  let x : GaloisField 2 s := u
  let p := minpoly (ZMod 2) x
  have hx : IsIntegral (ZMod 2) x := .of_finite _ x
  have hm : p.Monic := minpoly.monic hx
  have hi : Irreducible p := minpoly.irreducible hx
  let : Fact (Irreducible p) := ⟨hi⟩
  have hz : p.eval₂ (algebraMap (ZMod 2) (GaloisField 2 s)) x = 0 :=
    (aeval_def x p).symm.trans (minpoly.aeval _ _)
  let f : AdjoinRoot p →+* GaloisField 2 s := AdjoinRoot.lift _ x hz
  have hroot : f (AdjoinRoot.root p) = x := AdjoinRoot.lift_root hz
  have hne : AdjoinRoot.root p ≠ 0 := by
    intro h
    exact u.ne_zero (hroot.symm.trans (by rw [h, map_zero]))
  let g := Units.mk0 (AdjoinRoot.root p) hne
  have hclock : orderOf g + 1 = 2 ^ s := by
    rw [← orderOf_units, Units.val_mk0,
      ← orderOf_injective f.toMonoidHom f.injective (AdjoinRoot.root p)]
    change orderOf (f (AdjoinRoot.root p)) + 1 = _
    rw [hroot, show x = ↑u from rfl, orderOf_units, hu,
      ← Nat.card_eq_card_units_add_one, GaloisField.card 2 s hs]
  have : Finite (AdjoinRoot p) := Finite.of_injective f f.injective
  have hcard : Nat.card (AdjoinRoot p) = 2 ^ p.natDegree := by
    rw [Nat.card_congr (AdjoinRoot.powerBasisAux' hm).equivFun.toEquiv, Nat.card_fun]
    simp
  have hpower : 2 ^ s ≤ 2 ^ p.natDegree := by
    rw [← hclock, ← hcard, Nat.card_eq_card_units_add_one]
    exact Nat.add_le_add_right (Nat.le_of_dvd Nat.card_pos (orderOf_dvd_natCard g)) 1
  have hdegree : p.natDegree ≤ s := (minpoly.natDegree_le x).trans_eq (GaloisField.finrank 2 hs)
  exact ⟨p, hm, hi, hdegree.antisymm ((Nat.pow_le_pow_iff_right (by decide)).mp hpower),
    g, rfl, hclock⟩

private def layerCode {K : Type*} [Field K] (g : Kˣ) (i : Fin (orderOf g + 1)) : K :=
  if i.val = 0 then 0 else (g : K) ^ (i.val - 1)

private theorem layerCode_injective {K : Type*} [Field K] (g : Kˣ) :
    Function.Injective (layerCode g) := by
  intro i j hij
  by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
  · exact Fin.ext (hi.trans hj.symm)
  · exact (pow_ne_zero (j.val - 1) g.ne_zero (by simpa [layerCode, hi, hj] using hij.symm)).elim
  · simp [layerCode, hi, hj] at hij
  · simp only [layerCode, hi, hj, ite_false] at hij
    have hp : g ^ (i.val - 1) = g ^ (j.val - 1) := Units.ext (by simpa using hij)
    have he := pow_injOn_Iio_orderOf (x := g)
      (show i.val - 1 ∈ Set.Iio (orderOf g) from by
        have := i.isLt
        change i.val - 1 < orderOf g
        omega)
      (show j.val - 1 ∈ Set.Iio (orderOf g) from by
        have := j.isLt
        change j.val - 1 < orderOf g
        omega) hp
    exact Fin.ext (by omega)

private theorem layerCode_succ {K : Type*} [Field K] [CharP K 2] [Finite K] (g : Kˣ)
    (i : Fin (orderOf g + 1)) :
    layerCode g (i + 1) = (g : K) * layerCode g i +
      (if i.val = 0 ∨ i.val = orderOf g then 1 else 0) := by
  have hpos := orderOf_pos g
  have hi := i.isLt
  have hval : (i + 1).val = (i.val + 1) % (orderOf g + 1) := by
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < orderOf g + 1)]
  by_cases hlast : i.val = orderOf g
  · have hcycle : (g : K) ^ orderOf g = 1 := by
      simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
        congrArg (fun x : Kˣ => (x : K)) (pow_orderOf_eq_one g)
    have hstep : (g : K) * (g : K) ^ (orderOf g - 1) = 1 := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ orderOf g), hcycle]
    simp [layerCode, hval, hlast, hpos.ne', hstep, CharTwo.add_self_eq_zero]
  · rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < orderOf g + 1)] at hval
    by_cases hzero : i.val = 0
    · simp [layerCode, hval, hzero]
    · simp only [layerCode, hval, Nat.add_one_ne_zero, hzero, hlast, or_self, ite_false,
        Nat.add_sub_cancel, add_zero]
      rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hzero)]

open Polynomial

private theorem layerPolynomial_degree {p : (ZMod 2)[X]} (hp : p.Monic)
    (hp0 : p.natDegree ≠ 0) (x : AdjoinRoot p) :
    (AdjoinRoot.modByMonicHom hp x).natDegree < p.natDegree := by
  obtain ⟨r, rfl⟩ := AdjoinRoot.mk_surjective x
  rw [AdjoinRoot.modByMonicHom_mk]
  exact natDegree_modByMonic_lt r hp (fun h => hp0 (h.symm ▸ natDegree_one))

private noncomputable def layerPolynomial {p : (ZMod 2)[X]} [Fact (Irreducible p)]
    (g : (AdjoinRoot p)ˣ) (i : Fin (orderOf g + 1)) : (ZMod 2)[X] :=
  AdjoinRoot.modByMonicHom (Cslib.monic_of_ne_zero (Fact.out : Irreducible p).ne_zero)
    (layerCode g i)

private def layerToggle (order index : ℕ) : ZMod 2 :=
  if index = 0 ∨ index = order then 1 else 0

private noncomputable def layerDividend {p : (ZMod 2)[X]} [Fact (Irreducible p)]
    (g : (AdjoinRoot p)ˣ) (i : Fin (orderOf g + 1)) : (ZMod 2)[X] :=
  X * layerPolynomial g i + C (layerToggle (orderOf g) i.val)

private theorem layerPolynomial_step {p : (ZMod 2)[X]} [Fact (Irreducible p)]
    (g : (AdjoinRoot p)ˣ) (hg : (g : AdjoinRoot p) = AdjoinRoot.root p)
    (i : Fin (orderOf g + 1)) :
    layerPolynomial g (i + 1) =
      layerDividend g i - p * C ((layerDividend g i /ₘ p).coeff 0) := by
  have hp := Cslib.monic_of_ne_zero (Fact.out : Irreducible p).ne_zero
  have hp0 := (Fact.out : Irreducible p).natDegree_pos.ne'
  have : Module.Finite (ZMod 2) (AdjoinRoot p) := hp.finite_adjoinRoot
  have : Finite (AdjoinRoot p) := Module.finite_of_finite (ZMod 2)
  have : CharP (AdjoinRoot p) 2 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 2) (AdjoinRoot p)).injective 2
  let r := layerPolynomial g i
  have hr : r.natDegree < p.natDegree := layerPolynomial_degree hp hp0 _
  let a := layerDividend g i
  have ha : AdjoinRoot.mk p a = layerCode g (i + 1) := by
    have hm : AdjoinRoot.mk p r = layerCode g i :=
      AdjoinRoot.mk_leftInverse hp (layerCode g i)
    rw [show a = X * r + C (layerToggle (orderOf g) i.val) from rfl,
      map_add, map_mul, AdjoinRoot.mk_X, hm, layerCode_succ, hg]
    simp only [layerToggle]
    split <;> simp
  have had : a.natDegree ≤ p.natDegree := by
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · have h := natDegree_mul_le (p := X) (q := r)
      rw [natDegree_X] at h
      exact h.trans (by omega)
    · simp
  have hq : (a /ₘ p).natDegree ≤ 0 := by
    rw [natDegree_divByMonic a hp]
    omega
  have hqc : C ((a /ₘ p).coeff 0) = a /ₘ p := (eq_C_of_natDegree_le_zero hq).symm
  change AdjoinRoot.modByMonicHom hp (layerCode g (i + 1)) = a - _
  rw [← ha, AdjoinRoot.modByMonicHom_mk, hqc]
  exact (eq_sub_iff_add_eq.mpr (modByMonic_add_div a p))

private noncomputable def payloadCode {k : ℕ} (s : ℕ) (w : Fin k → ZMod 2) : (ZMod 2)[X] :=
  ∑ j : Fin k, C (w j) * X ^ (s + j.val)

/-- Rotate a nonempty binary word cyclically and add the chosen bit at the first position. -/
@[expose]
def wrappedDeBruijnWordStep {k : ℕ} (b : ZMod 2) (w : Fin (k + 1) → ZMod 2) :
    Fin (k + 1) → ZMod 2 :=
  Fin.cases (w (Fin.last k) + b) (fun j => w j.castSucc)

private theorem payloadCode_step {k s : ℕ} (b : ZMod 2) (w : Fin (k + 1) → ZMod 2) :
    payloadCode s (wrappedDeBruijnWordStep b w) =
      X * payloadCode s w + C (w (Fin.last k) + b) * X ^ s -
        C (w (Fin.last k)) * X ^ (s + k + 1) := by
  have hsum : ∀ j : Fin k,
      C (w j.castSucc) * X ^ (s + j.succ.val) =
        X * (C (w j.castSucc) * X ^ (s + j.castSucc.val)) := by
    intro j
    simp only [Fin.val_succ, Fin.val_castSucc, ← Nat.add_assoc, pow_succ]
    ring
  unfold payloadCode
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc (f := fun j => C (w j) * X ^ (s + j.val))]
  simp only [wrappedDeBruijnWordStep, Fin.cases_zero, Fin.cases_succ, Fin.val_zero, Nat.add_zero,
    hsum, ← Finset.mul_sum, Fin.val_last, mul_add, pow_succ]
  ring

private theorem coeff_payloadCode {k s : ℕ} (w : Fin k → ZMod 2) (j : Fin k) :
    (payloadCode s w).coeff (s + j.val) = w j := by
  simp [payloadCode, Fin.val_inj]

private theorem coeff_payloadCode_zero {k s n : ℕ} (w : Fin k → ZMod 2)
    (h : n < s ∨ s + k ≤ n) : (payloadCode s w).coeff n = 0 := by
  simp only [payloadCode, finsetSum_coeff, coeff_C_mul_X_pow]
  apply Finset.sum_eq_zero
  intro j _
  have := j.isLt
  exact ite_eq_right (by omega)

private theorem packedPolynomial_injective {p : (ZMod 2)[X]} [Fact (Irreducible p)]
    (hp : p.Monic) (hp0 : p.natDegree ≠ 0) (g : (AdjoinRoot p)ˣ) (k : ℕ) :
    Function.Injective (fun v : (Fin k → ZMod 2) × Fin (orderOf g + 1) =>
      payloadCode p.natDegree v.1 + AdjoinRoot.modByMonicHom hp (layerCode g v.2)) := by
  intro v v' h
  apply Prod.ext
  · funext j
    have he := congrArg (fun r : (ZMod 2)[X] => r.coeff (p.natDegree + j.val)) h
    have hzero (i : Fin (orderOf g + 1)) :
        (AdjoinRoot.modByMonicHom hp (layerCode g i)).coeff (p.natDegree + j.val) = 0 :=
      coeff_eq_zero_of_natDegree_lt ((layerPolynomial_degree hp hp0 _).trans_le
        (Nat.le_add_right _ _))
    simpa only [coeff_add, hzero, add_zero, coeff_payloadCode] using he
  · apply layerCode_injective g
    apply (AdjoinRoot.mk_leftInverse hp).injective
    ext n
    by_cases hn : n < p.natDegree
    · have he := congrArg (fun r : (ZMod 2)[X] => r.coeff n) h
      simpa only [coeff_add, coeff_payloadCode_zero _ (.inl hn), zero_add] using he
    · exact (coeff_eq_zero_of_natDegree_lt ((layerPolynomial_degree hp hp0 _).trans_le
        (Nat.le_of_not_gt hn))).trans
        (coeff_eq_zero_of_natDegree_lt ((layerPolynomial_degree hp hp0 _).trans_le
          (Nat.le_of_not_gt hn))).symm

/-- The packed polynomial for a wrapped vertex, with layer coefficients below the word. -/
noncomputable def wrappedDeBruijnPolynomial {p : (ZMod 2)[X]} [Fact (Irreducible p)]
    (g : (AdjoinRoot p)ˣ) {k : ℕ} (v : (Fin (k + 1) → ZMod 2) × Fin (orderOf g + 1)) :
    (ZMod 2)[X] :=
  payloadCode p.natDegree v.1 + layerPolynomial g v.2

/-- The highest possible occupied slot is the last word coefficient. -/
theorem wrappedDeBruijnPolynomial_natDegree_le {p : (ZMod 2)[X]} [Fact (Irreducible p)]
    (g : (AdjoinRoot p)ˣ) {k : ℕ} (v : (Fin (k + 1) → ZMod 2) × Fin (orderOf g + 1)) :
    (wrappedDeBruijnPolynomial g v).natDegree ≤ p.natDegree + k := by
  have hw : (payloadCode p.natDegree v.1).natDegree ≤ p.natDegree + k :=
    natDegree_le_iff_coeff_eq_zero.mpr fun n hn =>
      coeff_payloadCode_zero _ (.inr (by omega))
  have hp := Cslib.monic_of_ne_zero (Fact.out : Irreducible p).ne_zero
  have hp0 := (Fact.out : Irreducible p).natDegree_pos.ne'
  exact (natDegree_add_le _ _).trans <| max_le hw
    ((layerPolynomial_degree hp hp0 _).le.trans (Nat.le_add_right _ _))

/-- Interpret the packed coefficients in the quotient used for the affine graph. -/
@[expose]
noncomputable def wrappedDeBruijnEmbedding {p : (ZMod 2)[X]} [Fact (Irreducible p)]
    (q : (ZMod 2)[X]) (g : (AdjoinRoot p)ˣ) {k : ℕ}
    (v : (Fin (k + 1) → ZMod 2) × Fin (orderOf g + 1)) : AdjoinRoot q :=
  AdjoinRoot.mk q (wrappedDeBruijnPolynomial g v)

/-- The two layer and two payload corrections to multiplication by the class of `X`. -/
@[expose]
noncomputable def wrappedDeBruijnShift (p q : (ZMod 2)[X]) (k : ℕ)
    (c : Fin 4 → ZMod 2) : AdjoinRoot q :=
  AdjoinRoot.mk q
    (C (c 0) - p * C (c 1) + C (c 2) * X ^ p.natDegree -
      C (c 3) * X ^ (p.natDegree + k + 1))

/-- Select the four correction bits from the layer and the last payload bit. -/
noncomputable def wrappedDeBruijnShiftIndex {p : (ZMod 2)[X]} [Fact (Irreducible p)]
    (g : (AdjoinRoot p)ˣ) {k : ℕ} (w : Fin (k + 1) → ZMod 2)
    (i : Fin (orderOf g + 1)) (b : ZMod 2) : Fin 4 → ZMod 2 :=
  ![layerToggle (orderOf g) i.val, (layerDividend g i /ₘ p).coeff 0,
    w (Fin.last k) + b, w (Fin.last k)]

/-- A quotient wider than the packed polynomial preserves the injective representation. -/
theorem wrappedDeBruijnEmbedding_injective {p q : (ZMod 2)[X]} [Fact (Irreducible p)]
    (g : (AdjoinRoot p)ˣ) {k : ℕ} (hdeg : p.natDegree + k < q.natDegree) :
    Function.Injective (wrappedDeBruijnEmbedding q g (k := k)) := by
  have hp := Cslib.monic_of_ne_zero (Fact.out : Irreducible p).ne_zero
  have hp0 := (Fact.out : Irreducible p).natDegree_pos.ne'
  have hq := Cslib.monic_of_ne_zero (show q ≠ 0 by
    rintro rfl
    simp at hdeg)
  intro v v' hv
  apply packedPolynomial_injective hp hp0 g (k + 1)
  have hmod := congrArg (AdjoinRoot.modByMonicHom hq) hv
  have hpacked : wrappedDeBruijnPolynomial g v = wrappedDeBruijnPolynomial g v' := by
    simpa only [wrappedDeBruijnEmbedding, AdjoinRoot.modByMonicHom_mk,
      (modByMonic_eq_self_iff hq).2 (degree_lt_degree
        ((wrappedDeBruijnPolynomial_natDegree_le g v).trans_lt hdeg)),
      (modByMonic_eq_self_iff hq).2 (degree_lt_degree
        ((wrappedDeBruijnPolynomial_natDegree_le g v').trans_lt hdeg))] using hmod
  exact hpacked

private theorem wrappedDeBruijnPolynomial_mem_degreeLT {p : (ZMod 2)[X]}
    [Fact (Irreducible p)] (g : (AdjoinRoot p)ˣ) {k : ℕ}
    (v : (Fin (k + 1) → ZMod 2) × Fin (orderOf g + 1)) :
    wrappedDeBruijnPolynomial g v ∈ degreeLT (ZMod 2) (p.natDegree + k + 1) :=
  mem_degreeLT.mpr (degree_le_natDegree.trans_lt (Nat.cast_lt.mpr
    ((wrappedDeBruijnPolynomial_natDegree_le g v).trans_lt (Nat.lt_succ_self _))))

private theorem wrappedDeBruijnPolynomial_surjective {p : (ZMod 2)[X]}
    [Fact (Irreducible p)] (g : (AdjoinRoot p)ˣ) {k : ℕ}
    (horder : orderOf g + 1 = 2 ^ p.natDegree) :
    Function.Surjective (fun v : (Fin (k + 1) → ZMod 2) × Fin (orderOf g + 1) =>
      (⟨wrappedDeBruijnPolynomial g v, wrappedDeBruijnPolynomial_mem_degreeLT g v⟩ :
        degreeLT (ZMod 2) (p.natDegree + k + 1))) := by
  let n := p.natDegree + k + 1
  let f : ((Fin (k + 1) → ZMod 2) × Fin (orderOf g + 1)) → degreeLT (ZMod 2) n :=
    fun v => ⟨wrappedDeBruijnPolynomial g v, wrappedDeBruijnPolynomial_mem_degreeLT g v⟩
  let e := degreeLTEquiv (ZMod 2) n
  have : Finite (degreeLT (ZMod 2) n) := Finite.of_injective e e.injective
  apply ((Nat.bijective_iff_injective_and_card f).mpr ⟨?_, ?_⟩).surjective
  · intro v v' h
    exact packedPolynomial_injective (Cslib.monic_of_ne_zero
      (Fact.out : Irreducible p).ne_zero) (Fact.out : Irreducible p).natDegree_pos.ne'
      g (k + 1) (congrArg Subtype.val h)
  · rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card, horder]
    rw [← pow_add]
    congr 1
    omega

/-- With a full clock and a spare coefficient, the wrapped vertex image and its translate
by the first unused power of the root are disjoint. Together they form the image of the
submodule of polynomials with one additional coefficient. This supplies the evaluation
domain step in the proof of Theorem 3.7 of [BenSassonSudan2008], §5.2. -/
theorem wrappedDeBruijnEmbedding_evaluationDomain {p q : (ZMod 2)[X]}
    [Fact (Irreducible p)] (g : (AdjoinRoot p)ˣ) {k : ℕ}
    (horder : orderOf g + 1 = 2 ^ p.natDegree)
    (hdeg : p.natDegree + k + 1 < q.natDegree) :
    let n := p.natDegree + k + 1
    let e := wrappedDeBruijnEmbedding q g (k := k)
    let I := Set.range e
    let J := Set.range (fun v => e v + AdjoinRoot.root q ^ n)
    Disjoint I J ∧ I ∪ J = ↑((degreeLT (ZMod 2) (n + 1)).map
      (AdjoinRoot.mkₐ q).toLinearMap) := by
  dsimp only
  let n := p.natDegree + k + 1
  let e := wrappedDeBruijnEmbedding q g (k := k)
  have hq := Cslib.monic_of_ne_zero (show q ≠ 0 by rintro rfl; simp at hdeg)
  have hlow (v) : (wrappedDeBruijnPolynomial g v).degree < (n : WithBot ℕ) :=
    mem_degreeLT.mp (wrappedDeBruijnPolynomial_mem_degreeLT g v)
  have hqdegree : (n : WithBot ℕ) < q.degree := by
    rwa [degree_eq_natDegree hq.ne_zero, Nat.cast_lt]
  have hhigh (v) : (wrappedDeBruijnPolynomial g v + X ^ n).degree < q.degree :=
    (degree_add_le _ _).trans_lt (max_lt ((hlow v).trans hqdegree)
      ((degree_X_pow_le n).trans_lt hqdegree))
  have htranslate (v) : e v + AdjoinRoot.root q ^ n =
      AdjoinRoot.mk q (wrappedDeBruijnPolynomial g v + X ^ n) := by
    simp only [e, wrappedDeBruijnEmbedding, map_add, map_pow, AdjoinRoot.mk_X]
  constructor
  · rw [Set.disjoint_left]
    rintro x ⟨v, rfl⟩ ⟨w, hw⟩
    change e w + AdjoinRoot.root q ^ n = e v at hw
    rw [htranslate] at hw
    have he := congrArg (AdjoinRoot.modByMonicHom hq) hw
    have he' : wrappedDeBruijnPolynomial g w + X ^ n = wrappedDeBruijnPolynomial g v := by
      simpa only [e, wrappedDeBruijnEmbedding, AdjoinRoot.modByMonicHom_mk,
        (modByMonic_eq_self_iff hq).mpr (hhigh w),
        (modByMonic_eq_self_iff hq).mpr ((hlow v).trans hqdegree)] using he
    have hc (u) := (degree_lt_iff_coeff_zero _ n).mp (hlow u) n le_rfl
    have h := congrArg (fun r : (ZMod 2)[X] => r.coeff n) he'
    simp [hc] at h
  · ext x
    constructor
    · rintro (⟨v, rfl⟩ | ⟨v, rfl⟩)
      · exact ⟨_, mem_degreeLT.mpr ((hlow v).trans (by exact_mod_cast Nat.lt_succ_self n)), rfl⟩
      · refine ⟨_, mem_degreeLT.mpr ?_, (htranslate v).symm⟩
        have hsucc : (n : WithBot ℕ) < ((n + 1 : ℕ) : WithBot ℕ) :=
          Nat.cast_lt.mpr (Nat.lt_succ_self n)
        exact (degree_add_le _ _).trans_lt
          (max_lt ((hlow v).trans hsucc) ((degree_X_pow_le n).trans_lt hsucc))
    · rintro ⟨r, hr, rfl⟩
      let a := r.coeff n
      have hr' : r - C a * X ^ n ∈ degreeLT (ZMod 2) n := by
        apply mem_degreeLT.mpr
        rw [degree_lt_iff_coeff_zero]
        intro j hj
        rcases eq_or_lt_of_le hj with rfl | hj
        · simp [a]
        · have hrj := (degree_lt_iff_coeff_zero _ _).mp
            (mem_degreeLT.mp hr) j (Nat.succ_le_of_lt hj)
          rw [coeff_sub, coeff_C_mul_X_pow, ite_eq_right hj.ne', hrj, sub_zero]
      obtain ⟨v, hv⟩ := wrappedDeBruijnPolynomial_surjective g horder ⟨_, hr'⟩
      have hp : wrappedDeBruijnPolynomial g v = r - C a * X ^ n := congrArg Subtype.val hv
      have heq : r = wrappedDeBruijnPolynomial g v + C a * X ^ n := by
        rw [hp, sub_add_cancel]
      have hab : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
      rcases hab a with ha | ha
      · left
        exact ⟨v, by simp [wrappedDeBruijnEmbedding, heq, ha]⟩
      · right
        refine ⟨v, ?_⟩
        change e v + AdjoinRoot.root q ^ n = AdjoinRoot.mk q r
        rw [htranslate]
        simp [heq, ha]

/-- Algebraic step toward the short PCP arithmetization tracked in #8457.
The successor uses one of sixteen shifts because the clock includes zero. This repairs
the count of distinct nonzero clock powers in [BenSassonSudan2008], Propositions 5.10–5.11.
The target quotient need not be a field, and callers supply a primitive clock root
when they need all elements of the smaller field as layer labels. -/
theorem wrappedDeBruijnEmbedding_step {p q : (ZMod 2)[X]} [Fact (Irreducible p)]
    (g : (AdjoinRoot p)ˣ) (hg : (g : AdjoinRoot p) = AdjoinRoot.root p)
    {k : ℕ} (w : Fin (k + 1) → ZMod 2) (i : Fin (orderOf g + 1)) (b : ZMod 2) :
    wrappedDeBruijnEmbedding q g (wrappedDeBruijnWordStep b w, i + 1) =
      AdjoinRoot.root q * wrappedDeBruijnEmbedding q g (w, i) +
        wrappedDeBruijnShift p q k (wrappedDeBruijnShiftIndex g w i b) := by
  unfold wrappedDeBruijnEmbedding wrappedDeBruijnShift
  rw [← AdjoinRoot.mk_X (f := q), ← map_mul, ← map_add]
  congr 1
  have h0 : wrappedDeBruijnShiftIndex g w i b 0 = layerToggle (orderOf g) i.val := rfl
  have h1 : wrappedDeBruijnShiftIndex g w i b 1 = (layerDividend g i /ₘ p).coeff 0 := rfl
  have h2 : wrappedDeBruijnShiftIndex g w i b 2 = w (Fin.last k) + b := rfl
  have h3 : wrappedDeBruijnShiftIndex g w i b 3 = w (Fin.last k) := rfl
  simp only [wrappedDeBruijnPolynomial, payloadCode_step, layerPolynomial_step g hg i,
    layerDividend, h0, h1, h2, h3]
  ring

end Cslib.PCP
