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
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Fin.VecNotation
import Mathlib.FieldTheory.Finite.Basic

/-!
# Affine representation of wrapped de Bruijn neighbors

Represent a vertex by a binary payload and a cyclic layer. Pack the layer into the low
coefficients of a polynomial and the payload into the high coefficients. For a primitive
binary polynomial of degree `s`, there are `2^s - 1` nonzero powers of its root. Inserting
zero completes the `2^s` layers. The two transitions involving zero can be represented by
an extra constant term in the affine shifts.

The resulting injective representation sends both wrapped de Bruijn neighbors into a
family of at most sixteen affine shifts in a larger polynomial quotient. This is the
arithmetic embedding step of Ben-Sasson and Sudan's short PCP construction
([BenSassonSudan2008], §5.2, Proposition 5.11), using the explicit zero insertion.

## Main results

* `Cslib.PCP.exists_affine_wrappedDeBruijn_embedding`: the injective encoding and
  common finite family of shifts.
-/

public section

namespace Cslib.PCP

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
    layerCode g (i + 1) = (g : K) * layerCode g i ∨
    layerCode g (i + 1) = (g : K) * layerCode g i + 1 := by
  have hpos := orderOf_pos g
  have hi := i.isLt
  have hval : (i + 1).val = (i.val + 1) % (orderOf g + 1) := by
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < orderOf g + 1)]
  by_cases hlast : i.val = orderOf g
  · right
    have hcycle : (g : K) ^ orderOf g = 1 := by
      simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
        congrArg (fun x : Kˣ => (x : K)) (pow_orderOf_eq_one g)
    have hstep : (g : K) * (g : K) ^ (orderOf g - 1) = 1 := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ orderOf g), hcycle]
    simp [layerCode, hval, hlast, hpos.ne', hstep, CharTwo.add_self_eq_zero]
  · rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < orderOf g + 1)] at hval
    by_cases hzero : i.val = 0
    · right
      simp [layerCode, hval, hzero]
    · left
      simp only [layerCode, hval, Nat.add_one_ne_zero, hzero, ite_false, Nat.add_sub_cancel]
      rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hzero)]

open Polynomial

private theorem layerPolynomial_degree {p : (ZMod 2)[X]} (hp : p.Monic)
    (hp0 : p.natDegree ≠ 0) (x : AdjoinRoot p) :
    (AdjoinRoot.modByMonicHom hp x).natDegree < p.natDegree := by
  obtain ⟨r, rfl⟩ := AdjoinRoot.mk_surjective x
  rw [AdjoinRoot.modByMonicHom_mk]
  exact natDegree_modByMonic_lt r hp (fun h => hp0 (h.symm ▸ natDegree_one))

private theorem layerPolynomial_step {p : (ZMod 2)[X]} [Fact (Irreducible p)]
    (hp : p.Monic) (hp0 : p.natDegree ≠ 0)
    (g : (AdjoinRoot p)ˣ) (hg : (g : AdjoinRoot p) = AdjoinRoot.root p)
    (i : Fin (orderOf g + 1)) :
    ∃ b c : ZMod 2, AdjoinRoot.modByMonicHom hp (layerCode g (i + 1)) =
      X * AdjoinRoot.modByMonicHom hp (layerCode g i) + C b - p * C c := by
  have : Module.Finite (ZMod 2) (AdjoinRoot p) := hp.finite_adjoinRoot
  have : Finite (AdjoinRoot p) := Module.finite_of_finite (ZMod 2)
  have : CharP (AdjoinRoot p) 2 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 2) (AdjoinRoot p)).injective 2
  let r := AdjoinRoot.modByMonicHom hp (layerCode g i)
  have hr : r.natDegree < p.natDegree := layerPolynomial_degree hp hp0 _
  have he := layerCode_succ g i
  rw [hg] at he
  obtain ⟨b, hb⟩ : ∃ b : ZMod 2, layerCode g (i + 1) =
      AdjoinRoot.root p * layerCode g i + AdjoinRoot.mk p (C b) := by
    rcases he with h | h
    · exact ⟨0, by simpa using h⟩
    · exact ⟨1, by simpa using h⟩
  let a := X * r + C b
  have ha : AdjoinRoot.mk p a = layerCode g (i + 1) := by
    rw [hb, show a = X * r + C b from rfl, map_add, map_mul, AdjoinRoot.mk_X,
      AdjoinRoot.mk_leftInverse hp]
  have had : a.natDegree ≤ p.natDegree := by
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · have h := natDegree_mul_le (p := X) (q := r)
      rw [natDegree_X] at h
      exact h.trans (by omega)
    · simp
  have hq : (a /ₘ p).natDegree ≤ 0 := by
    rw [natDegree_divByMonic a hp]
    omega
  refine ⟨b, (a /ₘ p).coeff 0, ?_⟩
  have hqc : C ((a /ₘ p).coeff 0) = a /ₘ p := (eq_C_of_natDegree_le_zero hq).symm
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

/-- Encode the words and layers of a wrapped de Bruijn graph into a larger quotient
`AdjoinRoot q`. Each successor multiplies the encoded vertex by the class of `X` and
adds one of the shifts indexed by four binary digits. The layer count is the order of
the root of `p`, plus one. When the root is primitive, this uses all elements of its
field as layer labels. -/
theorem exists_affine_wrappedDeBruijn_embedding {p q : (ZMod 2)[X]} [Fact (Irreducible p)]
    (hp : p.Monic) (hq : q.Monic) (k : ℕ)
    (hdeg : p.natDegree + k < q.natDegree)
    (g : (AdjoinRoot p)ˣ) (hg : (g : AdjoinRoot p) = AdjoinRoot.root p) :
    ∃ e : ((Fin (k + 1) → ZMod 2) × Fin (orderOf g + 1)) ↪ AdjoinRoot q,
      ∃ shift : (Fin 4 → ZMod 2) → AdjoinRoot q,
        ∀ w i b, ∃ c : Fin 4 → ZMod 2,
          e (wrappedDeBruijnWordStep b w, i + 1) = AdjoinRoot.root q * e (w, i) + shift c := by
  have hp0 := (Fact.out : Irreducible p).natDegree_pos.ne'
  let s := p.natDegree
  let pack (v : (Fin (k + 1) → ZMod 2) × Fin (orderOf g + 1)) :=
    payloadCode s v.1 + AdjoinRoot.modByMonicHom hp (layerCode g v.2)
  have hpack (v) : (pack v).natDegree < q.natDegree := by
    have hw : (payloadCode s v.1).natDegree ≤ s + k :=
      natDegree_le_iff_coeff_eq_zero.mpr fun n hn =>
        coeff_payloadCode_zero _ (.inr (by omega))
    exact ((natDegree_add_le _ _).trans (max_le hw
      ((layerPolynomial_degree hp hp0 _).le.trans (Nat.le_add_right _ _)))).trans_lt hdeg
  let shift (c : Fin 4 → ZMod 2) :=
    C (c 0) - p * C (c 1) + C (c 2) * X ^ s - C (c 3) * X ^ (s + k + 1)
  refine ⟨⟨fun v => AdjoinRoot.mk q (pack v), ?_⟩, fun c => AdjoinRoot.mk q (shift c), ?_⟩
  · intro v v' hv
    apply packedPolynomial_injective hp hp0 g (k + 1)
    have hmod := congrArg (AdjoinRoot.modByMonicHom hq) hv
    simpa only [AdjoinRoot.modByMonicHom_mk,
      (modByMonic_eq_self_iff hq).2 (degree_lt_degree (hpack v)),
      (modByMonic_eq_self_iff hq).2 (degree_lt_degree (hpack v'))] using hmod
  · intro w i b
    obtain ⟨u, v, hv⟩ := layerPolynomial_step hp hp0 g hg i
    let c : Fin 4 → ZMod 2 := ![u, v, w (Fin.last k) + b, w (Fin.last k)]
    have h0 : c 0 = u := rfl
    have h1 : c 1 = v := rfl
    have h2 : c 2 = w (Fin.last k) + b := rfl
    have h3 : c 3 = w (Fin.last k) := rfl
    refine ⟨c, ?_⟩
    change AdjoinRoot.mk q (pack (wrappedDeBruijnWordStep b w, i + 1)) =
      AdjoinRoot.root q * AdjoinRoot.mk q (pack (w, i)) + AdjoinRoot.mk q (shift _)
    rw [← AdjoinRoot.mk_X (f := q), ← map_mul, ← map_add]
    congr 1
    simp only [pack, shift, s, payloadCode_step, hv, h0, h1, h2, h3]
    ring

end Cslib.PCP
