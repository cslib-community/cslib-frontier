/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Computability.Complexity.Problems.QuadraticGaussSum.Algorithm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Tactic.OptionMatch
import Mathlib.Tactic.FunProp

/-!
# Native `MultiTapeTM` Polynomial-Time Certificate for Quadratic Gauss Sums

Certifies that `solveQuadGauss` is computable in native deterministic polynomial time
(`Turing.MultiTapeTM.ComputableInPolyTime`) on multi-tape Turing machines via bounded iteration
over the dense `𝔽₂`-affine elimination state.

## Main results

* `computableInPolyTime_solveQuadGauss`: native polynomial-time certificate for `solveQuadGauss`.
-/

public section

namespace Cslib.Complexity.QuadraticGaussSum

open Turing.MultiTapeTM
open Cslib.Complexity
open scoped XORSAT.Dense

/-! ### Native `MultiTapeTM` Polynomial-Time Certificate for `solveQuadGauss` -/

@[local fun_prop]
private theorem computableInPolyTime_z4Add {α : Type} {enc : α ↪ List Bool}
    {f g : α → Bool × Bool}
    (hf : ComputableInPolyTime f enc encZ4) (hg : ComputableInPolyTime g enc encZ4) :
    ComputableInPolyTime (fun x ↦ z4Add (f x) (g x)) enc encZ4 :=
  (ComputableInPolyTime.of_finite fun p : (Bool × Bool) × (Bool × Bool) ↦ z4Add p.1 p.2).comp
    (hf.prod hg)

@[local fun_prop]
private theorem computableInPolyTime_z4Mul {α : Type} {enc : α ↪ List Bool}
    {f g : α → Bool × Bool}
    (hf : ComputableInPolyTime f enc encZ4) (hg : ComputableInPolyTime g enc encZ4) :
    ComputableInPolyTime (fun x ↦ z4Mul (f x) (g x)) enc encZ4 :=
  (ComputableInPolyTime.of_finite fun p : (Bool × Bool) × (Bool × Bool) ↦ z4Mul p.1 p.2).comp
    (hf.prod hg)

@[local fun_prop]
private theorem computableInPolyTime_natToZ4 {α : Type} {enc : α ↪ List Bool}
    {f : α → ℕ} (hf : ComputableInPolyTime f enc encUnary) :
    ComputableInPolyTime (fun x ↦ natToZ4 (f x)) enc encZ4 := by
  have heq (k : ℕ) : natToZ4 k = (decide (k % 2 = 1), decide (k / 2 % 2 = 1)) := by
    simp [natToZ4, Nat.testBit_zero, Nat.testBit_succ]
  simp only [heq]
  fun_prop

@[local fun_prop]
private theorem computableInPolyTime_rotZ4 {α : Type} {enc : α ↪ List Bool}
    {ph : α → Bool × Bool} {a b : α → ℤ}
    (hph : ComputableInPolyTime ph enc encZ4)
    (ha : ComputableInPolyTime a enc encIntBin) (hb : ComputableInPolyTime b enc encIntBin) :
    ComputableInPolyTime (fun x ↦ rotZ4 (ph x) (a x) (b x)) enc (encProd encIntBin encIntBin) := by
  have heq (p : Bool × Bool) (u v : ℤ) :
      rotZ4 p u v = if p.2 then if p.1 then (v, -u) else (-u, -v)
        else if p.1 then (-v, u) else (u, v) := by
    rcases p with ⟨p1, p2⟩; cases p1 <;> cases p2 <;> rfl
  simp only [heq]
  fun_prop

@[local fun_prop]
private theorem computableInPolyTime_clear {α : Type} {enc : α ↪ List Bool}
    {p e : α → XORSAT.Dense.Row}
    (hp : ComputableInPolyTime p enc XORSAT.Dense.encRow)
    (he : ComputableInPolyTime e enc XORSAT.Dense.encRow) :
    ComputableInPolyTime (fun x ↦ XORSAT.Dense.clear (p x) (e x)) enc XORSAT.Dense.encRow :=
  XORSAT.Dense.clear_polyTime.comp (hp.prod he)

private theorem computableInPolyTime_zipWith {δ α β γ : Type}
    {encD : δ ↪ List Bool} {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {f : α → β → γ} {g : δ → List α} {h : δ → List β}
    (hf : ComputableInPolyTime (fun p : α × β ↦ f p.1 p.2) (encProd encA encB) encC)
    (hg : ComputableInPolyTime g encD (encList encA))
    (hh : ComputableInPolyTime h encD (encList encB)) :
    ComputableInPolyTime (fun x ↦ List.zipWith f (g x) (h x)) encD (encList encC) :=
  (((ComputableInPolyTime.map hf).comp (ComputableInPolyTime.zip encA encB)).comp
    (hg.prod hh)).of_enc_eq fun _ ↦ by
    congr 1; exact List.ext_getElem (by simp) fun i hi _ ↦ by simp

@[local fun_prop]
private theorem computableInPolyTime_zipWith_z4Add {α : Type} {enc : α ↪ List Bool}
    {g h : α → List (Bool × Bool)}
    (hg : ComputableInPolyTime g enc encZ4List) (hh : ComputableInPolyTime h enc encZ4List) :
    ComputableInPolyTime (fun x ↦ List.zipWith z4Add (g x) (h x)) enc encZ4List :=
  computableInPolyTime_zipWith (by fun_prop) hg hh

@[local fun_prop]
private theorem computableInPolyTime_zipWith_xorMat {α : Type} {enc : α ↪ List Bool}
    {g h : α → List (List Bool)}
    (hg : ComputableInPolyTime g enc encBoolMat) (hh : ComputableInPolyTime h enc encBoolMat) :
    ComputableInPolyTime (fun x ↦ List.zipWith (List.zipWith xor) (g x) (h x)) enc encBoolMat :=
  computableInPolyTime_zipWith (ComputableInPolyTime.bitsZipWith xor) hg hh

@[local fun_prop]
private theorem computableInPolyTime_zipWith_bits {δ γ : Type}
    {encD : δ ↪ List Bool} {encC : γ ↪ List Bool}
    {f : Bool → Bool → γ} {g h : δ → List Bool}
    (hg : ComputableInPolyTime g encD encBits)
    (hh : ComputableInPolyTime h encD encBits) :
    ComputableInPolyTime (fun x ↦ List.zipWith f (g x) (h x)) encD (encList encC) :=
  computableInPolyTime_zipWith (ComputableInPolyTime.of_finite _)
    (ComputableInPolyTime.bitsToList.comp hg) (ComputableInPolyTime.bitsToList.comp hh)

@[local fun_prop]
private theorem computableInPolyTime_mapBits {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {l : α → List Bool} {f : α → Bool → β}
    (hl : ComputableInPolyTime l encA encBits)
    (hf : ComputableInPolyTime (fun p : α × Bool ↦ f p.1 p.2) (encProd encA encBool) encB) :
    ComputableInPolyTime (fun x ↦ (l x).map (f x)) encA (encList encB) :=
  ComputableInPolyTime.mapWithInput (ComputableInPolyTime.bitsToList.comp hl) hf

private theorem length_encZ4 (z : Bool × Bool) : (encZ4 z).length = 4 := by
  rcases z with ⟨a, b⟩; cases a <;> cases b <;> rfl

private theorem length_encZ4List_le (l : List (Bool × Bool)) :
    (encZ4List l).length ≤ 9 * l.length := by
  have h := length_encList_le encZ4 l (b := 4) fun a _ ↦ (length_encZ4 a).le
  simpa [encZ4List, Nat.mul_comm] using h

private theorem length_encBoolMat_le (m : List (List Bool)) (w : ℕ)
    (hw : ∀ r ∈ m, r.length ≤ w) :
    (encBoolMat m).length ≤ m.length * (2 * w + 1) :=
  length_encList_le encBits m (b := w) fun r hr ↦ by simpa [encBits_apply] using hw r hr

private theorem length_encSystem_le (F : XORSAT.Dense.System) (w : ℕ)
    (hw : ∀ r ∈ F, r.coeffs.length ≤ w) :
    (XORSAT.Dense.encSystem F).length ≤ F.length * (4 * w + 5) := by
  have h := length_encList_le XORSAT.Dense.encRow F (b := 2 * w + 2) fun r hr ↦ by
    have := hw r hr
    simp only [XORSAT.Dense.encRow_apply, XORSAT.Dense.encRowFields, length_encProd,
      encBits_apply, encBool_apply, List.length_singleton]
    omega
  exact h.trans_eq (by rw [show 2 * (2 * w + 2) + 1 = 4 * w + 5 by omega])

private theorem row_length_le_encBoolMat {m : List (List Bool)} {r : List Bool} (hr : r ∈ m) :
    r.length ≤ (encBoolMat m).length := by
  simpa [encBoolMat, encBits_apply] using SizedListEncoding.length_elem_le (encA := encBits)
    (encL := encList encBits) m r hr

private theorem row_length_le_encSystem {F : XORSAT.Dense.System} {r : XORSAT.Dense.Row}
    (hr : r ∈ F) : r.coeffs.length ≤ (XORSAT.Dense.encSystem F).length :=
  (XORSAT.Dense.encRow_coeffs_length_le r).trans
    (SizedListEncoding.length_elem_le (encA := XORSAT.Dense.encRow)
      (encL := encList XORSAT.Dense.encRow) F r hr)

private theorem length_mem_zipWith_xor_le {A B : List (List Bool)} {w : ℕ}
    (hA : ∀ r ∈ A, r.length ≤ w) {r : List Bool}
    (hr : r ∈ List.zipWith (List.zipWith xor) A B) : r.length ≤ w := by
  rcases List.mem_iff_getElem.mp hr with ⟨i, hi, rfl⟩
  rw [List.getElem_zipWith, List.length_zipWith]
  simp only [List.length_zipWith, lt_min_iff] at hi
  exact (Nat.min_le_left _ _).trans (hA _ (List.getElem_mem hi.1))

private theorem computableInPolyTime_gaussStep :
    ComputableInPolyTime gaussStep encGaussState encGaussState := by
  unfold gaussStep
  option_match_to_elim
  refine ComputableInPolyTime.optionElimWithInput (encB := XORSAT.Dense.encRow)
    (by fun_prop) (by fun_prop) (by fun_prop)

private theorem computableInPolyTime_post :
    ComputableInPolyTime
      (fun st : GaussState ↦
        if st.rows.all fun r ↦ !r.rhs then
          gaussCollapse st.cnt2 st.cntPos st.cntNeg st.phase
        else ⟨true, 0, 0, 0⟩)
      encGaussState encGaussOutput := by
  have hcollapse : ComputableInPolyTime
      (fun st : GaussState ↦ gaussCollapse st.cnt2 st.cntPos st.cntNeg st.phase)
      encGaussState encGaussOutput := by
    unfold gaussCollapse; fun_prop
  fun_prop

/-- Native polynomial-time certificate for `solveQuadGauss`. -/
theorem computableInPolyTime_solveQuadGauss :
    ComputableInPolyTime solveQuadGauss encQuadGaussInput encGaussOutput := by
  let maxW (q : QuadGaussInput) : ℕ := (encQuadGaussInput q).length
  let inv (q : QuadGaussInput) (t : ℕ) (st : GaussState) : Prop :=
    st.rows.length ≤ maxW q + t ∧
    (∀ r ∈ st.rows, r.coeffs.length ≤ maxW q) ∧
    st.qmat.length ≤ maxW q ∧
    (∀ r ∈ st.qmat, r.length ≤ maxW q) ∧
    st.lin.length ≤ maxW q ∧
    st.cnt2 + st.cntPos + st.cntNeg ≤ t
  have hbase : ∀ q : QuadGaussInput, inv q 0 ⟨q.rows, q.qmat, q.lin, q.phase, 0, 0, 0⟩ := fun q ↦
    ⟨by simpa only [Nat.add_zero] using
        (length_le_length_encList _ _).trans (encQuadGaussInput_rows_length_le q),
      fun r hr ↦ (row_length_le_encSystem hr).trans (encQuadGaussInput_rows_length_le q),
      (length_le_length_encList _ _).trans (encQuadGaussInput_qmat_length_le q),
      fun r hr ↦ (row_length_le_encBoolMat hr).trans (encQuadGaussInput_qmat_length_le q),
      (length_le_length_encList _ _).trans (encQuadGaussInput_lin_length_le q),
      le_rfl⟩
  have hpres : ∀ q t st, t < q.width → inv q t st → inv q (t + 1) (gaussStep st) := by
    intro q t st _ ⟨hrl, hrc, hql, hqc, hll, hcnt⟩
    have hq0_le : (st.qmat.headD []).tail.length ≤ maxW q :=
      match hq : st.qmat with
      | [] => Nat.zero_le _
      | r :: _ => (List.tail_sublist r).length_le.trans (hqc r (hq ▸ List.mem_cons_self ..))
    have hqrest : ∀ r ∈ st.qmat.tail.map List.tail, r.length ≤ maxW q := fun _ hr ↦ by
      rcases List.mem_map.mp hr with ⟨r0, hr0, rfl⟩
      exact (List.tail_sublist r0).length_le.trans (hqc r0 (List.mem_of_mem_tail hr0))
    have hbaseRows :
        ∀ r ∈ st.rows.map fun r ↦ (⟨r.coeffs.tail, r.rhs⟩ : XORSAT.Dense.Row),
          r.coeffs.length ≤ maxW q := fun _ hr ↦ by
      rcases List.mem_map.mp hr with ⟨r0, hr0, rfl⟩
      exact (List.tail_sublist r0.coeffs).length_le.trans (hrc r0 hr0)
    have hqrest_len : (st.qmat.tail.map List.tail).length ≤ maxW q :=
      (List.length_map _).trans_le ((List.tail_sublist st.qmat).length_le.trans hql)
    have hlin_len : st.lin.tail.length ≤ maxW q := (List.tail_sublist st.lin).length_le.trans hll
    have hzipLen : ∀ {α β γ : Type} {f : α → β → γ} {l₁ : List α} {l₂ : List β} {n : ℕ},
        l₁.length ≤ n → (List.zipWith f l₁ l₂).length ≤ n := fun h ↦
      (List.length_zipWith).le.trans ((Nat.min_le_left _ _).trans h)
    unfold gaussStep; dsimp only
    cases st.rows.find? fun r ↦ r.coeffs.headD false with
    | some p =>
      refine ⟨by simp only [List.length_map]; omega, fun r hr ↦ ?_,
        hzipLen (hzipLen hqrest_len),
        fun _ ↦ length_mem_zipWith_xor_le (fun _ ↦ length_mem_zipWith_xor_le hqrest),
        hzipLen (hzipLen hlin_len), Nat.le_succ_of_le hcnt⟩
      rcases List.mem_map.mp hr with ⟨r0, hr0, rfl⟩
      exact (XORSAT.Dense.length_clear_le p r0).trans (hrc r0 hr0)
    | none =>
      dsimp only
      cases (st.lin.headD (false, false)).1 <;>
        simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      · refine ⟨by simp only [List.length_cons, List.length_map]; omega, fun r hr ↦ ?_,
          hqrest_len, hqrest, hlin_len, by dsimp only; omega⟩
        exact (List.mem_cons.mp hr).elim (· ▸ hq0_le) (hbaseRows r)
      · cases (st.lin.headD (false, false)).2 <;>
          simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;>
          exact ⟨by simp only [List.length_map]; omega, hbaseRows, hzipLen hqrest_len,
            fun _ ↦ length_mem_zipWith_xor_le hqrest, hzipLen hlin_len, by dsimp only; omega⟩
  let sizeFn (q : QuadGaussInput) : ℕ := 60 * (maxW q + 1) ^ 2
  have hbound : ∀ q t st, t ≤ q.width → inv q t st → (encGaussState st).length ≤ sizeFn q := by
    intro q t st ht ⟨hrl, hrc, hql, hqc, hll, hcnt⟩
    have hw_le : q.width ≤ maxW q := by
      simpa only [encUnary_apply, List.length_replicate] using encQuadGaussInput_width_length_le q
    have hs1 : (XORSAT.Dense.encSystem st.rows).length ≤ 8 * maxW q ^ 2 + 10 * maxW q :=
      (length_encSystem_le st.rows (maxW q) hrc).trans <|
        (Nat.mul_le_mul_right _ (by omega : st.rows.length ≤ 2 * maxW q)).trans_eq (by ring)
    have hs2 : (encBoolMat st.qmat).length ≤ 2 * maxW q ^ 2 + maxW q :=
      (length_encBoolMat_le st.qmat (maxW q) hqc).trans <|
        (Nat.mul_le_mul_right _ hql).trans_eq (by ring)
    have hs3 : (encZ4List st.lin).length ≤ 9 * maxW q :=
      (length_encZ4List_le st.lin).trans (by omega)
    have hsq : (maxW q + 1) ^ 2 = maxW q ^ 2 + 2 * maxW q + 1 := by ring
    simp only [encGaussState_apply, encGaussStateFields, length_encProd, encUnary_apply,
      encBool_apply, List.length_replicate, List.length_singleton, sizeFn, hsq]
    omega
  exact computableInPolyTime_post.comp
    (ComputableInPolyTime.iterate_spec (by fun_prop) (by fun_prop) computableInPolyTime_gaussStep
      inv hbase hpres (PolyBounded.of_forall_le 60 2 fun _ ↦ le_rfl) hbound).1

end Cslib.Complexity.QuadraticGaussSum
