/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.List.GetD

/-!
# Zero-Growth Augmented `𝔽₂` Gaussian Elimination

Formalizes `𝔽₂` Boolean list dot products (`xorDot`) and zero-growth augmented Gaussian elimination
(`AugRow`, `augStep`, `initAugRows`, `findLinDep`) finding a nonzero left kernel vector `λ`
(`λᵀ A = 0`) for any `m × n` Boolean matrix with `n < m` (builds independently of `Cone` and
`QuadLock`).

## Main definitions

* `Cslib.Complexity.xorDot`: `𝔽₂` dot product of two Boolean lists.
* `Cslib.Complexity.AugRow`, `encAugRow`: augmented elimination row and structure encoding.
* `Cslib.Complexity.augClear`, `augStep`, `initAugRows`, `findLinDep`: column-elimination step,
  initialization, and nonzero left-kernel extractor.

## Main results

* `Cslib.Complexity.xorDot_comm`, `xorDot_xor_left`, `xorDot_eq_of_all_false`,
  `xorDot_eq_of_single_nonzero`: `𝔽₂` linearity and single-nonzero extraction for `xorDot`.
* `Cslib.Complexity.length_encList_encAugRow_step_le`: `augStep` never increases encoded length.
* `Cslib.Complexity.findLinDep_spec`: for `n < m`, `findLinDep` returns a nonzero left kernel
  vector of length `m`.

## References

* [V. Guruswami, X. Lyu, X. Wang, *Range Avoidance for Low-Depth Circuits and Connections to
  Pseudorandomness*][GuruswamiLyuWang2022]
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

/-! ### `𝔽₂` dot product on Boolean lists -/

/-- Dot product over `𝔽₂` of two Boolean lists. -/
@[expose] def xorDot : List Bool → List Bool → Bool
  | b :: bs, x :: xs => xor (b && x) (xorDot bs xs)
  | _, _ => false

/-- `xorDot` is commutative. -/
theorem xorDot_comm (v w : List Bool) : xorDot v w = xorDot w v := by
  induction v generalizing w with
  | nil => cases w <;> rfl
  | cons a as ih =>
    cases w with
    | nil => rfl
    | cons b bs => simp only [xorDot, Bool.and_comm a b, ih bs]

private theorem bool_xor_cancel (a b c d e : Bool) :
    xor (xor a b && c) (xor d e) = xor (xor (a && c) d) (xor (b && c) e) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

private theorem bool_xor_pivot (x d1 d2 : Bool) :
    xor (xor (true && x) d1) (xor (true && x) d2) = xor d1 d2 := by
  cases x <;> cases d1 <;> cases d2 <;> decide

/-- Left linearity of `xorDot` with respect to pointwise `Bool.xor`. -/
theorem xorDot_xor_left {v w : List Bool} (h : v.length = w.length) (x : List Bool) :
    xorDot (v.zipWith Bool.xor w) x = xor (xorDot v x) (xorDot w x) := by
  induction v generalizing w x with
  | nil => cases w <;> simp_all [xorDot]
  | cons b bs ih =>
    cases w with
    | nil => simp at h
    | cons c cs =>
      cases x with
      | nil => simp [xorDot]
      | cons a xs =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at h
        simp only [List.zipWith_cons_cons, xorDot, ih h]
        exact bool_xor_cancel b c a (xorDot bs xs) (xorDot cs xs)

private theorem xorDot_cons (b : Bool) (bs : List Bool) (a : Bool) (xs : List Bool) :
    xorDot (b :: bs) (a :: xs) = xor (b && a) (xorDot bs xs) := rfl

private theorem xorDot_nil_left (x : List Bool) : xorDot [] x = false := rfl

/-- If every entry of `v` is `false`, then `xorDot v x = false`. -/
theorem xorDot_eq_of_all_false {v : List Bool} (hv : ∀ b ∈ v, b = false) (x : List Bool) :
    xorDot v x = false := by
  induction v generalizing x with
  | nil => rfl
  | cons b bs ih =>
    cases x with
    | nil => rfl
    | cons a xs =>
      rw [xorDot, hv b List.mem_cons_self, Bool.false_and, Bool.false_xor]
      exact ih (fun c hc => hv c (List.mem_cons_of_mem b hc)) xs

/-- If `l₁` vanishes at every index other than `k < l₁.length` and `l₁.length = l₂.length`, then
`xorDot l₁ l₂ = l₁.getD k false && l₂.getD k false`. -/
theorem xorDot_eq_of_single_nonzero {l₁ l₂ : List Bool} {k : ℕ}
    (hlen : l₁.length = l₂.length) (hk : k < l₁.length)
    (hother : ∀ r < l₁.length, r ≠ k → l₁.getD r false = false) :
    xorDot l₁ l₂ = (l₁.getD k false && l₂.getD k false) := by
  induction l₁ generalizing l₂ k with
  | nil => simp at hk
  | cons a as ih =>
    cases l₂ with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      cases k with
      | zero =>
        have has : ∀ c ∈ as, c = false := by
          intro c hc
          obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hc
          have h := hother (r + 1) (Nat.succ_lt_succ hr) (Nat.succ_ne_zero r)
          rwa [List.getD_cons_succ, List.getD_eq_getElem _ _ hr] at h
        rw [xorDot, xorDot_eq_of_all_false has bs, Bool.xor_false, List.getD_cons_zero,
          List.getD_cons_zero]
      | succ k =>
        have ha : a = false := by
          simpa only [List.getD_cons_zero] using
            hother 0 (Nat.zero_lt_succ _) (Nat.succ_ne_zero k).symm
        rw [xorDot, ha, Bool.false_and, Bool.false_xor, List.getD_cons_succ, List.getD_cons_succ]
        refine ih hlen (Nat.lt_of_succ_lt_succ hk) fun r hr hrk => ?_
        have h := hother (r + 1) (Nat.succ_lt_succ hr) (fun heq => hrk (Nat.succ.inj heq))
        simpa only [List.getD_cons_succ] using h

/-! ### Augmented `𝔽₂` Gaussian elimination (`growth = 0`) -/

/-- One row of augmented `𝔽₂` Gaussian elimination: remaining coefficient columns `coeffs`,
row-combination vector `comb` of length `m_rem`, and pivot flag `used`. -/
@[ext] structure AugRow where
  /-- Remaining active columns of this row (length decreases by 1 each step). -/
  coeffs : List Bool
  /-- Combination of original rows producing `coeffs` (fixed length `m_rem`). -/
  comb : List Bool
  /-- `true` once this row has been chosen as a pivot. -/
  used : Bool
  deriving DecidableEq

/-- Binary encoding of `AugRow`: `coeffs` and `comb` via `encBits`, followed by `used` via
`encBool`. -/
enc_structure encAugRow : AugRow where
  coeffs : encBits, comb : encBits, used : encBool

/-- Clear column 0 of row `e` using pivot `p`, leaving already-used rows unchanged in `comb`. -/
@[expose] def augClear (p e : AugRow) : AugRow :=
  if e.used then ⟨e.coeffs.tail, e.comb, true⟩
  else if e.coeffs.headD false then
    ⟨e.coeffs.tail.zipWith Bool.xor p.coeffs.tail, e.comb.zipWith Bool.xor p.comb, false⟩
  else ⟨e.coeffs.tail, e.comb, false⟩

/-- One column step of augmented `𝔽₂` Gaussian elimination. -/
@[expose] def augStep (R : List AugRow) : List AugRow :=
  let pIdx := R.findIdx fun e => (!e.used) && e.coeffs.headD false
  if pIdx < R.length then
    let p := R.getD pIdx ⟨[], [], true⟩
    (R.zipIdx).map fun q =>
      if q.2 == pIdx then ⟨q.1.coeffs.tail, q.1.comb, true⟩ else augClear p q.1
  else
    R.map fun e => ⟨e.coeffs.tail, e.comb, e.used⟩

private theorem length_augClear_le (p e : AugRow) :
    (augClear p e).coeffs.length ≤ e.coeffs.length ∧
      (augClear p e).comb.length ≤ e.comb.length := by
  unfold augClear
  split_ifs <;> simp only [List.length_zipWith, List.length_tail]
  · exact ⟨Nat.sub_le _ _, le_rfl⟩
  · exact ⟨(Nat.min_le_left _ _).trans (Nat.sub_le _ _), Nat.min_le_left _ _⟩
  · exact ⟨Nat.sub_le _ _, le_rfl⟩

private theorem length_encList_encAugRow_map_le {α : Type*} (f g : α → AugRow) (L : List α)
    (hf : ∀ x ∈ L, (f x).coeffs.length ≤ (g x).coeffs.length ∧
      (f x).comb.length ≤ (g x).comb.length) :
    (encList encAugRow (L.map f)).length ≤ (encList encAugRow (L.map g)).length := by
  induction L with
  | nil => exact le_rfl
  | cons q qs ih =>
    obtain ⟨h1, h2⟩ := hf q List.mem_cons_self
    have hih := ih fun z hz => hf z (List.mem_cons_of_mem q hz)
    enc_len [encAugRow_apply, List.map_cons, encList_cons, List.length_singleton] at *

/-- `augStep` does not increase the encoded length of the row list (`growth = 0`). -/
theorem length_encList_encAugRow_step_le (R : List AugRow) :
    (encList encAugRow (augStep R)).length ≤ (encList encAugRow R).length := by
  have hfst_zip : R.zipIdx.map Prod.fst = R :=
    List.ext_getElem (by simp) fun i h1 h2 => by simp
  unfold augStep
  dsimp only
  split_ifs
  · have h := length_encList_encAugRow_map_le
      (fun q => if q.2 == R.findIdx (fun e => (!e.used) && e.coeffs.headD false)
        then ⟨q.1.coeffs.tail, q.1.comb, true⟩
        else augClear (R.getD (R.findIdx fun e => (!e.used) && e.coeffs.headD false) ⟨[], [], true⟩)
          q.1)
      Prod.fst R.zipIdx
      (fun q _ => by
        split_ifs
        · exact ⟨by simp, le_rfl⟩
        · exact length_augClear_le _ _)
    rwa [hfst_zip] at h
  · have h := length_encList_encAugRow_map_le
      (fun e => ⟨e.coeffs.tail, e.comb, e.used⟩) id R fun e _ => ⟨by simp, le_rfl⟩
    rwa [List.map_id] at h

/-- Invariant for augmented `𝔽₂` Gaussian elimination after `col` steps on an `m × n` matrix `A`. -/
private structure AugInv (n m col : ℕ) (A : List (List Bool)) (R : List AugRow) : Prop where
  len_R : R.length = m
  len_coeffs : ∀ r ∈ R, r.coeffs.length = n - col
  len_comb : ∀ r ∈ R, r.comb.length = m
  used_le : R.countP (fun r => r.used) ≤ col
  diag : ∀ r < m, ∀ r' < m,
    (R.getD r ⟨[], [], true⟩).used = false →
    (R.getD r' ⟨[], [], true⟩).used = false →
    (R.getD r ⟨[], [], true⟩).comb.getD r' false = decide (r = r')
  sem : ∀ r < m, (R.getD r ⟨[], [], true⟩).used = false →
    ∀ x : List Bool, x.length = n →
      xorDot (R.getD r ⟨[], [], true⟩).comb (A.map fun row => xorDot row x) =
        xorDot (R.getD r ⟨[], [], true⟩).coeffs (x.drop col)

private theorem mem_of_mem_zipIdx {α : Type*} {L : List α} {q : α × ℕ} (hq : q ∈ L.zipIdx) :
    q.1 ∈ L := by
  obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hq
  rw [List.getElem_zipIdx] at hget
  have hk' : k < L.length := by simpa using hk
  have hq1_eq : q.1 = L[k]'hk' := by simpa using congrArg Prod.fst hget.symm
  rw [hq1_eq]
  exact List.getElem_mem hk'

private theorem list_eq_headD_cons_tail {l : List Bool} (hlen : 0 < l.length) {b : Bool}
    (hhead : l.headD false = b) : l = b :: l.tail := by
  cases l with
  | nil => simp at hlen
  | cons a as =>
    simp only [List.headD_cons] at hhead
    subst hhead
    rfl

private theorem augStep_used_count (R : List AugRow) {pIdx : ℕ} (hp : pIdx < R.length)
    (p : AugRow) (hp_unused : (R[pIdx]'hp).used = false) :
    let stepFn : AugRow × ℕ → AugRow := fun q =>
      if q.2 == pIdx then ⟨q.1.coeffs.tail, q.1.comb, true⟩ else augClear p q.1
    ((R.zipIdx).map stepFn).countP (fun r => r.used) = R.countP (fun r => r.used) + 1 := by
  intro stepFn
  have haux : ∀ (L : List AugRow) (off : ℕ),
      (∀ j (hj : j < L.length), j + off = pIdx → (L[j]'hj).used = false) →
      ((L.zipIdx off).map stepFn).countP (fun r => r.used) =
        L.countP (fun r => r.used) + (if off ≤ pIdx ∧ pIdx < off + L.length then 1 else 0) := by
    intro L
    induction L with
    | nil =>
      intro off _
      simp
    | cons e es ih =>
      intro off hzero
      rw [List.zipIdx_cons, List.map_cons, List.countP_cons, List.countP_cons]
      have hih := ih (off + 1) fun j hj hEq => by
        have := hzero (j + 1) (Nat.succ_lt_succ hj) (by omega)
        simpa using this
      rw [hih]
      dsimp only [stepFn]
      by_cases hoff : off = pIdx
      · subst off
        have he_u : e.used = false := hzero 0 (by simp) (by simp)
        have hnot1 : ¬ (pIdx + 1 ≤ pIdx ∧ pIdx < pIdx + 1 + es.length) := by omega
        have hyes : pIdx ≤ pIdx ∧ pIdx < pIdx + (es.length + 1) := by omega
        simp only [beq_self_eq_true, ↓reduceIte, he_u, List.length_cons,
          Bool.false_eq_true, ite_eq_right hnot1, ite_eq_left hyes]
      · have hneq : (off == pIdx) = false := beq_false_of_ne hoff
        have hu_clear : (augClear p e).used = e.used := by
          unfold augClear
          split_ifs <;> simp_all
        have hiff : (off + 1 ≤ pIdx ∧ pIdx < off + 1 + es.length) ↔
            (off ≤ pIdx ∧ pIdx < off + (es.length + 1)) := by omega
        simp only [hneq, Bool.false_eq_true, ↓reduceIte, hu_clear, List.length_cons, hiff]
        omega
  have hres := haux R 0 fun j hj hEq => by
    simp only [Nat.add_zero] at hEq
    subst hEq
    exact hp_unused
  simpa [hp] using hres

private theorem augStep_pivot_diag {n m col : ℕ} {A : List (List Bool)} {R : List AugRow}
    (hinv : AugInv n m col A R) {pIdx : ℕ} (hp : pIdx < R.length)
    (hp_unused : (R.getD pIdx ⟨[], [], true⟩).used = false) :
    let p := R.getD pIdx ⟨[], [], true⟩
    let stepFn : AugRow × ℕ → AugRow := fun q =>
      if q.2 == pIdx then ⟨q.1.coeffs.tail, q.1.comb, true⟩ else augClear p q.1
    ∀ r < m, ∀ r' < m,
      (((R.zipIdx).map stepFn).getD r ⟨[], [], true⟩).used = false →
      (((R.zipIdx).map stepFn).getD r' ⟨[], [], true⟩).used = false →
      (((R.zipIdx).map stepFn).getD r ⟨[], [], true⟩).comb.getD r' false = decide (r = r') := by
  intro p stepFn r hr r' hr' hr_u hr'_u
  have hlenR := hinv.len_R
  have hp_m : pIdx < m := hlenR ▸ hp
  have hp_mem : p ∈ R := by
    dsimp only [p]
    rw [List.getD_eq_getElem _ _ hp]
    exact List.getElem_mem hp
  have hp_len_comb : p.comb.length = m := hinv.len_comb p hp_mem
  have hget_step (k : ℕ) (hk : k < m) :
      ((R.zipIdx).map stepFn).getD k ⟨[], [], true⟩ = stepFn (R.getD k ⟨[], [], true⟩, k) := by
    have hk' : k < R.length := hlenR.symm ▸ hk
    rw [List.getD_eq_getElem _ _ (by simp [hk']), List.getElem_map,
      List.getElem_zipIdx, Nat.zero_add, List.getD_eq_getElem _ _ hk']
  rw [hget_step r hr] at hr_u ⊢
  rw [hget_step r' hr'] at hr'_u
  set er := R.getD r ⟨[], [], true⟩
  set er' := R.getD r' ⟨[], [], true⟩
  have hr_ne_p : r ≠ pIdx := fun h => by
    subst h
    simp [stepFn] at hr_u
  have hr'_ne_p : r' ≠ pIdx := fun h => by
    subst h
    simp [stepFn] at hr'_u
  have hr_old_u : er.used = false := by
    simp only [stepFn, beq_false_of_ne hr_ne_p, Bool.false_eq_true, ↓reduceIte, augClear] at hr_u
    split_ifs at hr_u <;> simp_all
  have hr'_old_u : er'.used = false := by
    simp only [stepFn, beq_false_of_ne hr'_ne_p, Bool.false_eq_true, ↓reduceIte, augClear] at hr'_u
    split_ifs at hr'_u <;> simp_all
  simp only [stepFn, beq_false_of_ne hr_ne_p, Bool.false_eq_true, ↓reduceIte, augClear, hr_old_u]
  split_ifs
  · have her_comb : er.comb.length = m :=
      hinv.len_comb er (by
        dsimp only [er]
        rw [List.getD_eq_getElem _ _ (hlenR.symm ▸ hr)]
        exact List.getElem_mem _)
    rw [List.getD_eq_getElem _ _ (by simp [her_comb, hp_len_comb, hr']), List.getElem_zipWith,
      ← List.getD_eq_getElem _ _ (by omega), ← List.getD_eq_getElem _ _ (by omega),
      hinv.diag r hr r' hr' hr_old_u hr'_old_u,
      hinv.diag pIdx hp_m r' hr' hp_unused hr'_old_u,
      decide_eq_false hr'_ne_p.symm, Bool.xor_false]
  · exact hinv.diag r hr r' hr' hr_old_u hr'_old_u

private theorem augStep_pivot_sem {n m col : ℕ} {A : List (List Bool)} {R : List AugRow}
    (hcol : col < n) (hinv : AugInv n m col A R) {pIdx : ℕ} (hp : pIdx < R.length)
    (hp_unused : (R.getD pIdx ⟨[], [], true⟩).used = false)
    (hp_head : (R.getD pIdx ⟨[], [], true⟩).coeffs.headD false = true) :
    let p := R.getD pIdx ⟨[], [], true⟩
    let stepFn : AugRow × ℕ → AugRow := fun q =>
      if q.2 == pIdx then ⟨q.1.coeffs.tail, q.1.comb, true⟩ else augClear p q.1
    ∀ r < m, (((R.zipIdx).map stepFn).getD r ⟨[], [], true⟩).used = false →
      ∀ x : List Bool, x.length = n →
        xorDot (((R.zipIdx).map stepFn).getD r ⟨[], [], true⟩).comb
            (A.map fun row => xorDot row x) =
          xorDot (((R.zipIdx).map stepFn).getD r ⟨[], [], true⟩).coeffs (x.drop (col + 1)) := by
  intro p stepFn r hr hr_u x hx
  have hlenR := hinv.len_R
  have hp_m : pIdx < m := hlenR ▸ hp
  have hp_mem : p ∈ R := by
    dsimp only [p]
    rw [List.getD_eq_getElem _ _ hp]
    exact List.getElem_mem hp
  have hp_len_c : p.coeffs.length = n - col := hinv.len_coeffs p hp_mem
  have hp_len_comb : p.comb.length = m := hinv.len_comb p hp_mem
  have hr_R : r < R.length := hlenR.symm ▸ hr
  have hget_step :
      ((R.zipIdx).map stepFn).getD r ⟨[], [], true⟩ = stepFn (R.getD r ⟨[], [], true⟩, r) := by
    rw [List.getD_eq_getElem _ _ (by simp [hr_R]), List.getElem_map,
      List.getElem_zipIdx, Nat.zero_add, List.getD_eq_getElem _ _ hr_R]
  rw [hget_step] at hr_u ⊢
  set er := R.getD r ⟨[], [], true⟩
  have hr_ne_p : r ≠ pIdx := fun h => by
    subst h
    simp [stepFn] at hr_u
  have hr_old_u : er.used = false := by
    simp only [stepFn, beq_false_of_ne hr_ne_p, Bool.false_eq_true, ↓reduceIte, augClear] at hr_u
    split_ifs at hr_u <;> simp_all
  have her_mem : er ∈ R := by
    dsimp only [er]
    rw [List.getD_eq_getElem _ _ hr_R]
    exact List.getElem_mem hr_R
  have her_c : er.coeffs.length = n - col := hinv.len_coeffs er her_mem
  have her_comb : er.comb.length = m := hinv.len_comb er her_mem
  have hx_drop : x.drop col = x[col] :: x.drop (col + 1) := List.drop_eq_getElem_cons (by omega)
  have hp_cons : p.coeffs = true :: p.coeffs.tail :=
    list_eq_headD_cons_tail (by omega) hp_head
  have hsem_r := hinv.sem r hr hr_old_u x hx
  have hsem_p := hinv.sem pIdx hp_m hp_unused x hx
  simp only [stepFn, beq_false_of_ne hr_ne_p, Bool.false_eq_true, ↓reduceIte, augClear, hr_old_u]
  split_ifs with hhead
  · have her_cons : er.coeffs = true :: er.coeffs.tail :=
      list_eq_headD_cons_tail (by omega) hhead
    rw [xorDot_xor_left (by omega : er.comb.length = p.comb.length),
      hsem_r, hsem_p, hx_drop, her_cons, hp_cons, xorDot_cons, xorDot_cons,
      xorDot_xor_left (by simp [her_c, hp_len_c])]
    exact bool_xor_pivot x[col] _ _
  · have her_cons : er.coeffs = false :: er.coeffs.tail :=
      list_eq_headD_cons_tail (by omega) (Bool.eq_false_of_not_eq_true hhead)
    rw [hsem_r, hx_drop, her_cons, xorDot_cons, Bool.false_and, Bool.false_xor]
    rfl

private theorem augInv_step_noPivot {n m col : ℕ} {A : List (List Bool)} {R : List AugRow}
    (hcol : col < n) (hinv : AugInv n m col A R)
    (hp : ¬ (R.findIdx fun e => (!e.used) && e.coeffs.headD false) < R.length) :
    AugInv n m (col + 1) A (R.map fun e => ⟨e.coeffs.tail, e.comb, e.used⟩) := by
  have hsub : n - col - 1 = n - (col + 1) := by omega
  have hlenR : R.length = m := hinv.len_R
  have hall_zero : ∀ r < m, (R.getD r ⟨[], [], true⟩).used = false →
      (R.getD r ⟨[], [], true⟩).coeffs.headD false = false := by
    intro r hr hr_u
    have hr' : r < R.length := hlenR.symm ▸ hr
    have hnot : ∀ e ∈ R, ((!e.used) && e.coeffs.headD false) = false := fun e he => by
      by_contra hne
      exact hp (List.findIdx_lt_length.mpr ⟨e, he, Bool.eq_true_of_not_eq_false hne⟩)
    have hmem : R.getD r ⟨[], [], true⟩ ∈ R := by
      rw [List.getD_eq_getElem _ _ hr']
      exact List.getElem_mem hr'
    have h := hnot _ hmem
    rw [hr_u] at h
    simpa only [Bool.not_false, Bool.true_and] using h
  refine
    { len_R := by simp [hlenR]
      len_coeffs := fun row hrow => by
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hrow
        simp [hinv.len_coeffs e he, hsub]
      len_comb := fun row hrow => by
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hrow
        exact hinv.len_comb e he
      used_le := by
        have hcnt : (R.map fun e => (⟨e.coeffs.tail, e.comb, e.used⟩ : AugRow)).countP
            (fun r => r.used) = R.countP (fun r => r.used) := by
          rw [List.countP_map]
          rfl
        rw [hcnt]
        exact hinv.used_le.trans (Nat.le_succ _)
      diag := fun r hr r' hr' hr_u hr'_u => by
        have hr1 : r < R.length := hlenR.symm ▸ hr
        have hr1' : r' < R.length := hlenR.symm ▸ hr'
        have hgetM (k : ℕ) (hk : k < R.length) :
            (R.map fun e => (⟨e.coeffs.tail, e.comb, e.used⟩ : AugRow)).getD k ⟨[], [], true⟩ =
              ⟨(R[k]'hk).coeffs.tail, (R[k]'hk).comb, (R[k]'hk).used⟩ := by
          rw [List.getD_eq_getElem _ _ (by simp [hk]), List.getElem_map]
        rw [hgetM r hr1] at hr_u ⊢
        rw [hgetM r' hr1'] at hr'_u
        have hdiag := hinv.diag r hr r' hr'
        rw [List.getD_eq_getElem _ _ hr1, List.getD_eq_getElem _ _ hr1'] at hdiag
        exact hdiag hr_u hr'_u
      sem := fun r hr hr_u x hx => by
        have hr1 : r < R.length := hlenR.symm ▸ hr
        rw [List.getD_eq_getElem _ _ (by simp [hr1]), List.getElem_map] at hr_u ⊢
        set er := R.getD r ⟨[], [], true⟩
        have her_eq : R[r]'hr1 = er := (List.getD_eq_getElem _ _ hr1).symm
        rw [her_eq] at hr_u ⊢
        have her_mem : er ∈ R := by
          dsimp only [er]
          rw [List.getD_eq_getElem _ _ hr1]
          exact List.getElem_mem hr1
        have her_c : er.coeffs.length = n - col := hinv.len_coeffs er her_mem
        have her_cons : er.coeffs = false :: er.coeffs.tail :=
          list_eq_headD_cons_tail (by omega) (hall_zero r hr hr_u)
        have hx_drop : x.drop col = x[col] :: x.drop (col + 1) :=
          List.drop_eq_getElem_cons (by omega)
        rw [hinv.sem r hr hr_u x hx, hx_drop, her_cons, xorDot_cons, Bool.false_and, Bool.false_xor]
        rfl }

private theorem augInv_step {n m col : ℕ} {A : List (List Bool)} {R : List AugRow}
    (hcol : col < n) (hinv : AugInv n m col A R) :
    AugInv n m (col + 1) A (augStep R) := by
  have hsub : n - col - 1 = n - (col + 1) := by omega
  have hlenR : R.length = m := hinv.len_R
  unfold augStep
  set pIdx := R.findIdx fun e => (!e.used) && e.coeffs.headD false
  by_cases hp : pIdx < R.length
  · simp only [hp, ↓reduceIte]
    set p := R.getD pIdx ⟨[], [], true⟩
    have hp_mem : p ∈ R := by
      dsimp only [p]
      rw [List.getD_eq_getElem _ _ hp]
      exact List.getElem_mem hp
    have hp_sat : (!p.used) && p.coeffs.headD false = true := by
      have hsat : ((!R[pIdx].used) && R[pIdx].coeffs.headD false) = true :=
        List.findIdx_getElem (p := fun e : AugRow => (!e.used) && e.coeffs.headD false)
          (xs := R) (w := hp)
      have hp_eq : p = R[pIdx]'hp := List.getD_eq_getElem _ _ hp
      rw [hp_eq]
      exact hsat
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp_sat
    obtain ⟨hp_unused, hp_head⟩ := hp_sat
    have hp_len_c : p.coeffs.length = n - col := hinv.len_coeffs p hp_mem
    have hp_len_comb : p.comb.length = m := hinv.len_comb p hp_mem
    have hp_unused' : (R[pIdx]'hp).used = false := by
      rwa [← List.getD_eq_getElem _ _ hp]
    let stepFn : AugRow × ℕ → AugRow := fun q =>
      if q.2 == pIdx then ⟨q.1.coeffs.tail, q.1.comb, true⟩ else augClear p q.1
    have hused_count := augStep_used_count R hp p hp_unused'
    exact
      { len_R := by simp [hlenR]
        len_coeffs := fun row hrow => by
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hrow
          have hqc := hinv.len_coeffs q.1 (mem_of_mem_zipIdx hq)
          change (stepFn q).coeffs.length = n - (col + 1)
          dsimp only [stepFn]
          split_ifs
          · simp [hqc, hsub]
          · unfold augClear
            split_ifs <;> simp [hqc, hp_len_c, hsub]
        len_comb := fun row hrow => by
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hrow
          have hqcomb := hinv.len_comb q.1 (mem_of_mem_zipIdx hq)
          change (stepFn q).comb.length = m
          dsimp only [stepFn]
          split_ifs
          · exact hqcomb
          · unfold augClear
            split_ifs <;> simp [hqcomb, hp_len_comb]
        used_le := by
          change ((R.zipIdx).map stepFn).countP (fun r => r.used) ≤ col + 1
          rw [hused_count]
          have := hinv.used_le
          omega
        diag := augStep_pivot_diag hinv hp hp_unused
        sem := augStep_pivot_sem hcol hinv hp hp_unused hp_head }
  · simp only [hp, ↓reduceIte]
    exact augInv_step_noPivot hcol hinv hp

/-- Initial augmented matrix for an `m × n` `𝔽₂` matrix `A`. -/
@[expose] def initAugRows (m : ℕ) (A : List (List Bool)) : List AugRow :=
  (A.zipIdx).map fun q =>
    ⟨q.1, (List.range m).map fun k => decide (k = q.2), false⟩

private theorem augInv_init {n m : ℕ} {A : List (List Bool)}
    (hA_len : A.length = m) (hA_width : ∀ r ∈ A, r.length = n) :
    AugInv n m 0 A (initAugRows m A) := by
  refine
    { len_R := by simp [initAugRows, hA_len]
      len_coeffs := fun row hrow => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hrow
        rw [Nat.sub_zero]
        exact hA_width q.1 (mem_of_mem_zipIdx hq)
      len_comb := fun row hrow => by
        obtain ⟨q, -, rfl⟩ := List.mem_map.mp hrow
        simp
      used_le := by
        have : (initAugRows m A).countP (fun r => r.used) = 0 := by
          simp [initAugRows, List.countP_map]
        omega
      diag := fun r hr r' hr' _ _ => by
        have hr1 : r < A.length := hA_len.symm ▸ hr
        have hcomb_eq : ((initAugRows m A).getD r ⟨[], [], true⟩).comb =
            (List.range m).map fun k => decide (k = r) := by
          unfold initAugRows
          rw [List.getD_eq_getElem _ _ (by simp [hr1]), List.getElem_map, List.getElem_zipIdx]
          simp only [Nat.zero_add]
        rw [hcomb_eq, List.getD_eq_getElem _ _ (by simp [hr']), List.getElem_map,
          List.getElem_range]
        exact decide_eq_decide.mpr eq_comm
      sem := fun r hr _ x _ => by
        have hr1 : r < A.length := hA_len.symm ▸ hr
        unfold initAugRows
        rw [List.getD_eq_getElem _ _ (by simp [hr1]), List.getElem_map, List.getElem_zipIdx]
        dsimp only
        rw [Nat.zero_add, List.drop_zero]
        rw [xorDot_eq_of_single_nonzero (k := r) (by simp [hA_len]) (by simp [hr])]
        · rw [List.getD_eq_getElem _ _ (by simp [hr]), List.getElem_map, List.getElem_range,
            decide_eq_true rfl, Bool.true_and, List.getD_eq_getElem _ _ (by simp [hr1]),
            List.getElem_map]
        · intro k hk hkr
          have hkm : k < m := by simpa using hk
          rw [List.getD_eq_getElem _ _ hk, List.getElem_map, List.getElem_range]
          exact decide_eq_false hkr }

/-- Extract a nonzero linear dependence `λ : List Bool` from an `m × n` `𝔽₂` matrix with `n < m`. -/
@[expose] def findLinDep (n m : ℕ) (A : List (List Bool)) : List Bool :=
  let finalR := augStep^[n] (initAugRows m A)
  let r0 := finalR.findIdx fun row => !row.used
  (finalR.getD r0 ⟨[], [], true⟩).comb

/-- Soundness of `findLinDep`: for any `m × n` Boolean matrix with `n < m`, returns a nonzero
vector `λ` of length `m` in the left `𝔽₂`-kernel of `A`. -/
theorem findLinDep_spec {n m : ℕ} {A : List (List Bool)}
    (hnm : n < m) (hA_len : A.length = m) (hA_width : ∀ r ∈ A, r.length = n) :
    let lam := findLinDep n m A
    lam.length = m ∧
    (∃ r < m, lam.getD r false = true) ∧
    ∀ x : List Bool, x.length = n → xorDot lam (A.map fun row => xorDot row x) = false := by
  have hiter : ∀ k ≤ n, AugInv n m k A (augStep^[k] (initAugRows m A)) := by
    intro k hk
    induction k with
    | zero => exact augInv_init hA_len hA_width
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact augInv_step (by omega) (ih (by omega))
  have hinv := hiter n le_rfl
  set finalR := augStep^[n] (initAugRows m A)
  have hex_unused : ∃ row ∈ finalR, !row.used = true := by
    by_contra hall
    push Not at hall
    have hall_used : ∀ row ∈ finalR, row.used = true := fun row hrow => by
      have := hall row hrow
      cases hu : row.used <;> simp_all
    have hcnt : finalR.countP (fun row => row.used) = finalR.length :=
      List.countP_eq_length.mpr hall_used
    have := hinv.used_le
    have := hinv.len_R
    omega
  set r0 := finalR.findIdx fun row => !row.used
  have hr0_lt : r0 < finalR.length := List.findIdx_lt_length.mpr hex_unused
  have hr0_m : r0 < m := hinv.len_R ▸ hr0_lt
  have hr0_unused : (finalR.getD r0 ⟨[], [], true⟩).used = false := by
    have hsat : (!finalR[r0].used) = true :=
      List.findIdx_getElem (p := fun row : AugRow => !row.used) (xs := finalR) (w := hr0_lt)
    rw [List.getD_eq_getElem _ _ hr0_lt]
    simpa using hsat
  have hr0_mem : finalR.getD r0 ⟨[], [], true⟩ ∈ finalR := by
    rw [List.getD_eq_getElem _ _ hr0_lt]
    exact List.getElem_mem hr0_lt
  change (finalR.getD r0 ⟨[], [], true⟩).comb.length = m ∧
    (∃ r < m, (finalR.getD r0 ⟨[], [], true⟩).comb.getD r false = true) ∧
    ∀ x : List Bool, x.length = n →
      xorDot (finalR.getD r0 ⟨[], [], true⟩).comb (A.map fun row => xorDot row x) = false
  refine ⟨hinv.len_comb _ hr0_mem, ⟨r0, hr0_m, ?_⟩, fun x hx => ?_⟩
  · simpa using hinv.diag r0 hr0_m r0 hr0_m hr0_unused hr0_unused
  · rw [hinv.sem r0 hr0_m hr0_unused x hx]
    have hlen0 : (finalR.getD r0 ⟨[], [], true⟩).coeffs.length = 0 := by
      have := hinv.len_coeffs _ hr0_mem
      omega
    rw [List.eq_nil_of_length_eq_zero hlen0, xorDot_nil_left]

end Cslib.Complexity
