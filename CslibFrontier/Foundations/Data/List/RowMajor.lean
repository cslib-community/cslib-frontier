/-
Copyright (c) 2026 Erik Demaine, Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.List.FinRange
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.List.GetD

/-!
# Row-major finite arrays as lists

## Main results

* `List.flatMap_ofFn_prod`: nested row-major enumeration agrees with the existing product
  equivalence on finite indices.
* `List.getD_flatMap_ofFn`: read a cell at its ordinary flat row-major index.
* `List.getElem?_flatMap_mul_add`: read entry `j` of block `i` of a flattened list whose blocks
  all have length `M`.
* `List.take_succ_finRange`: extend a prefix `(finRange n).take k` by one element `⟨k, hk⟩`.
* `List.mul_add_lt_sq`: row-major index `a * n + b < n * n` for `a < n` and `b < n`.
* `List.rowMajor_div_eq`, `List.rowMajor_mod_eq`: recover row `a` and column `b` from `a * m + b`
  when `b < m`.
* `List.fin_mul_add_inj`: row-major flat-index injectivity for `Fin M × Fin N`.
-/

public section

namespace List

/-- Flattening all rows enumerates the standard finite product equivalence. -/
theorem flatMap_ofFn_prod {α : Type*} {n d : ℕ} (f : Fin n → Fin d → α) :
    (finRange n).flatMap (fun i => ofFn (f i)) =
      ofFn (fun p : Fin (n * d) => f (finProdFinEquiv.symm p).1
        (finProdFinEquiv.symm p).2) := by
  rw [ofFn_mul]
  simp only [ofFn_eq_map, ← flatMap_def]
  apply flatMap_congr
  intro i _
  apply map_congr_left
  intro j _
  have heq : (⟨i.val * d + j.val, by
      calc
        i.val * d + j.val < i.val * d + d := Nat.add_lt_add_left j.isLt _
        _ = (i.val + 1) * d := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ n * d := Nat.mul_le_mul_right d i.isLt⟩ : Fin (n * d)) = finProdFinEquiv (i, j) := by
    apply Fin.ext
    simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]
  simp only [heq, Equiv.symm_apply_apply]

/-- Ordinary flat indexing reads the corresponding original row and column. -/
theorem getD_flatMap_ofFn {α : Type*} {n d : ℕ} (f : Fin n → Fin d → α)
    (default : α) (i : Fin n) (j : Fin d) :
    ((finRange n).flatMap (fun i => ofFn (f i))).getD (i.val * d + j.val) default =
      f i j := by
  rw [flatMap_ofFn_prod]
  have heq : i.val * d + j.val = (finProdFinEquiv (i, j)).val := by
    simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]
  rw [heq, getD_eq_getElem _ _ (by
    rw [length_ofFn]
    exact (finProdFinEquiv (i, j)).isLt), List.getElem_ofFn]
  exact congrArg (fun p => f p.1 p.2) (finProdFinEquiv.symm_apply_apply (i, j))

/-- Indexing a flattened list whose blocks all have length `M`: position `i * M + j` is entry `j`
of block `i`. -/
theorem getElem?_flatMap_mul_add {ι δ : Type*} (l : List ι) (f : ι → List δ) (M : ℕ)
    (hf : ∀ x ∈ l, (f x).length = M) {i j : ℕ} (hi : i < l.length) (hj : j < M) :
    (l.flatMap f)[i * M + j]? = (f l[i])[j]? := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x l ih =>
    have hx := hf x (by simp)
    rw [List.flatMap_cons]
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      rw [List.getElem?_append_left (by omega)]
    | succ i =>
      rw [List.getElem?_append_right (by rw [hx, Nat.succ_mul]; omega), hx]
      have : (i + 1) * M + j - M = i * M + j := by rw [Nat.succ_mul]; omega
      rw [this, ih (fun y hy => hf y (by simp [hy])) (by simpa using hi)]
      simp

/-- Extending a prefix of `finRange n` by one element appends `⟨k, hk⟩`. -/
theorem take_succ_finRange {n k : ℕ} (hk : k < n) :
    (finRange n).take (k + 1) = (finRange n).take k ++ [⟨k, hk⟩] := by
  have hlen : k < (finRange n).length := by simpa using hk
  rw [take_add_one, getElem?_eq_getElem hlen, getElem_finRange]
  rfl

/-- Row-major index bound for an `n × n` square table: `a * n + b < n * n`. -/
theorem mul_add_lt_sq {n a b : ℕ} (ha : a < n) (hb : b < n) : a * n + b < n * n := by
  rw [Nat.mul_comm]
  exact Nat.mul_add_lt_mul_of_lt_of_lt ha hb

/-- Recover the row coordinate from a row-major flat index `a * m + b` with `b < m`. -/
theorem rowMajor_div_eq {a b m : ℕ} (hb : b < m) : (a * m + b) / m = a := by
  rw [Nat.mul_comm, Nat.mul_add_div (Nat.zero_lt_of_lt hb), Nat.div_eq_of_lt hb, Nat.add_zero]

/-- Recover the column coordinate from a row-major flat index `a * m + b` with `b < m`. -/
theorem rowMajor_mod_eq {a b m : ℕ} (hb : b < m) : (a * m + b) % m = b := by
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]

/-- Two row-major indices agree exactly when their rows and columns do. -/
theorem fin_mul_add_inj {M N : ℕ} {x₁ x₂ : Fin M} {y₁ y₂ : Fin N} :
    x₁.val * N + y₁.val = x₂.val * N + y₂.val ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  simpa [Fin.ext_iff, finProdFinEquiv, Nat.mul_comm, Nat.add_comm] using
    (finProdFinEquiv.apply_eq_iff_eq (x := (x₁, y₁)) (y := (x₂, y₂)))

end List
