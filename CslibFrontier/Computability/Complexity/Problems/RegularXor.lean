/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.RegularSyndrome
public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Complexity.Problems.XorChoice
import CslibFrontier.Computability.Circuit.Boolean.PippengerFischer
import CslibFrontier.Computability.Complexity.Classes.PH.KarpLipton
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Regular XOR sumsets and nonuniform circuits

The hypothesis needed for the separation below is open. The quartic lower bound in
`Cslib.Code.exists_hard_regularXor_translate` supplies just one exponent. Here we show
that proving the same lower bound for arbitrarily large exponents would separate P and NP.

Represent the two groups of lists by a prefix of an XOR choice instance and leave the
target bits as input. If NP has polynomial-size circuits, the decision problem has such
circuits with a common polynomial for every instance. Hardwiring the prefix gives a
membership circuit for the first sumset, hence a separator against any disjoint set.
This argument needs no uniform procedure for constructing hard arrays. It is an original
application of the library's nonuniform closure and substitution results.

## Main results

* `Cslib.Complexity.XorChoice.mem_regularXorSums_iff` identifies the XOR choice instances.
* `Cslib.Complexity.XorChoice.exists_membership_circuits` gives the conditional circuit upper bound.
* `Cslib.Complexity.not_NP_subset_PPoly_of_hard_regularXor_separators` allows two different samples.
* `Cslib.Complexity.P_ne_NP_of_hard_regularXor_translate` uses the quartic theorem's dimensions.
-/

public section

namespace Cslib.Complexity

open Cslib.Code Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM

namespace XorChoice

variable {b n m : ℕ}

/-- The first block of lists contains the matrix columns grouped by chunk.
The second block contains the given lists. -/
theorem mem_regularXorSums_iff (g : Fin m → Fin b → BitString n)
    (H : Matrix (Fin n) (Fin m × Fin b) Bool) (u : BitString n) :
    u ∈ regularXorSums g H ↔
      (⟨rows (Fin.append (fun i j => H.col (i, j)) g), List.ofFn u⟩ : XorChoiceInstance) ∈
        XorChoice := by
  rw [mem_rows_iff]
  constructor
  · rintro ⟨x, hx, s, rfl⟩
    obtain ⟨t, rfl⟩ := (isRegularWord_iff_exists_positions x).mp hx
    refine ⟨Fin.append t s, ?_⟩
    rw [Fin.sum_univ_add, syndrome_regularWord]
    simp only [Fin.append_left, Fin.append_right]
  · rintro ⟨w, rfl⟩
    let t := fun i : Fin m => w (Fin.castAdd m i)
    refine ⟨regularWord t, isRegular_regularWord t, fun i => w (Fin.natAdd m i), ?_⟩
    rw [syndrome_regularWord, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, t]

private theorem prefix_length_le (g : Fin (m + m) → Fin b → BitString n) :
    (Encoding.delimit (encXorLists (rows g))).length + n + 1 ≤ (m + b + n + 4) ^ 4 := by
  have hrows : (encXorLists (rows g)).length =
      2 * ((m + m) * (2 * (b * n) + b)) + (m + m) := by
    simp [encXorLists, rows, List.map_ofFn, List.sum_ofFn]
  rw [length_delimit, hrows]
  ring_nf
  omega

/-- If NP over bit strings has polynomial-size circuits, every regular XOR sumset
has a full binary membership circuit. One exponent works for all input lengths, all
list sizes, and every choice of list entries and matrix. -/
theorem exists_membership_circuits (hNP : NP encBits ⊆ PPolyOn encBits) :
    ∃ c : ℕ, ∀ m b n : ℕ, ∀ (g : Fin m → Fin b → BitString n)
      (H : Matrix (Fin n) (Fin m × Fin b) Bool),
      ∃ C : Circuit (fullSignature 2 Bool) n 1, C.size ≤ (m + b + n + 4) ^ c ∧
        ∀ x, C.eval fullInterpretation x 0 = true ↔ x ∈ regularXorSums g H := by
  classical
  have hu : XorChoice ∈ PPolyOn encXorChoice :=
    SigmaP_subset_PPolyOn_of_NP_subset_PPoly hNP 1 (by rw [SigmaP_one]; exact mem_NP)
  obtain ⟨L, hL, hmem⟩ := hu
  obtain ⟨c, hc⟩ := mem_PPoly_iff_exists_mem_SIZE.mp hL
  refine ⟨5 * c + 1, ?_⟩
  intro m b n g H
  let table := rows (Fin.append (fun i j => H.col (i, j)) g)
  let pre := Encoding.delimit (encXorLists table)
  let f : BooleanFunction n := fun x => decide (x ∈ regularXorSums g H)
  have he (x : BitString n) : f x = true ↔ pre ++ (List.ofFn x).take n ∈ L := by
    rw [List.take_of_length_le (by simp)]
    simp only [f, decide_eq_true_eq, mem_regularXorSums_iff, hmem, encXorChoice_apply,
      encXorChoiceFields, encProd_apply, encBits_apply]
    rfl
  obtain ⟨C, hC, hsize⟩ := exists_computes_size_eq_complexity
    (I := fullInterpretation (k := 2)) (f := single f)
  refine ⟨C, ?_, fun x => ?_⟩
  case refine_2 =>
    rw [hC, single_apply]
    simp only [f, decide_eq_true_eq]
  rw [hsize]
  refine (PippengerFischer.complexity_fullInterpretation_le_deMorgan _).trans ?_
  refine (complexity_le_of_append_take L pre (le_refl n) he).trans ?_
  let q := m + b + n + 4
  have hq : 4 ≤ q := by unfold q; omega
  have hp : pre.length + n + 1 ≤ q ^ 4 := prefix_length_le _
  have hcoeff : c ≤ q ^ c :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)
  have hpoly : c * (pre.length + n + 1) ^ c ≤ q ^ (5 * c) := by
    rw [show 5 * c = c + 4 * c by omega, pow_add, pow_mul]
    exact Nat.mul_le_mul hcoeff (Nat.pow_le_pow_left hp _)
  refine (Nat.add_le_add_right ((hc _).trans hpoly) 2).trans ?_
  change q ^ (5 * c) + 2 ≤ q ^ (5 * c + 1)
  rw [pow_succ]
  nlinarith [Nat.one_le_pow (5 * c) q (by omega)]

end XorChoice

/-- A superpolynomial separator lower bound for disjoint regular XOR sumsets would place
NP outside P/poly. The lower bound is measured in the combined dimensions so that all
fixed data can be included in the polynomial-size prefix. The two samples may differ. -/
theorem not_NP_subset_PPoly_of_hard_regularXor_separators
    (hard : ∀ c : ℕ, ∃ (m b n : ℕ) (g g' : Fin m → Fin b → BitString n)
        (H H' : Matrix (Fin n) (Fin m × Fin b) Bool) (z : BitString n),
      (∀ u ∈ regularXorSums g H, ∀ v ∈ regularXorSums g' H', u ≠ v + z) ∧
      ∀ C : Circuit (fullSignature 2 Bool) n 1,
        (∀ u ∈ regularXorSums g H, C.eval fullInterpretation u 0 = true) →
        (∀ v ∈ regularXorSums g' H', C.eval fullInterpretation (v + z) 0 = false) →
        (m + b + n + 4) ^ c < C.size) :
    ¬ (NP encBits ⊆ PPolyOn encBits) := by
  intro hNP
  obtain ⟨c, hc⟩ := XorChoice.exists_membership_circuits hNP
  obtain ⟨m, b, n, g, g', H, H', z, hdisj, hlower⟩ := hard c
  obtain ⟨C, hsize, hC⟩ := hc m b n g H
  refine hsize.not_gt (hlower C (fun u hu => (hC u).2 hu) ?_)
  intro v hv
  apply Bool.eq_false_iff.mpr
  exact fun h => hdisj _ ((hC _).1 h) v hv rfl

/-- Strengthening `Cslib.Code.exists_hard_regularXor_translate` from exponent four to
arbitrarily large exponents at the same dimensions would separate P and NP. The hypothesis
is a lower bound against all full binary circuits on a disjoint promise. -/
theorem P_ne_NP_of_hard_regularXor_translate
    (hard : ∀ d : ℕ, ∃ m : ℕ, 2 ^ 16 ≤ m ∧
      let b := 4096 * m ^ 2
      let n := m * (16 * Nat.log 2 m)
      ∃ (g : Fin m → Fin b → BitString n) (H : Matrix (Fin n) (Fin m × Fin b) Bool)
        (z : BitString n),
        (∀ u ∈ regularXorSums g H, ∀ v ∈ regularXorSums g H, u ≠ v + z) ∧
        ∀ C : Circuit (fullSignature 2 Bool) n 1,
          (∀ u ∈ regularXorSums g H, C.eval fullInterpretation u 0 = true) →
          (∀ v ∈ regularXorSums g H, C.eval fullInterpretation (v + z) 0 = false) →
          m ^ d < C.size) :
    P encBits ≠ NP encBits := by
  intro heq
  refine not_NP_subset_PPoly_of_hard_regularXor_separators ?_ (heq ▸ P_subset_PPolyOn)
  intro c
  obtain ⟨m, hm, g, H, z, hdisj, hlower⟩ := hard (3 * c)
  refine ⟨m, 4096 * m ^ 2, m * (16 * Nat.log 2 m), g, g, H, H, z, hdisj, ?_⟩
  intro C hyes hno
  refine lt_of_le_of_lt ?_ (hlower C hyes hno)
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  have hlog := Nat.mul_le_mul_left m (Nat.log_le_self 2 m)
  have hc := Nat.mul_le_mul_right (m ^ 2) (show 4114 ≤ m by omega)
  nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) m]

end Cslib.Complexity
