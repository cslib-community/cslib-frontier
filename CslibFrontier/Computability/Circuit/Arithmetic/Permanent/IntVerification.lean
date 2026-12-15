/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Determinant
public import CslibFrontier.Computability.Circuit.Arithmetic.IntBitSize
public import CslibFrontier.Computability.Circuit.Arithmetic.IntPIT
public import CslibFrontier.Computability.Complexity.Classes.InfinitelyOften
public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Counting
public import CslibFrontier.Computability.Complexity.Problems.Permanent.Basic
public import CslibFrontier.Computability.Complexity.Reduction.EncTuring
import CslibFrontier.Computability.Circuit.Arithmetic.Permanent.Verification
import CslibFrontier.Computability.Complexity.Classes.Oracle.Lowness
import CslibFrontier.Computability.Complexity.Classes.Oracle.SubexpLowness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryTestBit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary.Decode
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Foundations.Data.Matrix.Permanent
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Verifying the integer-matrix permanent with guessed arithmetic circuits

This module extends the Laplace-expansion verification of
`CslibFrontier.Computability.Circuit.Arithmetic.Permanent.Verification` from 0/1 matrices
(`Cslib.Complexity.ZeroOnePermanent`) to general integer matrices
(`Cslib.Complexity.IntPermanent`), represented under the canonical signed table encoding
`Cslib.Complexity.encIntTable` and length-delimited signed bit-graph oracle
`Cslib.Complexity.bitGraph encIntTable (fun A => delimCode encIntBin (IntPermanent A))`
[Arora and Barak, Lemma 16.25][AroraBarak09].

For an `m × m` integer table `A` with maximum entry bit-length `B = intTableMaxBits A`, every
entry satisfies `|A_{i,j}| < 2 ^ B`, so `|IntPermanent A| ≤ m! * (2 ^ B) ^ m` and
`|IntPermanent A| < 2 ^ (m * (m + B) + 1)`.
Evaluating a Laplace-verified integer permanent circuit modulo the tight power-of-two modulus
`intTableModulus A = 2 ^ (m * (m + B) + 2)` via `intModularOutputs` and applying signed-centered
recovery (`recoverSignedCentered`) recovers `IntPermanent A` exactly.

## Main results

* `Cslib.Circuits.Arithmetic.bitGraph_intPermanent_mem_NP` and
  `Cslib.Circuits.Arithmetic.bitGraph_intPermanent_mem_coNP`: under `IntPIT ∈ NP` and polynomial
  bit-size integer circuits for `permFamily ℤ`, the delimited integer-permanent bit graph lies in
  `NP ∩ coNP`.
* `Cslib.Circuits.Arithmetic.PWithOracle_bitGraph_intPermanent_subset`: under the same hypotheses,
  `P` with the delimited integer-permanent bit-graph oracle lies in `NP ∩ coNP`.
* `Cslib.Circuits.Arithmetic.mem_NP_inter_coNP_of_encTuringReducible_intPermanent`: any language
  with a polynomial-time functional Turing reduction (`EncTuringReducible`) to `IntPermanent`
  lies in `NP ∩ coNP` under the same hypotheses.
* `Cslib.Circuits.Arithmetic.bitGraph_intPermanent_mem_NSUBEXP_of_IntPIT_mem_NSUBEXP`,
  `compl_bitGraph_intPermanent_mem_NSUBEXP_of_IntPIT_mem_NSUBEXP`,
  `bitGraph_intPermanent_mem_NSUBEXP_of_hasSubexpBitSizeIntCircuits`, and
  `compl_bitGraph_intPermanent_mem_NSUBEXP_of_hasSubexpBitSizeIntCircuits`: subexponential
  verification regimes.

## References

* [V. Kabanets, R. Impagliazzo, *Derandomizing polynomial identity tests means proving circuit
  lower bounds*][KabanetsImpagliazzo2004]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak07]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
-/

public section

namespace Cslib.Circuits.Arithmetic

open MvPolynomial Turing.MultiTapeTM Cslib.Complexity

/-! ### Bit-size bound, tight modulus, and signed-centered recovery -/

/-- Maximum binary magnitude bit length `z.natAbs.size` across all entries of an integer table. -/
def intTableMaxBits (A : List (List ℤ)) : ℕ :=
  A.foldl (fun b row => row.foldl (fun b' z => max b' z.natAbs.size) b) 0

/-- Tight power-of-two modulus exponent `m * (m + B) + 2` for an `m × m` integer table with
maximum entry bit length `B`. -/
def intTableModulusExp (A : List (List ℤ)) : ℕ :=
  A.length * (A.length + intTableMaxBits A) + 2

/-- Tight power-of-two modulus `2 ^ (m * (m + B) + 2)` covering `2 * |IntPermanent A| + 1`. -/
def intTableModulus (A : List (List ℤ)) : ℕ :=
  2 ^ intTableModulusExp A

/-- Recover a signed integer `z` with `z.natAbs < half` from its canonical nonnegative residue
`r = (z : ZMod (2 * half)).val`. -/
def recoverSignedCentered (half r : ℕ) : ℤ :=
  if r < half then (r : ℤ) else (r : ℤ) - ((2 * half : ℕ) : ℤ)

private theorem le_foldl_max {α : Type*} (l : List α) (f : α → ℕ) (init : ℕ) :
    init ≤ l.foldl (fun b x => max b (f x)) init := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons a l ih => exact (Nat.le_max_left _ _).trans (ih _)

private theorem mem_le_foldl_max {α : Type*} {l : List α} {f : α → ℕ} {init : ℕ}
    {x : α} (hx : x ∈ l) : f x ≤ l.foldl (fun b y => max b (f y)) init := by
  induction l generalizing init with
  | nil => cases hx
  | cons a l ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (Nat.le_max_right _ _).trans (le_foldl_max l f _)
    · exact ih hx

private theorem foldl_max_le {α : Type*} {l : List α} {f : α → ℕ} {init B : ℕ}
    (hinit : init ≤ B) (hl : ∀ x ∈ l, f x ≤ B) :
    l.foldl (fun b x => max b (f x)) init ≤ B := by
  induction l generalizing init with
  | nil => exact hinit
  | cons a l ih =>
    rw [List.foldl_cons]
    exact ih (max_le hinit (hl a List.mem_cons_self))
      fun x hx => hl x (List.mem_cons_of_mem a hx)

private theorem le_outer_foldl_max (A : List (List ℤ)) (init : ℕ) :
    init ≤ A.foldl (fun b r => r.foldl (fun b' w => max b' w.natAbs.size) b) init := by
  induction A generalizing init with
  | nil => exact le_rfl
  | cons r rs ih =>
    rw [List.foldl_cons]
    exact (le_foldl_max r _ init).trans (ih _)

private theorem mem_row_le_foldl_max (A : List (List ℤ)) (init : ℕ) {row : List ℤ} {z : ℤ}
    (hrow : row ∈ A) (hz : z ∈ row) :
    z.natAbs.size ≤
      A.foldl (fun b r => r.foldl (fun b' w => max b' w.natAbs.size) b) init := by
  induction A generalizing init with
  | nil => cases hrow
  | cons r rs ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hrow with rfl | hrow
    · exact (mem_le_foldl_max (f := fun w : ℤ => w.natAbs.size) (init := init) hz).trans
        (le_outer_foldl_max rs _)
    · exact ih _ hrow

private theorem mem_row_le_intTableMaxBits {A : List (List ℤ)} {row : List ℤ} {z : ℤ}
    (hrow : row ∈ A) (hz : z ∈ row) : z.natAbs.size ≤ intTableMaxBits A :=
  mem_row_le_foldl_max A 0 hrow hz

private theorem natAbs_size_tableMatrix_le (A : List (List ℤ)) (i j : Fin A.length) :
    (tableMatrix A i j).natAbs.size ≤ intTableMaxBits A := by
  dsimp only [tableMatrix_apply]
  by_cases hj : (j : ℕ) < A[i].length
  · rw [List.getD_eq_getElem _ _ hj]
    exact mem_row_le_intTableMaxBits (List.getElem_mem _) (List.getElem_mem _)
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hj)]
    simp

private theorem natAbs_tableMatrix_lt_two_pow (A : List (List ℤ)) (i j : Fin A.length) :
    (tableMatrix A i j).natAbs < 2 ^ intTableMaxBits A :=
  (Nat.lt_size_self _).trans_le
    (Nat.pow_le_pow_right (by norm_num) (natAbs_size_tableMatrix_le A i j))

/-- For an `m × m` integer table with maximum entry bit length `B`, the permanent magnitude is
at most `m! * (2 ^ B) ^ m`. -/
theorem natAbs_intPermanent_le_factorial_mul_pow (A : List (List ℤ)) :
    (IntPermanent A).natAbs ≤ A.length.factorial * (2 ^ intTableMaxBits A) ^ A.length := by
  rw [IntPermanent, Matrix.permanent]
  calc (∑ σ : Equiv.Perm (Fin A.length), ∏ i : Fin A.length, tableMatrix A (σ i) i).natAbs
      ≤ ∑ σ : Equiv.Perm (Fin A.length),
          (∏ i : Fin A.length, tableMatrix A (σ i) i).natAbs :=
        Int.natAbs_sum_le _ _
    _ = ∑ σ : Equiv.Perm (Fin A.length),
          ∏ i : Fin A.length, (tableMatrix A (σ i) i).natAbs := by
        congr 1; ext σ; exact Int.natAbs_prod _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin A.length), ∏ _i : Fin A.length, 2 ^ intTableMaxBits A := by
        refine Finset.sum_le_sum fun σ _ => Finset.prod_le_prod fun i _ => ?_
        exact (natAbs_tableMatrix_lt_two_pow A (σ i) i).le
    _ = A.length.factorial * (2 ^ intTableMaxBits A) ^ A.length := by
        simp [Fintype.card_perm]

/-- Tight power-of-two upper bound `|IntPermanent A| < 2 ^ (m * (m + B) + 1)`. -/
theorem natAbs_intPermanent_lt_two_pow (A : List (List ℤ)) :
    (IntPermanent A).natAbs < 2 ^ (A.length * (A.length + intTableMaxBits A) + 1) := by
  calc (IntPermanent A).natAbs
      ≤ A.length.factorial * (2 ^ intTableMaxBits A) ^ A.length :=
        natAbs_intPermanent_le_factorial_mul_pow A
    _ ≤ A.length ^ A.length * (2 ^ intTableMaxBits A) ^ A.length :=
        Nat.mul_le_mul_right _ (Nat.factorial_le_pow _)
    _ ≤ (2 ^ A.length) ^ A.length * (2 ^ intTableMaxBits A) ^ A.length :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
    _ = 2 ^ (A.length * A.length) * 2 ^ (intTableMaxBits A * A.length) := by
        rw [← pow_mul, ← pow_mul]
    _ = 2 ^ (A.length * (A.length + intTableMaxBits A)) := by
        rw [← pow_add]; ring_nf
    _ < 2 ^ (A.length * (A.length + intTableMaxBits A) + 1) :=
        Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)

/-- Signed-centered recovery from `ZMod (2 * half)` is exact whenever `z.natAbs < half`. -/
theorem recoverSignedCentered_zmod_val {half : ℕ} {z : ℤ} (hz : z.natAbs < half) :
    recoverSignedCentered half ((z : ZMod (2 * half)).val) = z := by
  have hpos : 0 < half := by omega
  have : NeZero (2 * half) := ⟨by omega⟩
  have hval : ((z : ZMod (2 * half)).val : ℤ) = z % ((2 * half : ℕ) : ℤ) := ZMod.val_intCast z
  have hmod_neg (hz_neg : z < 0) : z % ((2 * half : ℕ) : ℤ) = z + ((2 * half : ℕ) : ℤ) := by
    have hlt : 0 ≤ z + ((2 * half : ℕ) : ℤ) := by omega
    have hlt2 : z + ((2 * half : ℕ) : ℤ) < ((2 * half : ℕ) : ℤ) := by omega
    rw [← Int.add_emod_right z ((2 * half : ℕ) : ℤ), Int.emod_eq_of_lt hlt hlt2]
  dsimp only [recoverSignedCentered]
  split_ifs with hr
  · have hz_nonneg : 0 ≤ z := by
      by_contra hneg
      have hmod := hmod_neg (not_le.mp hneg)
      omega
    have hlt : z < ((2 * half : ℕ) : ℤ) := by omega
    rw [Int.emod_eq_of_lt hz_nonneg hlt] at hval
    exact hval
  · have hz_neg : z < 0 := by
      by_contra hnonneg
      have hlt : z < ((2 * half : ℕ) : ℤ) := by omega
      rw [Int.emod_eq_of_lt (not_lt.mp hnonneg) hlt] at hval
      omega
    have hmod := hmod_neg hz_neg
    omega

/-! ### Evaluating a permanent circuit on an integer table -/

/-- The integer point of an `m × m` integer table `A` in row-major order. -/
private def intTablePoint (A : List (List ℤ)) (p : Fin (A.length * A.length)) : ℤ :=
  tableMatrix A (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2

private theorem eval_intTablePoint_permanent (A : List (List ℤ)) :
    MvPolynomial.eval (intTablePoint A) (genericMatrix ℤ A.length).permanent =
      IntPermanent A := by
  rw [RingHom.map_permanent, IntPermanent]
  congr 1
  ext i j
  simp [genericMatrix, intTablePoint]

/-- The entries of an integer table `A` reduced modulo `intTableModulus A`, in row-major order. -/
def intTableInputs (A : List (List ℤ)) : List ℕ :=
  (List.range (A.length * A.length)).map fun p =>
    (((A.getD (p / A.length) []).getD (p % A.length) 0) % (intTableModulus A : ℤ)).toNat

private theorem intTableInputs_eq_ofFn (A : List (List ℤ)) :
    intTableInputs A =
      List.ofFn fun p => ((intTablePoint A p : ℤ) : ZMod (intTableModulus A)).val := by
  have : NeZero (intTableModulus A) := ⟨Nat.ne_of_gt (Nat.two_pow_pos _)⟩
  refine List.ext_getElem (by simp [intTableInputs]) fun p h₁ _ => ?_
  have hp : p < A.length * A.length := by simpa [intTableInputs] using h₁
  have hdiv : p / A.length < A.length := Nat.div_lt_of_lt_mul hp
  have hval (z : ℤ) :
      ((z : ZMod (intTableModulus A)).val) = (z % (intTableModulus A : ℤ)).toNat := by
    have h := ZMod.val_intCast (n := intTableModulus A) z
    omega
  simp only [intTableInputs, List.getElem_map, List.getElem_range, List.getElem_ofFn,
    intTablePoint, tableMatrix_apply, finProdFinEquiv_symm_apply, Fin.coe_divNat, Fin.coe_modNat,
    Fin.getElem_fin, hval]
  rw [List.getD_eq_getElem _ _ hdiv]

private theorem intModularOutputs_intTableInputs (A : List (List ℤ))
    {C : Circuit (arithSignature ℤ) (A.length * A.length) 1}
    (hC : C.polynomial 0 = (genericMatrix ℤ A.length).permanent) :
    intModularOutputs (intTableModulus A) (intTableInputs A) C.code =
      [((IntPermanent A : ZMod (intTableModulus A)).val)] := by
  have : NeZero (intTableModulus A) := ⟨Nat.ne_of_gt (Nat.two_pow_pos _)⟩
  rw [intTableInputs_eq_ofFn A, intModularOutputs_code, List.ofFn_succ, List.ofFn_zero,
    ← Circuit.eval_polynomial, hC, eval_intTablePoint_permanent]

/-- Integer permanent recovered from candidate `A.length` via `intModularOutputs` modulo
`intTableModulus A` and signed-centered recovery. -/
def intChainVal (A : List (List ℤ))
    (codes : List (List (ArithOp ℤ × List ℕ) × List ℕ)) : ℤ :=
  recoverSignedCentered (2 ^ (A.length * (A.length + intTableMaxBits A) + 1))
    ((intModularOutputs (intTableModulus A) (intTableInputs A)
      (codes.getD A.length ([], []))).headD 0)

/-- Bit `i` of `delimCode encIntBin (intChainVal A codes)` recovered from candidate `A.length`. -/
def intChainBit (x : List (List ℤ) × ℕ)
    (codes : List (List (ArithOp ℤ × List ℕ) × List ℕ)) : Bool :=
  (delimCode encIntBin (intChainVal x.1 codes)).testBit x.2

private theorem intChainVal_eq_intPermanent (A : List (List ℤ))
    {codes : List (List (ArithOp ℤ × List ℕ) × List ℕ)}
    {C : Circuit (arithSignature ℤ) (A.length * A.length) 1}
    (hC : chainCircuit codes A.length = some C)
    (hpoly : C.polynomial 0 = (genericMatrix ℤ A.length).permanent) :
    intChainVal A codes = IntPermanent A := by
  have hmod : intTableModulus A =
      2 * 2 ^ (A.length * (A.length + intTableMaxBits A) + 1) := by
    simp only [intTableModulus, intTableModulusExp, pow_succ']
  rw [intChainVal, ← code_of_chainCircuit_eq_some hC,
    intModularOutputs_intTableInputs A hpoly, List.headD_cons, hmod]
  exact recoverSignedCentered_zmod_val (natAbs_intPermanent_lt_two_pow A)

private theorem intChainBit_eq_testBit (x : List (List ℤ) × ℕ)
    {codes : List (List (ArithOp ℤ × List ℕ) × List ℕ)}
    {C : Circuit (arithSignature ℤ) (x.1.length * x.1.length) 1}
    (hC : chainCircuit codes x.1.length = some C)
    (hpoly : C.polynomial 0 = (genericMatrix ℤ x.1.length).permanent) :
    intChainBit x codes = (delimCode encIntBin (IntPermanent x.1)).testBit x.2 := by
  rw [intChainBit, intChainVal_eq_intPermanent x.1 hC hpoly]

/-! ### Polynomial-time evaluation -/

section Checks

open ComputableInPolyTime

private theorem computableInPolyTime_rowMaxBits :
    ComputableInPolyTime
      (fun p : ℕ × List ℤ => p.2.foldl (fun b z => max b z.natAbs.size) p.1)
      (encProd encUnary (encList encIntBin)) encUnary := by
  have hstep : ComputableInPolyTime (fun p : ℕ × ℤ => max p.1 p.2.natAbs.size)
      (encProd encUnary encIntBin) encUnary := by
    have _ := intBin_natAbs
    have _ := binary_size
    have _ := unary_max
    polytime
  refine foldl_inv (snd encUnary (encList encIntBin)) (fst encUnary (encList encIntBin)) hstep
    (fun p acc => acc ≤ p.1 + (encList encIntBin p.2).length) (fun _ => Nat.le_add_right _ _)
    (fun p acc z hz hacc => max_le hacc ?_)
    ((encoding_length (encProd encUnary (encList encIntBin))).polyBounded_length)
    fun p acc hacc => ?_
  · have hmem : (encIntBin z).length ≤ (p.2.map fun w => (encIntBin w).length).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem hz)
    have hsum : (p.2.map fun w => (encIntBin w).length).sum ≤ (encList encIntBin p.2).length :=
      sum_length_le_length_encList encIntBin p.2
    have hlt : z.natAbs.size ≤ (encIntBin z).length := by
      rw [length_encIntBin]; exact Nat.le_succ _
    exact (hlt.trans (hmem.trans hsum)).trans (Nat.le_add_left _ _)
  · enc_len

/-- The maximum entry bit length `intTableMaxBits A` is computable in polynomial time in unary. -/
theorem computableInPolyTime_intTableMaxBits :
    ComputableInPolyTime intTableMaxBits encIntTable encUnary := by
  refine foldl_inv (of_eq (f := fun A : List (List ℤ) => A) fun _ => rfl) (const 0)
    computableInPolyTime_rowMaxBits (fun A acc => acc ≤ (encIntTable A).length)
    (fun _ => Nat.zero_le _) (fun A acc row hrow hacc => foldl_max_le hacc fun z hz => ?_)
    ((encoding_length encIntTable).polyBounded_length)
    fun A acc hacc => by enc_len
  have h1 : z.natAbs.size ≤ (encList encIntBin row).length := by
    have hmem : (encIntBin z).length ≤ (row.map fun w => (encIntBin w).length).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem hz)
    have hlt : z.natAbs.size ≤ (encIntBin z).length := by
      rw [length_encIntBin]; exact Nat.le_succ _
    exact hlt.trans (hmem.trans (sum_length_le_length_encList encIntBin row))
  have h2 : (encList encIntBin row).length ≤ (encIntTable A).length := by
    have hmem : (encList encIntBin row).length ≤
        (A.map fun r => (encList encIntBin r).length).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem hrow)
    exact hmem.trans (sum_length_le_length_encList (encList encIntBin) A)
  exact h1.trans h2

private theorem computableInPolyTime_recoverSignedCentered :
    ComputableInPolyTime (fun p : ℕ × ℕ => recoverSignedCentered p.1 p.2)
      (encProd encNat encNat) encIntBin := by
  have _ : ComputableInPolyTime (fun n : ℕ => (n : ℤ)) encNat encIntBin := intBin_natCast
  have _ : ComputableInPolyTime (fun p : ℕ × ℕ => (p.2 : ℤ) - ((2 * p.1 : ℕ) : ℤ))
      (encProd encNat encNat) encIntBin := by
    have _ := intBin_natCast
    polytime
  have _ : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.2 < p.1))
      (encProd encNat encNat) encBool := by polytime
  polytime [recoverSignedCentered]

attribute [local fun_prop] binary_mod' binary_div' in
private theorem computableInPolyTime_intChainBit {γ : Type} {encIn : γ ↪ List Bool}
    {x : γ → List (List ℤ) × ℕ} {codes : γ → List (List (ArithOp ℤ × List ℕ) × List ℕ)}
    (hx : ComputableInPolyTime x encIn (encProd encIntTable encNat))
    (hcodes : ComputableInPolyTime codes encIn (encList encIntArithCode)) :
    ComputableInPolyTime (fun a => intChainBit (x a) (codes a)) encIn encBool := by
  have hm : ComputableInPolyTime (fun a => (x a).1.length) encIn encUnary := by polytime
  have hmax : ComputableInPolyTime (fun a => intTableMaxBits (x a).1) encIn encUnary :=
    computableInPolyTime_intTableMaxBits.comp (by polytime)
  have hhalfU : ComputableInPolyTime
      (fun a => (x a).1.length * ((x a).1.length + intTableMaxBits (x a).1) + 1) encIn encUnary :=
    unary_add' (unary_mul' hm (unary_add' hm hmax)) (const 1)
  have hexpU : ComputableInPolyTime (fun a => intTableModulusExp (x a).1) encIn encUnary :=
    unary_add' (unary_mul' hm (unary_add' hm hmax)) (const 2)
  have hhalf : ComputableInPolyTime
      (fun a => 2 ^ ((x a).1.length * ((x a).1.length + intTableMaxBits (x a).1) + 1))
      encIn encNat :=
    binary_two_pow.comp hhalfU
  have hmod : ComputableInPolyTime (fun a => intTableModulus (x a).1) encIn encNat :=
    binary_two_pow.comp hexpU
  have hentry : ComputableInPolyTime
      (fun p : γ × ℕ =>
        (((x p.1).1.getD (p.2 / (x p.1).1.length) []).getD
          (p.2 % (x p.1).1.length) 0 % (intTableModulus (x p.1).1 : ℤ)).toNat)
      (encProd encIn encUnary) encNat := by
    have hrow : ComputableInPolyTime (fun p : γ × ℕ => (x p.1).1.getD (p.2 / (x p.1).1.length) [])
        (encProd encIn encUnary) (encList encIntBin) :=
      listGetD_binary (encA := encList encIntBin) (encL := encIntTable)
        (d := ([] : List ℤ)) (by polytime) (by polytime)
    have hval : ComputableInPolyTime
        (fun p : γ × ℕ => ((x p.1).1.getD (p.2 / (x p.1).1.length) []).getD
          (p.2 % (x p.1).1.length) 0) (encProd encIn encUnary) encIntBin :=
      listGetD_binary (encA := encIntBin) (encL := encList encIntBin) (d := (0 : ℤ))
        hrow (by polytime)
    exact intBin_emodNat' hval (hmod.comp (fst encIn encUnary))
  have hinputs : ComputableInPolyTime (fun a => intTableInputs (x a).1) encIn (encList encNat) :=
    listTabulate (unary_mul' hm hm) hentry
  have hout := computableInPolyTime_intModularOutputs.comp
    (hmod.prod (hinputs.prod (listGetDWithInput hcodes hm ([], []))))
  have hrec := computableInPolyTime_recoverSignedCentered.comp
    (hhalf.prod (listHeadDWithInput hout (const 0)))
  have hdelim := (computableInPolyTime_delimCode encIntBin).comp hrec
  exact binary_testBit_binary hdelim (by polytime)

end Checks

/-! ### Internal boundary checks -/

private example :
    let A : List (List ℤ) := [[-3, 2], [5, -1]]
    intTableMaxBits A = 3 ∧ intTableModulusExp A = 12 ∧ intTableModulus A = 4096 ∧
      IntPermanent A = 13 ∧ recoverSignedCentered 2048 4091 = -5 := by
  decide

/-! ### Integer-matrix permanent verification and oracle collapse -/

section Verification

open ComputableInPolyTime

private def decoderIntTable : Decoder encIntTable :=
  Decoder.list (Decoder.list Decoder.intBin)

private theorem length_le_encIntTable (A : List (List ℤ)) :
    A.length ≤ (encIntTable A).length :=
  length_le_length_encList (encList encIntBin) A

/-- **Integer-matrix permanent verification, `NP` side.** If `IntPIT ∈ NP` and the generic
permanent has integer circuits of polynomial bit size, then the length-delimited signed bit graph
of `IntPermanent` lies in `NP`. -/
theorem bitGraph_intPermanent_mem_NP (hPIT : IntPIT ∈ NP (encIntArithCircuit 1))
    (hperm : (permFamily ℤ).HasPolyBitSizeIntCircuits) :
    bitGraph encIntTable (fun A => delimCode encIntBin (IntPermanent A)) ∈ NP encBits :=
  bitGraph_mem_NP_of_laplaceChain decoderIntTable (by polytime) length_le_encIntTable
    (computableInPolyTime_intChainBit (by polytime) (by polytime))
    (fun _ _ _ => intChainBit_eq_testBit _) hPIT hperm

/-- **Integer-matrix permanent verification, `coNP` side.** Under the same hypotheses, the
length-delimited signed bit graph of `IntPermanent` lies in `coNP`. -/
theorem bitGraph_intPermanent_mem_coNP (hPIT : IntPIT ∈ NP (encIntArithCircuit 1))
    (hperm : (permFamily ℤ).HasPolyBitSizeIntCircuits) :
    bitGraph encIntTable (fun A => delimCode encIntBin (IntPermanent A)) ∈ coNP encBits :=
  bitGraph_mem_coNP_of_laplaceChain decoderIntTable (by polytime) length_le_encIntTable
    (computableInPolyTime_intChainBit (by polytime) (by polytime))
    (fun _ _ _ => intChainBit_eq_testBit _) hPIT hperm

/-- **Oracle collapse for the integer-matrix permanent (polynomial regime).** Under `IntPIT ∈ NP`
and polynomial bit-size integer circuits for the permanent, every language in `P` with access to the
length-delimited bit graph of `IntPermanent` lies in `NP ∩ coNP` [Arora and Barak, Lemma
16.25][AroraBarak09]. -/
theorem PWithOracle_bitGraph_intPermanent_subset (hPIT : IntPIT ∈ NP (encIntArithCircuit 1))
    (hperm : (permFamily ℤ).HasPolyBitSizeIntCircuits) {α : Type} (enc : α ↪ List Bool) :
    PWithOracle (bitGraph encIntTable (fun A => delimCode encIntBin (IntPermanent A))) enc ⊆
      NP enc ∩ coNP enc :=
  PWithOracle_subset_NP_inter_coNP (bitGraph_intPermanent_mem_NP hPIT hperm)
    (bitGraph_intPermanent_mem_coNP hPIT hperm)

/-- **Functional Turing reduction to `IntPermanent`.** Any language with a polynomial-time
functional Turing reduction (`EncTuringReducible`) to `IntPermanent` lies in `NP ∩ coNP` under
`IntPIT ∈ NP` and polynomial bit-size integer circuits for the permanent. -/
theorem mem_NP_inter_coNP_of_encTuringReducible_intPermanent
    (hPIT : IntPIT ∈ NP (encIntArithCircuit 1))
    (hperm : (permFamily ℤ).HasPolyBitSizeIntCircuits)
    {α : Type} {enc : α ↪ List Bool} {L : Set α} [DecidablePred (· ∈ L)]
    (hL : EncTuringReducible enc encIntTable encBool encIntBin
      (fun a => decide (a ∈ L)) IntPermanent) :
    L ∈ NP enc ∩ coNP enc := by
  classical
  obtain ⟨f, hf, hfeq⟩ :=
    hL.exists_computableInPolyTimeWithOracle (answersBits_bitGraph encIntTable _)
  refine PWithOracle_bitGraph_intPermanent_subset hPIT hperm enc ⟨f, hf, fun a => ?_⟩
  rw [congrFun hfeq a, decide_eq_true_eq]

/-! ### Subexponential verification regimes -/

/-- **Integer-matrix permanent verification, subexponential `IntPIT` regime (positive side).** -/
theorem bitGraph_intPermanent_mem_NSUBEXP_of_IntPIT_mem_NSUBEXP
    (hPIT : IntPIT ∈ NSUBEXP (encIntArithCircuit 1))
    (hperm : (permFamily ℤ).HasPolyBitSizeIntCircuits) :
    bitGraph encIntTable (fun A => delimCode encIntBin (IntPermanent A)) ∈ NSUBEXP encBits :=
  bitGraph_mem_NSUBEXP_of_laplaceChain_IntPIT_mem_NSUBEXP decoderIntTable (by polytime)
    length_le_encIntTable (computableInPolyTime_intChainBit (by polytime) (by polytime))
    (fun _ _ _ => intChainBit_eq_testBit _) hPIT hperm

/-- **Integer-matrix permanent verification, subexponential `IntPIT` regime (complement side).** -/
theorem compl_bitGraph_intPermanent_mem_NSUBEXP_of_IntPIT_mem_NSUBEXP
    (hPIT : IntPIT ∈ NSUBEXP (encIntArithCircuit 1))
    (hperm : (permFamily ℤ).HasPolyBitSizeIntCircuits) :
    (bitGraph encIntTable (fun A => delimCode encIntBin (IntPermanent A)))ᶜ ∈ NSUBEXP encBits :=
  compl_bitGraph_mem_NSUBEXP_of_laplaceChain_IntPIT_mem_NSUBEXP decoderIntTable (by polytime)
    length_le_encIntTable (computableInPolyTime_intChainBit (by polytime) (by polytime))
    (fun _ _ _ => intChainBit_eq_testBit _) hPIT hperm

/-- **Integer-matrix permanent verification, subexponential-circuit regime (positive side).** -/
theorem bitGraph_intPermanent_mem_NSUBEXP_of_hasSubexpBitSizeIntCircuits
    (hPIT : IntPIT ∈ NP (encIntArithCircuit 1))
    (hperm : (permFamily ℤ).HasSubexpBitSizeIntCircuits) :
    bitGraph encIntTable (fun A => delimCode encIntBin (IntPermanent A)) ∈ NSUBEXP encBits :=
  bitGraph_mem_NSUBEXP_of_laplaceChain_hasSubexp decoderIntTable (by polytime)
    length_le_encIntTable (computableInPolyTime_intChainBit (by polytime) (by polytime))
    (fun _ _ _ => intChainBit_eq_testBit _) hPIT hperm

/-- **Integer-matrix permanent verification, subexponential-circuit regime (complement side).** -/
theorem compl_bitGraph_intPermanent_mem_NSUBEXP_of_hasSubexpBitSizeIntCircuits
    (hPIT : IntPIT ∈ NP (encIntArithCircuit 1))
    (hperm : (permFamily ℤ).HasSubexpBitSizeIntCircuits) :
    (bitGraph encIntTable (fun A => delimCode encIntBin (IntPermanent A)))ᶜ ∈ NSUBEXP encBits :=
  compl_bitGraph_mem_NSUBEXP_of_laplaceChain_hasSubexp decoderIntTable (by polytime)
    length_le_encIntTable (computableInPolyTime_intChainBit (by polytime) (by polytime))
    (fun _ _ _ => intChainBit_eq_testBit _) hPIT hperm

/-- **Subexponential oracle collapse for `IntPermanent` (subexponential `IntPIT` regime).** -/
theorem PWithOracle_bitGraph_intPermanent_subset_NSUBEXP_of_IntPIT_mem_NSUBEXP
    (hPIT : IntPIT ∈ NSUBEXP (encIntArithCircuit 1))
    (hperm : (permFamily ℤ).HasPolyBitSizeIntCircuits) {α : Type} (enc : α ↪ List Bool) :
    PWithOracle (bitGraph encIntTable (fun A => delimCode encIntBin (IntPermanent A))) enc ⊆
      NSUBEXP enc :=
  PWithOracle_subset_NSUBEXP
    (bitGraph_intPermanent_mem_NSUBEXP_of_IntPIT_mem_NSUBEXP hPIT hperm)
    (compl_bitGraph_intPermanent_mem_NSUBEXP_of_IntPIT_mem_NSUBEXP hPIT hperm)

/-- **Subexponential oracle collapse for `IntPermanent` (subexponential-circuit regime).** -/
theorem PWithOracle_bitGraph_intPermanent_subset_NSUBEXP_of_hasSubexpBitSizeIntCircuits
    (hPIT : IntPIT ∈ NP (encIntArithCircuit 1))
    (hperm : (permFamily ℤ).HasSubexpBitSizeIntCircuits) {α : Type} (enc : α ↪ List Bool) :
    PWithOracle (bitGraph encIntTable (fun A => delimCode encIntBin (IntPermanent A))) enc ⊆
      NSUBEXP enc :=
  PWithOracle_subset_NSUBEXP
    (bitGraph_intPermanent_mem_NSUBEXP_of_hasSubexpBitSizeIntCircuits hPIT hperm)
    (compl_bitGraph_intPermanent_mem_NSUBEXP_of_hasSubexpBitSizeIntCircuits hPIT hperm)

end Verification

end Cslib.Circuits.Arithmetic
