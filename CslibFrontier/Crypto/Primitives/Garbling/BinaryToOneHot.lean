/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Garbling.OneHot
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Pi
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.Nat.Bits
import Mathlib.Tactic.Abel
import Mathlib.Data.ZMod.Basic

/-!
# Garbled binary-to-one-hot conversion

The binary-to-one-hot conversion `bin-to-hot` of Heath [Heath2024] (§4, pp. 13–14; the
construction is in §4.1, p. 14). The lookup-table garbling scheme `logrow` of Heath, Kolesnikov
and Ng [HeathKolesnikovNg2024] uses one-hot garbling through the interface of its Figure 1
(p. 10). Wire labels live in an additive group `L` of characteristic two (over `GF(2)^λ`, addition
is XOR) with a Free-XOR global offset `Δ` [KolesnikovSchneider2008]: the label of bit `b` on a
wire with zero-label `X` is `X + bitOffset Δ b`. From one label on each of `n + 1` input wires
and `n` ciphertexts of one label each, the evaluator obtains Free-XOR labels of the one-hot vector
of its input, a vector of `2 ^ (n + 1)` bits.

One-hot garbling is due to Heath and Kolesnikov [HeathKolesnikov2021]. Their conversion (§4.1,
p. 10 of the ePrint full version) expands a GGM tree and sends two encrypted values per level and a
final correction, `2(n - 1) + 1` ciphertexts for `n` input bits. The single-ciphertext step used
here is Heath's, which [Heath2024], §4, notes halves that material to `(n - 1) κ` bits. With the
paper's `n` equal to `n + 1` here, this is the `(n - 1) κ` term of the `logrow` material size
([HeathKolesnikovNg2024], Theorem 1, p. 19, and the cost breakdown on p. 20). Figure 1 of
[HeathKolesnikovNg2024] instead states `(2n - 1) κ` bits for the one-hot interface, the count of
[HeathKolesnikov2021]; the gadget here matches Theorem 1, not Figure 1.

Positions of the one-hot vector over `t + 1` input bits are bit vectors `j : Fin (t + 1) → Bool`;
the position `Fin.snoc j c` of the next vector extends `j` by the next input bit `c`. Over one
input bit, the zero-labels are `X` at position `true` and `X + Δ` at position `false`, and the
evaluator holding the label `X + bitOffset Δ x₀` uses it at both positions; no ciphertext is
needed. A doubling step (`garbleStep`) hashes each zero-label `G j` to `y j`, keeps `G j + y j`
at position `Fin.snoc j false` and `y j` at `Fin.snoc j true`, and sends the ciphertext
`b + ∑ j, y j`, where `b` is the zero-label of the new input bit. The evaluator (`evalStep`)
knows the hot position `x` but not the zero-label at `x`. It recomputes `y j` at every other
position, and recovers `y x + bitOffset Δ c` from its label `b + bitOffset Δ c` of the new bit
and the ciphertext.

In the notation of [Heath2024], §4.1, a step scales the one-hot vector `h` of the bits so far by
the new bit (`scale₁`, which needs no material), joins the sum `s` of the scaled vector `h′` with
the new bit, and returns `(h′ + h) ⊔ h′`. Here `y j` is the zero-label of `h′` at position `j`,
the ciphertext is that one join, and `G j + y j` and `y j` are the zero-labels of the halves
`h′ + h` and `h′`. [Heath2024] recurses on `x[1..]` and joins `x[0]`; this file appends the new
bit last.

Hashes are a tweakable function `H : L → T → L`; step `t` hashes position `j` with tweak `tw t j`.
Correctness (`evaluate_garble`) holds for every `H`, `tw`, `Δ`, choice of zero-labels and
input. In `logrow` the evaluator's index is the input masked by the garbler's permutation bits,
which it reads from its labels; this file takes that index as given. Combined with the
truth-table product, the evaluator obtains Free-XOR labels of the row of any public table at its
index (`tableMul_evaluate_garble`). The per-instance CCR reduction step for obliviousness is in
`CslibFrontier.Crypto.Primitives.Garbling.BinaryToOneHotObliviousness`.

## Main definitions

* `Cslib.Crypto.Garbling.BinaryToOneHot.garbleStep`, `.evalStep`: one doubling step.
* `Cslib.Crypto.Garbling.BinaryToOneHot.garble`: zero-labels of the one-hot vector and the
  `n` ciphertexts, from the zero-labels of `n + 1` input wires.
* `Cslib.Crypto.Garbling.BinaryToOneHot.evaluate`: the evaluator.
* `Cslib.Crypto.Garbling.BinaryToOneHot.garbleImpl`,
  `Cslib.Crypto.Garbling.BinaryToOneHot.oneHotEvalImpl`: materialized `Vector`-backed compiler
  implementations of `garble` and `evaluate`.

## Main results

* `Cslib.Crypto.Garbling.BinaryToOneHot.evalStep_garbleStep`: one step preserves one-hot labels.
* `Cslib.Crypto.Garbling.BinaryToOneHot.evaluate_garble`: correctness.
* `Cslib.Crypto.Garbling.BinaryToOneHot.tableMul_evaluate_garble`: labels of a selected row.
* `Cslib.Crypto.Garbling.BinaryToOneHot.garble_eq_garbleImpl`,
  `Cslib.Crypto.Garbling.BinaryToOneHot.evaluate_eq_oneHotEvalImpl`: `@[csimp]` compiler
  replacements for `garble` and `evaluate`.

## References

* [D. Heath, *Efficient Arithmetic in Garbled Circuits*][Heath2024]
* [D. Heath, V. Kolesnikov, *One Hot Garbling*][HeathKolesnikov2021]
* [D. Heath, V. Kolesnikov, L. K. L. Ng, *Garbled Circuit Lookup Tables with Logarithmic Number
  of Ciphertexts*][HeathKolesnikovNg2024]
* [V. Kolesnikov, T. Schneider, *Improved Garbled Circuit: Free XOR Gates and
  Applications*][KolesnikovSchneider2008]
-/

@[expose] public section

namespace Cslib.Crypto.Garbling.BinaryToOneHot

variable {L T : Type} [AddCommGroup L]

/-- One doubling step of the garbler, from `t + 1` to `t + 2` input bits. `h j` hashes the
zero-label of position `j`, `b` is the zero-label of the new input bit and `G` the current
zero-labels. Returns the new zero-labels and the step's ciphertext `b + ∑ j, h j (G j)`. -/
def garbleStep {t : ℕ} (h : (Fin (t + 1) → Bool) → L → L) (b : L)
    (G : (Fin (t + 1) → Bool) → L) : ((Fin (t + 2) → Bool) → L) × L :=
  (fun j => if j (Fin.last _) then h (Fin.init j) (G (Fin.init j))
      else G (Fin.init j) + h (Fin.init j) (G (Fin.init j)),
    b + ∑ j, h j (G j))

/-- One doubling step of the evaluator, who knows the hot position `x`, holds the label `a` of the
new input bit and the current labels `E`, and receives the ciphertext `ct`. It hashes every label
but the one at `x`, and recovers the hash at `x`, masked by the new bit, from `a` and `ct`. -/
def evalStep {t : ℕ} (h : (Fin (t + 1) → Bool) → L → L) (x : Fin (t + 1) → Bool) (a ct : L)
    (E : (Fin (t + 1) → Bool) → L) : (Fin (t + 2) → Bool) → L :=
  let y : (Fin (t + 1) → Bool) → L := fun j =>
    if j = x then a + ct + ∑ i ∈ Finset.univ.erase x, h i (E i) else h j (E j)
  fun j => if j (Fin.last _) then y (Fin.init j) else E (Fin.init j) + y (Fin.init j)

/-- The hash of doubling step `t`: position `j` is hashed with tweak `tw t j`. -/
def hashAt (H : L → T → L) (tw : (t : ℕ) → (Fin (t + 1) → Bool) → T) (t : ℕ) :
    (Fin (t + 1) → Bool) → L → L :=
  fun j g => H g (tw t j)

/-- The garbler with global offset `Δ`, from the zero-labels `X` of `n + 1` input wires: the
zero-labels of the one-hot vector and one ciphertext for each of the `n` doubling steps. -/
def garble (H : L → T → L) (tw : (t : ℕ) → (Fin (t + 1) → Bool) → T) (Δ : L) :
    (n : ℕ) → (Fin (n + 1) → L) → ((Fin (n + 1) → Bool) → L) × (Fin n → L)
  | 0, X => (fun j => if j 0 then X 0 else X 0 + Δ, Fin.elim0)
  | n + 1, X =>
    let prev := garble H tw Δ n (Fin.init X)
    let step := garbleStep (hashAt H tw n) (X (Fin.last (n + 1))) prev.1
    (step.1, Fin.snoc prev.2 step.2)

/-- The evaluator, from the index `x`, one label `A` on each input wire and the ciphertexts `ct`:
its labels of the one-hot vector. -/
def evaluate (H : L → T → L) (tw : (t : ℕ) → (Fin (t + 1) → Bool) → T) :
    (n : ℕ) → (Fin (n + 1) → Bool) → (Fin (n + 1) → L) → (Fin n → L) →
      (Fin (n + 1) → Bool) → L
  | 0, _, A, _ => fun _ => A 0
  | n + 1, x, A, ct =>
    evalStep (hashAt H tw n) (Fin.init x) (A (Fin.last (n + 1))) (ct (Fin.last n))
      (evaluate H tw n (Fin.init x) (Fin.init A) (Fin.init ct))

variable [Module (ZMod 2) L]

/-- **One doubling step is correct**: if the evaluator holds the labels of the one-hot vector of
`x` with zero-labels `G` and the label of bit `c` of the new input wire, it obtains the labels of
the one-hot vector of `Fin.snoc x c` with the new zero-labels. -/
theorem evalStep_garbleStep {t : ℕ} (h : (Fin (t + 1) → Bool) → L → L) (Δ b : L)
    (G : (Fin (t + 1) → Bool) → L) (x : Fin (t + 1) → Bool) (c : Bool) :
    evalStep h x (b + bitOffset Δ c) (garbleStep h b G).2
        (fun j => G j + bitOffset Δ (oneHot x j)) =
      fun j => (garbleStep h b G).1 j + bitOffset Δ (oneHot (Fin.snoc x c) j) := by
  have hE : ∀ i, i ≠ x → G i + bitOffset Δ (oneHot x i) = G i := fun i hi => by
    rw [oneHot_of_ne hi, bitOffset_false, add_zero]
  have hrest : ∑ i ∈ Finset.univ.erase x, h i (G i + bitOffset Δ (oneHot x i)) =
      ∑ i ∈ Finset.univ.erase x, h i (G i) :=
    Finset.sum_congr rfl fun i hi => by rw [hE i (Finset.ne_of_mem_erase hi)]
  -- The evaluator's masked hash at the hot position.
  have hyx : b + bitOffset Δ c + (b + ∑ i, h i (G i)) +
      ∑ i ∈ Finset.univ.erase x, h i (G i + bitOffset Δ (oneHot x i)) =
      h x (G x) + bitOffset Δ c := by
    rw [hrest, ← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
    rw [show b + bitOffset Δ c + (b + (h x (G x) + ∑ i ∈ Finset.univ.erase x, h i (G i))) +
        ∑ i ∈ Finset.univ.erase x, h i (G i) =
        (b + b) + ((∑ i ∈ Finset.univ.erase x, h i (G i)) +
          ∑ i ∈ Finset.univ.erase x, h i (G i)) + (h x (G x) + bitOffset Δ c) by abel,
      ZModModule.add_self, ZModModule.add_self, zero_add, zero_add]
  funext j
  obtain ⟨j', c', rfl⟩ : ∃ (j' : Fin (t + 1) → Bool) (c' : Bool), Fin.snoc j' c' = j :=
    ⟨Fin.init j, j (Fin.last _), Fin.snoc_init_self j⟩
  have hoh : oneHot (Fin.snoc x c) (Fin.snoc j' c' : Fin (t + 2) → Bool) =
      (decide (j' = x) && decide (c' = c)) := by
    simp only [oneHot, Fin.snoc_injective2.eq_iff, Bool.decide_and]
  simp only [evalStep, garbleStep, Fin.init_snoc, Fin.snoc_last, hoh]
  by_cases hx : j' = x
  · subst hx
    simp only [ite_true, decide_true, Bool.true_and, oneHot_self, bitOffset_true]
    rw [hyx]
    cases c'
    · cases c
      · simp [bitOffset_true, bitOffset_false, add_comm, add_left_comm]
      · have hΔ : G j' + Δ + (h j' (G j') + Δ) = G j' + h j' (G j') + (Δ + Δ) := by abel
        simp [bitOffset_true, bitOffset_false, hΔ, ZModModule.add_self]
    · cases c <;> simp [bitOffset_true, bitOffset_false]
  · simp only [hx, ite_false, decide_false, Bool.false_and, bitOffset_false, add_zero, hE _ hx]

/-- **Correctness**: on the labels of its input bits and the garbled ciphertexts, the evaluator
obtains the labels of the one-hot vector of its input, for every hash, tweaks, offset and
zero-labels. -/
theorem evaluate_garble (H : L → T → L) (tw : (t : ℕ) → (Fin (t + 1) → Bool) → T) (Δ : L)
    (n : ℕ) (X : Fin (n + 1) → L) (x : Fin (n + 1) → Bool) :
    evaluate H tw n x (fun t => X t + bitOffset Δ (x t)) (garble H tw Δ n X).2 =
      fun j => (garble H tw Δ n X).1 j + bitOffset Δ (oneHot x j) := by
  induction n with
  | zero =>
    funext j
    have hj : oneHot x j = decide (j 0 = x 0) := decide_eq_decide.mpr
      ⟨fun h => congrFun h 0, fun h => funext fun i => by rw [Fin.fin_one_eq_zero i]; exact h⟩
    simp only [evaluate, garble, hj]
    clear hj
    cases j 0 <;> cases x 0 <;>
      simp only [Bool.false_eq_true, Bool.true_eq_false, ite_false, ite_true, decide_true,
        decide_false, bitOffset_true, bitOffset_false, add_zero, add_assoc, ZModModule.add_self]
  | succ n ih =>
    have hA : (Fin.init fun t => X t + bitOffset Δ (x t)) =
        fun t => Fin.init X t + bitOffset Δ (Fin.init x t) := rfl
    simp only [evaluate, garble, Fin.init_snoc, Fin.snoc_last, hA,
      ih (Fin.init X) (Fin.init x), evalStep_garbleStep, Fin.snoc_init_self]

/-- **Labels of a selected row.** With the labels the evaluator obtains, the product with any
public table `T` gives, at each output `u`, the label of bit `T x u` with zero-label
`tableMul T G u`, where `G` are the garbler's one-hot zero-labels. -/
theorem tableMul_evaluate_garble {κ : Type} (H : L → T → L)
    (tw : (t : ℕ) → (Fin (t + 1) → Bool) → T) (Δ : L) (n : ℕ) (X : Fin (n + 1) → L)
    (x : Fin (n + 1) → Bool) (Tab : (Fin (n + 1) → Bool) → κ → Bool) :
    tableMul Tab (evaluate H tw n x (fun t => X t + bitOffset Δ (x t)) (garble H tw Δ n X).2) =
      fun u => tableMul Tab (garble H tw Δ n X).1 u + bitOffset Δ (Tab x u) := by
  rw [evaluate_garble, tableMul_oneHotLabels]

end Cslib.Crypto.Garbling.BinaryToOneHot
end

public section

namespace Cslib.Crypto.Garbling.BinaryToOneHot

private def bitsToIdx {k : ℕ} (j : Fin k → Bool) : ℕ :=
  Fin.foldr k (fun i acc => Nat.bit (j i) acc) 0

private theorem bitsToIdx_eq_equivFin {k : ℕ} (j : Fin k → Bool) :
    bitsToIdx j = (BitString.equivFin k j).val := by
  rw [bitsToIdx, Fin.foldr_eq_finRange_foldr, ← List.foldr_map,
    show (List.finRange k).map j = List.ofFn j by simp [List.finRange, Function.comp_def],
    Nat.foldr_bit_ofFn, ← BitString.val_equivFin_eq_sum]

private theorem bitsToIdx_lt {k : ℕ} (j : Fin k → Bool) : bitsToIdx j < 2 ^ k :=
  bitsToIdx_eq_equivFin j ▸ (BitString.equivFin k j).isLt

private theorem testBit_bitsToIdx {k : ℕ} (j : Fin k → Bool) :
    (fun r : Fin k => (bitsToIdx j).testBit r.val) = j :=
  funext fun r => by rw [bitsToIdx_eq_equivFin, BitString.testBit_equivFin]

private theorem foldr_add_ofFn {L : Type} [AddCommGroup L] {N : ℕ} (f : Fin N → L) :
    (Vector.ofFn f).foldr (· + ·) 0 = ∑ i : Fin N, f i := by
  rw [← Vector.foldr_toList, Vector.toList_ofFn, ← List.sum_eq_foldr, List.sum_ofFn]

private def doubleVec {L : Type} [AddCommGroup L] {t : ℕ}
    (prev ys : Vector L (2 ^ (t + 1))) : Vector L (2 ^ (t + 2)) :=
  let lo := Vector.ofFn fun i : Fin (2 ^ (t + 1)) => prev[i.val] + ys[i.val]
  (lo ++ ys).cast (by rw [← Nat.mul_two, ← Nat.pow_succ])

private theorem getElem_doubleVec {L : Type} [AddCommGroup L] {t : ℕ}
    (prev ys : Vector L (2 ^ (t + 1))) (j : Fin (t + 2) → Bool) :
    (doubleVec prev ys)[bitsToIdx j]'(bitsToIdx_lt j) =
      if j (Fin.last (t + 1)) then ys[bitsToIdx (Fin.init j)]'(bitsToIdx_lt _)
      else prev[bitsToIdx (Fin.init j)]'(bitsToIdx_lt _) +
        ys[bitsToIdx (Fin.init j)]'(bitsToIdx_lt _) := by
  have hlt := bitsToIdx_lt (Fin.init j)
  have hbits := BitString.val_equivFin_succ j
  simp only [← bitsToIdx_eq_equivFin] at hbits
  cases hlast : j (Fin.last (t + 1)) <;>
    simp [doubleVec, hlast, hbits, Vector.getElem_append_left, Vector.getElem_append_right, hlt]

private def garbleStepVec {L : Type} [AddCommGroup L] {t : ℕ}
    (h : (Fin (t + 1) → Bool) → L → L) (b : L) (prev : Vector L (2 ^ (t + 1))) :
    Vector L (2 ^ (t + 2)) × L :=
  let ys := Vector.ofFn fun i : Fin (2 ^ (t + 1)) =>
    h (fun r => i.val.testBit r.val) prev[i.val]
  (doubleVec prev ys, b + ys.foldr (· + ·) 0)

private theorem garbleStepVec_spec {L : Type} [AddCommGroup L] {t : ℕ}
    (h : (Fin (t + 1) → Bool) → L → L) (b : L) (G : (Fin (t + 1) → Bool) → L)
    (prev : Vector L (2 ^ (t + 1)))
    (hprev : ∀ j : Fin (t + 1) → Bool, prev[bitsToIdx j]'(bitsToIdx_lt j) = G j) :
    let res := garbleStepVec h b prev
    (∀ j : Fin (t + 2) → Bool, res.1[bitsToIdx j]'(bitsToIdx_lt j) = (garbleStep h b G).1 j) ∧
    res.2 = (garbleStep h b G).2 := by
  dsimp only [garbleStepVec]
  refine ⟨fun j => ?_, ?_⟩
  · simp only [getElem_doubleVec, Vector.getElem_ofFn, testBit_bitsToIdx, hprev, garbleStep]
  · rw [foldr_add_ofFn, garbleStep, ← Fintype.sum_equiv (BitString.equivFin (t + 1))
      (fun j => h j (G j)) _ fun j => by
        simp only [← bitsToIdx_eq_equivFin, testBit_bitsToIdx, hprev]]

private def evalStepVec {L : Type} [AddCommGroup L] {t : ℕ}
    (h : (Fin (t + 1) → Bool) → L → L) (xIdx : Fin (2 ^ (t + 1))) (a ct : L)
    (prev : Vector L (2 ^ (t + 1))) : Vector L (2 ^ (t + 2)) :=
  let ys0 := Vector.ofFn fun i : Fin (2 ^ (t + 1)) =>
    if i.val = xIdx.val then 0 else h (fun r => i.val.testBit r.val) prev[i.val]
  doubleVec prev (ys0.set xIdx.val (a + ct + ys0.foldr (· + ·) 0) xIdx.isLt)

private theorem evalStepVec_spec {L : Type} [AddCommGroup L] {t : ℕ}
    (h : (Fin (t + 1) → Bool) → L → L) (x : Fin (t + 1) → Bool) (a ct : L)
    (E : (Fin (t + 1) → Bool) → L) (prev : Vector L (2 ^ (t + 1)))
    (xIdx : Fin (2 ^ (t + 1))) (hxIdx : xIdx.val = bitsToIdx x)
    (hprev : ∀ j : Fin (t + 1) → Bool, prev[bitsToIdx j]'(bitsToIdx_lt j) = E j)
    (j : Fin (t + 2) → Bool) :
    (evalStepVec h xIdx a ct prev)[bitsToIdx j]'(bitsToIdx_lt j) = evalStep h x a ct E j := by
  dsimp only [evalStepVec, evalStep]
  set f : Fin (2 ^ (t + 1)) → L := fun i =>
    if i.val = xIdx.val then 0 else h (fun r => i.val.testBit r.val) prev[i.val]
  have hiff (i : Fin (t + 1) → Bool) : bitsToIdx i = xIdx.val ↔ i = x := by
    rw [hxIdx, bitsToIdx_eq_equivFin, bitsToIdx_eq_equivFin, Fin.val_inj,
      (BitString.equivFin (t + 1)).injective.eq_iff]
  have hsum : ∑ i : Fin (2 ^ (t + 1)), f i = ∑ i ∈ Finset.univ.erase x, h i (E i) := by
    rw [← Fintype.sum_equiv (BitString.equivFin (t + 1))
        (fun i => if i = x then (0 : L) else h i (E i)) f fun i => by
        simp only [f, ← bitsToIdx_eq_equivFin, hiff i, testBit_bitsToIdx, hprev i],
      ← Finset.add_sum_erase _ _ (Finset.mem_univ x), ite_eq_left rfl, zero_add]
    exact Finset.sum_congr rfl fun i hi => ite_eq_right (Finset.ne_of_mem_erase hi)
  rw [getElem_doubleVec, hprev (Fin.init j)]
  by_cases hjeq : Fin.init j = x
  · simp only [hjeq, ↓reduceIte, ← hxIdx, Vector.getElem_set_self, foldr_add_ofFn, hsum]
  · have hne : xIdx.val ≠ bitsToIdx (Fin.init j) := fun h' => hjeq ((hiff _).mp h'.symm)
    simp only [Vector.getElem_set_ne (hi := xIdx.isLt) (hj := bitsToIdx_lt _) hne,
      Vector.getElem_ofFn, f, ite_eq_right hjeq, ite_eq_right hne.symm, testBit_bitsToIdx, hprev]

private def garbleLoop {L T : Type} [AddCommGroup L]
    (H : L → T → L) (tw : (t : ℕ) → (Fin (t + 1) → Bool) → T) (Δ : L)
    {n : ℕ} (X : Fin (n + 1) → L) :
    (t : ℕ) → t ≤ n → Vector L (2 ^ (t + 1)) × Vector L t
  | 0, _ =>
    let x0 := X ⟨0, Nat.zero_lt_succ n⟩
    (⟨#[x0 + Δ, x0], rfl⟩, ⟨Array.emptyWithCapacity n, rfl⟩)
  | t + 1, ht =>
    let (prevG, prevCts) := garbleLoop H tw Δ X t (by omega)
    let (nextG, ct) := garbleStepVec (hashAt H tw t) (X ⟨t + 1, by omega⟩) prevG
    (nextG, prevCts.push ct)

private theorem garbleLoop_spec {L T : Type} [AddCommGroup L]
    (H : L → T → L) (tw : (t : ℕ) → (Fin (t + 1) → Bool) → T) (Δ : L)
    {n : ℕ} (X : Fin (n + 1) → L) :
    ∀ (t : ℕ) (ht : t ≤ n),
      let res := garbleLoop H tw Δ X t ht
      let orig := garble H tw Δ t (fun i : Fin (t + 1) => X ⟨i.val, by omega⟩)
      (∀ j : Fin (t + 1) → Bool, res.1[bitsToIdx j]'(bitsToIdx_lt j) = orig.1 j) ∧
      (∀ i : Fin t, res.2[i.val] = orig.2 i)
  | 0, _ =>
    ⟨fun j => by
        cases hj : j 0 <;> simp [garbleLoop, garble, bitsToIdx, Fin.foldr_succ, Nat.bit, hj],
      fun i => i.elim0⟩
  | t + 1, ht =>
    let ⟨ihG, ihCts⟩ := garbleLoop_spec H tw Δ X t (by omega)
    let ⟨hG, hCt⟩ := garbleStepVec_spec (hashAt H tw t) (X ⟨t + 1, by omega⟩) _ _ ihG
    ⟨hG, Fin.lastCases (by
        simp only [garbleLoop, garble, Fin.val_last, Vector.getElem_push_eq, Fin.snoc_last]
        exact hCt)
      fun i' => by
        simp only [garbleLoop, garble, Fin.val_castSucc, Vector.getElem_push_lt i'.isLt,
          Fin.snoc_castSucc]
        exact ihCts i'⟩

private def evalLoop {L T : Type} [AddCommGroup L]
    (H : L → T → L) (tw : (t : ℕ) → (Fin (t + 1) → Bool) → T)
    {n : ℕ} (x : Fin (n + 1) → Bool) (A : Fin (n + 1) → L) (ct : Fin n → L) :
    (t : ℕ) → t ≤ n → Vector L (2 ^ (t + 1)) × Fin (2 ^ (t + 1))
  | 0, _ =>
    let a0 := A ⟨0, Nat.zero_lt_succ n⟩
    let x0 : Fin 2 := if x ⟨0, Nat.zero_lt_succ n⟩ then ⟨1, by decide⟩ else ⟨0, by decide⟩
    (⟨#[a0, a0], rfl⟩, x0)
  | t + 1, ht =>
    let (prevE, prevX) := evalLoop H tw x A ct t (by omega)
    let nextE := evalStepVec (hashAt H tw t) prevX (A ⟨t + 1, by omega⟩) (ct ⟨t, by omega⟩) prevE
    let nextX : Fin (2 ^ (t + 2)) :=
      ⟨prevX.val + if x ⟨t + 1, by omega⟩ then 2 ^ (t + 1) else 0, by
        have hlt := prevX.isLt
        have hpow : 2 ^ (t + 2) = 2 ^ (t + 1) + 2 ^ (t + 1) := by rw [Nat.pow_succ, Nat.mul_two]
        cases x ⟨t + 1, by omega⟩ <;> simp <;> omega⟩
    (nextE, nextX)

private theorem evalLoop_spec {L T : Type} [AddCommGroup L]
    (H : L → T → L) (tw : (t : ℕ) → (Fin (t + 1) → Bool) → T)
    {n : ℕ} (x : Fin (n + 1) → Bool) (A : Fin (n + 1) → L) (ct : Fin n → L) :
    ∀ (t : ℕ) (ht : t ≤ n),
      let res := evalLoop H tw x A ct t ht
      let x_t : Fin (t + 1) → Bool := fun i => x ⟨i.val, by omega⟩
      let orig := evaluate H tw t x_t (fun i => A ⟨i.val, by omega⟩) (fun i => ct ⟨i.val, by omega⟩)
      (∀ j : Fin (t + 1) → Bool, res.1[bitsToIdx j]'(bitsToIdx_lt j) = orig j) ∧
      res.2.val = bitsToIdx x_t
  | 0, _ =>
    ⟨fun j => by
        cases hj : j 0 <;> simp [evalLoop, evaluate, bitsToIdx, Fin.foldr_succ, Nat.bit, hj],
      by cases hx : x 0 <;> simp [evalLoop, bitsToIdx, Fin.foldr_succ, Nat.bit, hx]⟩
  | t + 1, ht =>
    let ⟨ihE, ihX⟩ := evalLoop_spec H tw x A ct t (by omega)
    ⟨evalStepVec_spec (hashAt H tw t) _ _ _ _ _ _ ihX ihE, by
      dsimp only [evalLoop]
      rw [ihX, bitsToIdx_eq_equivFin (fun i : Fin (t + 2) => x ⟨i.val, by omega⟩),
        BitString.val_equivFin_succ, ← bitsToIdx_eq_equivFin]
      change bitsToIdx (Fin.init fun i : Fin (t + 2) => x ⟨i.val, by omega⟩) + _ = _
      cases hx : x ⟨t + 1, by omega⟩ <;> simp [hx]⟩

private def firstDiff {n : ℕ} (x j : Fin (n + 1) → Bool) (i : ℕ) : ℕ :=
  if h : i < n then
    if x ⟨i, by omega⟩ != j ⟨i, by omega⟩ then i
    else firstDiff x j (i + 1)
  else n
termination_by n - i

private theorem firstDiff_le {n : ℕ} (x j : Fin (n + 1) → Bool) (i : ℕ) :
    firstDiff x j i ≤ n := by
  unfold firstDiff
  split_ifs with h _
  · exact Nat.le_of_lt h
  · exact firstDiff_le x j (i + 1)
  · exact le_rfl
termination_by n - i

private theorem firstDiff_ne {n : ℕ} (x j : Fin (n + 1) → Bool) (i : ℕ)
    (hlt : firstDiff x j i < n) :
    j ⟨firstDiff x j i, by omega⟩ ≠ x ⟨firstDiff x j i, by omega⟩ := by
  unfold firstDiff at hlt ⊢
  split_ifs at hlt ⊢ with h hne
  · intro heq
    simp [heq] at hne
  · exact firstDiff_ne x j (i + 1) hlt
  · exact absurd hlt (Nat.lt_irrefl n)
termination_by n - i

private def evalSuffix {L T : Type} [AddCommGroup L]
    (H : L → T → L) (tw : (t : ℕ) → (Fin (t + 1) → Bool) → T)
    {n : ℕ} (j : Fin (n + 1) → Bool) (cur : L) :
    (rem t : ℕ) → t + rem = n → L
  | 0, _, _ => cur
  | rem + 1, t, ht =>
    let y := hashAt H tw t (fun i : Fin (t + 1) => j ⟨i.val, by omega⟩) cur
    let next := if j ⟨t + 1, by omega⟩ then y else cur + y
    evalSuffix H tw j next rem (t + 1) (by omega)

private theorem evalSuffix_spec {L T : Type} [AddCommGroup L]
    (H : L → T → L) (tw : (t : ℕ) → (Fin (t + 1) → Bool) → T)
    {n : ℕ} (x : Fin (n + 1) → Bool) (A : Fin (n + 1) → L) (ct : Fin n → L)
    (j : Fin (n + 1) → Bool) {k : ℕ} (hk : ∀ h : k < n, j ⟨k, by omega⟩ ≠ x ⟨k, by omega⟩) :
    ∀ (rem t : ℕ) (ht : t + rem = n), k ≤ t → ∀ (cur : L),
      cur = evaluate H tw t (fun i : Fin (t + 1) => x ⟨i.val, by omega⟩)
        (fun i : Fin (t + 1) => A ⟨i.val, by omega⟩)
        (fun i : Fin t => ct ⟨i.val, by omega⟩)
        (fun i : Fin (t + 1) => j ⟨i.val, by omega⟩) →
      evalSuffix H tw j cur rem t ht = evaluate H tw n x A ct j
  | 0, _, rfl, _, _, hcur => hcur
  | rem + 1, t, ht, hkt, cur, hcur =>
    evalSuffix_spec H tw x A ct j hk rem (t + 1) (by omega) (by omega) _ <| by
      have hne : (Fin.init fun i : Fin (t + 2) => j ⟨i.val, by omega⟩) ≠
          (Fin.init fun i : Fin (t + 2) => x ⟨i.val, by omega⟩) :=
        fun heq => hk (by omega) (congrFun heq ⟨k, by omega⟩)
      rw [evaluate, evalStep]
      simp only [ite_eq_right hne, Fin.val_last]
      exact hcur ▸ rfl

/-- Materialized compiler implementation of `garble`, computing each doubling step once into a
`Vector` of size `2 ^ (t + 1)` using `O(2 ^ n)` table entries, hash/tweak callbacks, and label
additions (actual wall-clock runtime additionally depends on `H`, `tw`, and `L` operations). -/
def garbleImpl {L T : Type} [AddCommGroup L] (H : L → T → L)
    (tw : (t : ℕ) → (Fin (t + 1) → Bool) → T) (Δ : L) (n : ℕ) (X : Fin (n + 1) → L) :
    ((Fin (n + 1) → Bool) → L) × (Fin n → L) :=
  let (gs, cts) := garbleLoop H tw Δ X n le_rfl
  (fun j => gs[bitsToIdx j]'(bitsToIdx_lt j), fun i => cts[i.val])

/-- Materialized compiler implementation of `evaluate`, materializing doubling tables only through
the longest common prefix of `x` and the queried position `j`: for a single lookup with
first-mismatch index `k`, this performs `O(2 ^ k + n)` table-entry updates, hash/tweak callbacks,
and label operations (`O(2 ^ n)` worst-case per lookup, and `O(n * 2 ^ n)` summed across all
`2 ^ (n + 1)` separate lookups; actual runtime additionally depends on `H`, `tw`, and `L`
operations). -/
def oneHotEvalImpl {L T : Type} [AddCommGroup L] (H : L → T → L)
    (tw : (t : ℕ) → (Fin (t + 1) → Bool) → T) (n : ℕ) (x : Fin (n + 1) → Bool)
    (A : Fin (n + 1) → L) (ct : Fin n → L) (j : Fin (n + 1) → Bool) : L :=
  let k := firstDiff x j 0
  have hk : k ≤ n := firstDiff_le x j 0
  let jPrefix : Fin (k + 1) → Bool := fun i => j ⟨i.val, by omega⟩
  let cur := (evalLoop H tw x A ct k hk).1[bitsToIdx jPrefix]'(bitsToIdx_lt jPrefix)
  evalSuffix H tw j cur (n - k) k (by omega)

/-- Compiled code replaces `garble` with `garbleImpl`, reducing garbling from `Θ(3 ^ n)`
unmemoized closure calls to `O(2 ^ n)` table-entry updates, hash/tweak callbacks, and label
additions. -/
@[csimp] theorem garble_eq_garbleImpl : @garble = @garbleImpl := by
  funext L T _ H tw Δ n X
  have ⟨hG, hCts⟩ := garbleLoop_spec H tw Δ X n le_rfl
  exact Prod.ext (funext fun j => (hG j).symm) (funext fun i => (hCts i).symm)

/-- Compiled code replaces `evaluate` with `oneHotEvalImpl`, eliminating exponential unmemoized
re-evaluation per lookup (for example, on all-`true` `x = j`, base-evaluator visits in the
unmemoized expansion satisfy `S' = 5 S - 4 U` and `U' = S - U` from `(S, U) = (2, 1)`, growing as
`Θ((2 + √5) ^ n)`) in favor of `O(2 ^ n)` worst-case table entries, hash/tweak callbacks, and
label operations per lookup (`O(n * 2 ^ n)` across all `2 ^ (n + 1)` separate lookups). -/
@[csimp] theorem evaluate_eq_oneHotEvalImpl : @evaluate = @oneHotEvalImpl := by
  funext L T _ H tw n x A ct j
  have hk := firstDiff_le x j 0
  exact (evalSuffix_spec H tw x A ct j (firstDiff_ne x j 0) _ _ (by omega) le_rfl _
    ((evalLoop_spec H tw x A ct _ hk).1 _)).symm

end Cslib.Crypto.Garbling.BinaryToOneHot
end
