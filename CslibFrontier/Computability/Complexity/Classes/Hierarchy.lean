/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.ResourceBound
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Bit
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatPower
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.BitLength
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run

/-!
# A decidable problem outside P

The clocked diagonal `Cslib.Complexity.clockedDiagonal J` reads a description of a machine framed
at the start of its input `x` (`Turing.MultiTapeTM.Universal.decodeDesc`), runs the described
machine on the whole of `x`, symbol by symbol under the fixed coding `false ↦ 0`, `true ↦ 1`, for
`J x.length` steps with the universal function, and negates the verdict: it returns `false`
exactly when the described machine has halted with output `[true]` by then. The diagonal function
`Cslib.Complexity.diagonal` is the clocked diagonal with clock `2 ^ n`; other clocks give the time
hierarchy theorem in `CslibFrontier.Computability.Complexity.Classes.Hierarchy.Time`.

The diagonal is itself computed, by one fixed machine, within time `O(2 ^ (4 * n))` and space
`O(2 ^ (2 * n))` on inputs of length `n` (`Cslib.Complexity.computableInO_diagonal`). The
bound charges decoding, converting the input to symbols through the universal input-coding API,
writing the clock `2 ^ n` in binary, the universal run and the final test. The universal run
and test together take time polynomial in `n` times `2 ^ (2 * n)` and space polynomial in `n`
times `2 ^ n`. One more factor `2 ^ n` absorbs the polynomials. The displayed time exponent
`4 * n` is deliberately loose.

No machine computing a Boolean function in polynomial time decides the diagonal problem, by the
diagonal argument of the time hierarchy theorem [Arora and Barak, Theorem 3.1][AroraBarak09]. Its
description, padded to a length where the machine halts within the exponential clock, is an input
on which the diagonal returns the negation of the machine's answer
(`Cslib.Complexity.diagonal_notMem_P`). The argument uses only that the machine halts with its
answer within a polynomial time bound, so it applies to plain, not necessarily tidy, machines as
well (`Cslib.Complexity.not_computableInTimeAndSpace_diagonal`). Together, the problem decided by
an explicit exponential-time computation is not in `P`. No time-bounded classes are defined here.

## Main definitions

* `Cslib.Complexity.clockedDiagonal`: the diagonal with a clock.
* `Cslib.Complexity.diagonal`: the diagonal function, with clock `2 ^ n`.

## Main results

* `Cslib.Complexity.computableInO_diagonal`: the diagonal in exponential time and space.
* `Cslib.Complexity.diagonal_notMem_P`: the diagonal problem is not in `P`.
* `Cslib.Complexity.not_computableInTimeAndSpace_diagonal`: no plain machine computes the
  diagonal within a polynomial time bound.
* `Cslib.Complexity.clockedDiagonal_desc`, `Cslib.Complexity.diagonal_desc`,
  `Cslib.Complexity.not_forall_halted_diagonal`: the reusable diagonal core: the negated answer on
  a padded description, and the diagonal argument itself.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]

The padded diagonal argument follows the original Complexitylib's `Classes/Hierarchy` and
`UTM/Diagonal` (Samuel Schlesinger), here on the native universal interpreter of Christian
Reitwiessner.
-/

@[expose] public section

namespace Cslib.Complexity

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal

namespace Diagonal

/-- The output test of the diagonal on a result of the universal function: `false` exactly when
the simulated machine has halted with output `[true]`, under the coding
`Turing.MultiTapeTM.Universal.eBit`. -/
def verdict (r : List ℕ × Bool) : Bool := !(r.2 && decide (r.1 = [eBit true]))

/-- The test of the diagonal is within linear time and space. The comparison costs the length of
its first argument times the total length, so the constant `[eBit true]` is put first. -/
theorem computableInO_verdict_linear :
    ComputableInOWithOutput verdict eOut encBool (fun r => (eOut r).length) fun r =>
      (eOut r).length := by
  have heq := (ComputableInOWithOutput.eq (encList encUnary)).comp
    ((ComputableInOWithOutput.const (encMid := encList encUnary) [eBit true]).prod
      (ComputableInOWithOutput.fst (encList encUnary) encBool))
  have hfin := (ComputableInDegree.of_finite (encIn := encProd encBool encBool)
    (encMid := encBool) fun q : Bool × Bool => !(q.1 && q.2)).inO_one
  refine ((hfin.comp ((ComputableInOWithOutput.snd (encList encUnary) encBool).prod heq)).mono 64
    (fun r => ?_) fun r => ?_).of_enc_eq fun r => ?_
  rotate_left 2
  · simp only [verdict, Function.comp_apply, encBool_apply, List.cons.injEq, and_true]
    rw [decide_eq_decide.mpr eq_comm]
  all_goals
    have h₁ := length_le_encProd_left (encList encUnary) encBool r
    have h₂ : (encList encUnary [eBit true]).length = 3 := rfl
    simp only [Function.comp_apply, length_encProd, encBool_apply, List.length_singleton,
      h₂] at h₁ ⊢
    omega

/-- The test is within time quadratic and space linear in the encoded result. -/
theorem computableInO_verdict :
    ComputableInOWithOutput verdict eOut encBool (fun r => ((eOut r).length + 1) ^ 2)
      fun r => (eOut r).length :=
  computableInO_verdict_linear.mono_le
    (fun _ => (Nat.le_succ _).trans (Nat.le_self_pow two_ne_zero _)) fun _ => le_rfl

end Diagonal

/-- **The diagonal with clock `J`.** Run the machine described at the start of `x` on `x`, under the
coding `Turing.MultiTapeTM.Universal.eBit` of bits by `0` and `1`, for `J x.length` steps, and
return `false` exactly when it has halted with output `[true]`. -/
def clockedDiagonal (J : ℕ → ℕ) (x : List Bool) : Bool :=
  Diagonal.verdict (universal (decodeDesc (undelimit x), x.map eBit, J x.length))

/-- **The diagonal function**, the clocked diagonal with clock `2 ^ n`: run the machine described
at the start of `x` on `x` for `2 ^ x.length` steps, and return `false` exactly when it has halted
with output `[true]`. -/
def diagonal : List Bool → Bool := clockedDiagonal (2 ^ ·)

/-- The diagonal is the clocked diagonal with clock `2 ^ n`. -/
theorem clockedDiagonal_two_pow : clockedDiagonal (2 ^ ·) = diagonal := rfl

/-- On its padded description, the clocked diagonal negates the answer of a machine that halts
within the clock. -/
theorem clockedDiagonal_desc {k : ℕ} {State : Type} [Fintype State] (eS : State ↪ ℕ)
    (tm : MultiTapeTM k Bool State) (pad : List Bool) (J : ℕ → ℕ) {b : Bool}
    (hhalt : (tm.runFrom (tm.initCfg (delimit (eDesc (desc eS eBit tm)) ++ pad))
      (J (delimit (eDesc (desc eS eBit tm)) ++ pad).length)).Halted)
    (hout : (tm.runFrom (tm.initCfg (delimit (eDesc (desc eS eBit tm)) ++ pad))
      (J (delimit (eDesc (desc eS eBit tm)) ++ pad).length)).output = [b]) :
    clockedDiagonal J (delimit (eDesc (desc eS eBit tm)) ++ pad) = !b := by
  rw [clockedDiagonal, decodeDesc_undelimit_delimit_append, universal_desc, hout]
  simp only [List.map_cons, List.map_nil, Cfg.Halted] at hhalt ⊢
  rw [hhalt]
  cases b <;> simp [Diagonal.verdict, eBit]

/-- On its padded description, the diagonal negates the answer of a machine that halts within the
exponential clock. -/
theorem diagonal_desc {k : ℕ} {State : Type} [Fintype State] (eS : State ↪ ℕ)
    (tm : MultiTapeTM k Bool State) (pad : List Bool) {b : Bool}
    (hhalt : (tm.runFrom (tm.initCfg (delimit (eDesc (desc eS eBit tm)) ++ pad))
      (2 ^ (delimit (eDesc (desc eS eBit tm)) ++ pad).length)).Halted)
    (hout : (tm.runFrom (tm.initCfg (delimit (eDesc (desc eS eBit tm)) ++ pad))
      (2 ^ (delimit (eDesc (desc eS eBit tm)) ++ pad).length)).output = [b]) :
    diagonal (delimit (eDesc (desc eS eBit tm)) ++ pad) = !b :=
  clockedDiagonal_desc eS tm pad (2 ^ ·) hhalt hout

/-- **The diagonal argument.** No finite binary machine halts within a polynomially bounded time
`t x` with output `[diagonal x]` on every input `x`: on its own description, padded beyond the
polynomial, it would answer the negation of its answer. -/
theorem not_forall_halted_diagonal {k : ℕ} {State : Type} [Finite State]
    (tm : MultiTapeTM k Bool State) {t : List Bool → ℕ} (ht : PolyBounded List.length t)
    (h : ∀ x, (tm.runFrom (tm.initCfg x) (t x)).Halted ∧
      (tm.runFrom (tm.initCfg x) (t x)).output = [diagonal x]) : False := by
  have := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  -- a padding beyond which the machine halts within the exponential clock
  obtain ⟨c, d, hle⟩ := ht.exists_le
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (PolynomiallyBounded.eventually_lt_two_pow (f := fun n => c * (n + 1) ^ d) (by fun_prop))
  set x := delimit (eDesc (desc eS eBit tm)) ++ List.replicate N false with hx
  have hlen : N ≤ x.length := by simp [x]
  have htime : t x ≤ 2 ^ x.length := (hle x).trans (hN _ hlen).le
  obtain ⟨hhalt, hout⟩ := h x
  have heq := MultiTapeTM.runFrom_eq_of_halt tm _ htime hhalt
  have hdiag := diagonal_desc eS tm _ ((congrArg Cfg.Halted heq).mpr hhalt)
    ((congrArg Cfg.output heq).trans hout)
  revert hdiag
  cases diagonal x <;> decide

/-- **The diagonal problem is not in `P`**, by the diagonal argument of the time hierarchy
theorem [Arora and Barak, Theorem 3.1][AroraBarak09]. -/
theorem diagonal_notMem_P : {x | diagonal x = true} ∉ P encBits := by
  rintro ⟨f, ⟨t, s, ht, -, k, State, hfinite, tm, htm⟩, hf⟩
  have hfx (x : List Bool) : f x = diagonal x := Bool.eq_iff_iff.mpr (hf x).symm
  exact not_forall_halted_diagonal tm (.of_polynomiallyBounded _ ht) fun x => by
    obtain ⟨hhalt, hout⟩ := (htm x).runFrom_of_le le_rfl
    exact ⟨hhalt, hout.trans (by rw [encBool_apply, hfx])⟩

/-- **No plain machine computes the diagonal in polynomial time**: the separation does not depend
on tidy normal forms. -/
theorem not_computableInTimeAndSpace_diagonal {t s : List Bool → ℕ}
    (ht : PolyBounded List.length t) : ¬ComputableInTimeAndSpace diagonal encBits encBool t s := by
  rintro ⟨k, State, hfinite, tm, htm⟩
  exact not_forall_halted_diagonal tm ht fun x => (htm x).runFrom_of_le le_rfl

namespace Diagonal

/-! ### The resources of the diagonal -/

attribute [local irreducible] ComputableInOWithOutput Universal.eDesc in
/-- The clocked run and its verdict together retain the universal simulator's separate
polynomial time and space bounds. The linear verdict is charged to the simulation space bound,
which is at most the simulation time bound, including at clock zero. -/
theorem computableInO_universal_verdict :
    ComputableInOWithOutput (verdict ∘ universal) eIn encBool
      (fun i => ((eIn i).length + 1) ^ 4 * (i.2.2 + 1) ^ 2)
      (fun i => ((eIn i).length + 1) ^ 2 * (i.2.2 + 1)) := by
  let T (i : Desc × List ℕ × ℕ) := ((eIn i).length + 1) ^ 4 * (i.2.2 + 1) ^ 2
  let S (i : Desc × List ℕ × ℕ) := ((eIn i).length + 1) ^ 2 * (i.2.2 + 1)
  have hlen : BigOLe (fun i => (eOut (universal i)).length) S :=
    computableInO_universal_polynomialBound.length_le
  have hST (i : Desc × List ℕ × ℕ) : S i ≤ T i := calc
    S i ≤ S i ^ 2 := Nat.le_self_pow two_ne_zero _
    _ = T i := by simp only [S, T, mul_pow, ← pow_mul, show (2 : ℕ) * 2 = 4 from rfl]
  exact (computableInO_verdict_linear.comp computableInO_universal_polynomialBound).weaken
    (BigOLe.add (.refl T) (hlen.trans_le hST)) (BigOLe.add (.refl S) hlen)

end Diagonal

-- Decoder opacity removed its 77867 unfoldings, but the next hosted diagnostics still count
-- 364160 reductions of Desc.tapes through the description encoding. Keep both implementations
-- opaque here: only their named computability, encoding-length and resource contracts are used.
attribute [local irreducible] ComputableInOWithOutput Universal.decodeDesc Universal.eDesc in
open Diagonal in
/-- **The diagonal is decidable in exponential time**, within time `O(2 ^ (4 * n))` and space
`O(2 ^ (2 * n))` on inputs of length `n`, charging decoding, the symbols, the clock, the universal
run and the test. -/
theorem computableInO_diagonal :
    ComputableInOWithOutput diagonal encBits encBool (fun x => 2 ^ (4 * x.length))
      fun x => 2 ^ (2 * x.length) := by
  obtain ⟨dd, ed, hdec⟩ := exists_computableInDegree_decodeDesc
  have hdesc := (hdec.comp Internal.DecoderWords.undelimit_degree).inO
  let input (x : List Bool) := (decodeDesc (undelimit x), x.map eBit, 2 ^ x.length)
  have hpre : ComputableInOWithOutput input encBits eIn _ _ :=
    hdesc.prod (Universal.computableInO_map_eBit.prod
      (ComputableInDegree.two_pow_length encBits).inO_one)
  have h := computableInO_universal_verdict.comp hpre
  obtain ⟨cD, hcD⟩ := hdesc.length_le
  let A (n : ℕ) := (n + 1) ^ max 1 (1 * dd)
  let B (n : ℕ) := 2 * (cD * (A n + 1)) + 7 * n + 4
  have hI (x : List Bool) : (eIn (input x)).length + 1 ≤ B x.length := by
    have hD : (eDesc (decodeDesc (undelimit x))).length ≤ cD * (A x.length + 1) := hcD x
    have hN := length_encList_map_eBit_le x
    simp only [B, input, length_encProd, length_encNat_two_pow]
    omega
  let P (n : ℕ) := A n + (n + n) + B n ^ 4
  obtain ⟨C, hC⟩ := PolynomiallyBounded.exists_le_mul_two_pow (p := P) (by
    dsimp only [P, B, A]
    fun_prop)
  have hF (x : List Bool) {p : ℕ} (hp : p ≤ 4) :
      A x.length + (x.length + x.length) + ((eIn (input x)).length + 1) ^ p ≤ P x.length := by
    have hB : 1 ≤ B x.length := by dsimp only [B]; omega
    exact Nat.add_le_add_left ((Nat.pow_le_pow_left (hI x) p).trans
      (Nat.pow_le_pow_right hB hp)) _
  have hscale {n F j U : ℕ} (hF : A n + (n + n) + F ≤ P n)
      (hU : U ≤ 4 * (2 ^ n) ^ j) :
      A n + (n + n) + F * U ≤ 4 * C * (2 ^ n) ^ (j + 1) := by
    calc
      _ ≤ (A n + (n + n)) * (4 * (2 ^ n) ^ j) + F * (4 * (2 ^ n) ^ j) :=
        Nat.add_le_add (Nat.le_mul_of_pos_right _ (by positivity)) (Nat.mul_le_mul_left _ hU)
      _ = (A n + (n + n) + F) * (4 * (2 ^ n) ^ j) := by simp only [Nat.add_mul]
      _ ≤ (C * 2 ^ n) * (4 * (2 ^ n) ^ j) := Nat.mul_le_mul_right _ (hF.trans (hC n))
      _ = _ := by rw [pow_succ]; ring
  refine h.mono (4 * C) (fun x => ?_) fun x => ?_
  all_goals
    simp only [encBits_apply]
    have hJ : 1 ≤ 2 ^ x.length := Nat.one_le_two_pow
  · have hclock : (2 ^ x.length + 1) ^ 2 ≤ 4 * (2 ^ x.length) ^ 2 :=
      (Nat.pow_le_pow_left (show 2 ^ x.length + 1 ≤ 2 * 2 ^ x.length by omega) 2).trans_eq
        (by ring)
    refine (hscale (hF x (by decide : 4 ≤ 4)) hclock).trans
      (Nat.mul_le_mul_left _ (Nat.le_succ_of_le ?_))
    rw [← pow_mul]
    exact Nat.pow_le_pow_right Nat.one_lt_two.le (by omega)
  · have hclock : 2 ^ x.length + 1 ≤ 4 * (2 ^ x.length) ^ 1 := by
      simp only [pow_one]
      omega
    refine (hscale (hF x (by decide : 2 ≤ 4)) hclock).trans
      (Nat.mul_le_mul_left _ (Nat.le_succ_of_le ?_))
    rw [← pow_mul]
    exact Nat.pow_le_pow_right Nat.one_lt_two.le (by omega)

end Cslib.Complexity
