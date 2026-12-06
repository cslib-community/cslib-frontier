/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.EasyWitness.QuasiPoly.ProtocolArthur
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip

/-!
# What Arthur computes in the protocol of Murray and Williams, Theorem 3.1

On an instance `x` of length `n ≥ 2` and proof and coins of the right lengths, with the advice
the binary digits of a number `a ≤ instBound c n`, Arthur's verdict (`Protocol.arthur`) is the
conjunction of

* `semValid`: `a` is the largest advice, or the word `x` stripped of its leading `true`s is no
  longer than `a`;
* the checker `chk` of `K` on the instance `semInst` of length `a`, the framed word that starts
  the proof, and the first coins.

The instance `semInst` is the reduction of the padded word, padded on the left with `true`s to
length `a` when `a` is the largest advice, and the stripped word, padded to length `a`, otherwise.
Over a structured `K` it lies in `K` exactly when `x ∈ Ld` in the first case ([MurrayWilliams2018],
Theorem 3.1, `L₁ = L_diag` at length `n`) and when `x ∈ K` in the second.

## Main results

* `Cslib.Complexity.EasyWitness.QuasiPoly.Protocol.arthur_eq`: Arthur's verdict.
* `Cslib.Complexity.EasyWitness.QuasiPoly.Protocol.semInst_length`: the instance has length `a`.
* `Cslib.Complexity.EasyWitness.QuasiPoly.Protocol.semInst_mem`: its membership in `K`.

## References

* [C. D. Murray, R. R. Williams, *Circuit lower bounds for nondeterministic quasi-polytime: an
  easy witness lemma for NP and NQP*][MurrayWilliams2018], Theorem 3.1
* [R. Santhanam, *Circuit lower bounds for Merlin–Arthur classes*][Santhanam2009]
-/

open Turing.MultiTapeTM Cslib

@[expose] public section

namespace Cslib.Complexity.EasyWitness.QuasiPoly.Protocol

/-- The instance of `K` that Arthur checks, at advice `a` (the semantic form of `instWord`). -/
def semInst (f : List Bool → List Bool) (c : ℕ) (x : List Bool) (a : ℕ) : List Bool :=
  if a = instBound c x.length then
    List.replicate (instBound c x.length - (f (x ++ List.replicate (padLen x.length) true)).length)
      true ++ f (x ++ List.replicate (padLen x.length) true)
  else List.replicate (a - (x.dropWhile (· = true)).length) true ++ x.dropWhile (· = true)

/-- The advice `a` is the largest, or the stripped word fits in it. -/
def semValid (c : ℕ) (x : List Bool) (a : ℕ) : Prop :=
  a = instBound c x.length ∨ (x.dropWhile (· = true)).length ≤ a

instance (c : ℕ) (x : List Bool) (a : ℕ) : Decidable (semValid c x a) := by
  unfold semValid
  infer_instance

/-- **Arthur's verdict** on an instance of length at least `2`, advice `a ≤ instBound c n`, and
a proof and coins of the right lengths. -/
theorem arthur_eq (f : List Bool → List Bool) (c d : ℕ) (q : Polynomial ℕ)
    (chk : List Bool × List Bool × List Bool → Bool) {x π ρ : List Bool} {a : ℕ}
    (hn : 2 ≤ x.length) (hπ : π.length = proofLen c x.length)
    (hρ : ρ.length = coinLen c d x.length) (ha : a ≤ instBound c x.length) :
    arthur f c d q chk ⟨x, a.bits, π, ρ⟩ =
      (decide (semValid c x a) &&
        chk (semInst f c x a, delimit (undelimit π),
          ρ.take (q.eval (semInst f c x a).length))) := by
  have hS : instBound c x.length ≤ π.length := hπ ▸ instBound_le_proofLen hn
  have hP : padLen x.length ≤ π.length := (padLen_le_instBound c _).trans hS
  have hpad : padCount ⟨x, a.bits, π, ρ⟩ = padLen x.length := min_eq_right hP
  have htop : topCount c ⟨x, a.bits, π, ρ⟩ = instBound c x.length := min_eq_right hS
  have hlow : lowCount ⟨x, a.bits, π, ρ⟩ = a := by
    simp only [lowCount, adviceVal, ofBits_bits]
    exact min_eq_right (ha.trans hS)
  have hpass : passes c d ⟨x, a.bits, π, ρ⟩ = true := by
    simp [passes, hn, hπ, hρ, adviceVal, ha]
  have hinst : instWord f c ⟨x, a.bits, π, ρ⟩ = semInst f c x a := by
    simp only [instWord, semInst, isTop, hlow, htop, reduced, hpad, stripped, beq_iff_eq]
  have hvalid : wellFormed c ⟨x, a.bits, π, ρ⟩ = decide (semValid c x a) := by
    simp [wellFormed, isTop, hlow, htop, stripped, semValid, beq_eq_decide]
  simp only [arthur, hpass, hvalid, hinst, Bool.true_and, coins, checkWord]

/-- Every word is the `true`s that it starts with followed by what remains after them. -/
private theorem eq_replicate_append_dropWhile (x : List Bool) :
    x = List.replicate (x.length - (x.dropWhile (· = true)).length) true ++
      x.dropWhile (· = true) := by
  induction x with
  | nil => rfl
  | cons b t ih =>
    cases b with
    | false => simp
    | true =>
      have hle := List.length_dropWhile_le (fun b : Bool => decide (b = true)) t
      simp only [List.dropWhile_cons_of_pos, decide_true, List.length_cons]
      rw [show t.length + 1 - (t.dropWhile (· = true)).length =
        (t.length - (t.dropWhile (· = true)).length) + 1 by omega, List.replicate_succ,
        List.cons_append, ← ih]

/-- The instance has length `a`. -/
theorem semInst_length (f : List Bool → List Bool) (c : ℕ) {x : List Bool} {a : ℕ}
    (hR : (f (x ++ List.replicate (padLen x.length) true)).length ≤ instBound c x.length)
    (hv : semValid c x a) : (semInst f c x a).length = a := by
  unfold semInst
  split_ifs with h
  · simp only [List.length_append, List.length_replicate]
    omega
  · rcases hv with hv | hv
    · exact absurd hv h
    · simp only [List.length_append, List.length_replicate]
      omega

/-- The instance of `K` is in `K` exactly when `x` is in the diagonal language (through the
reduction `f`) at the largest advice, and when `x` is in `K` otherwise. -/
theorem semInst_mem {K : Language Bool} (hK : Structured K) (f : List Bool → List Bool) (c : ℕ)
    (x : List Bool) (a : ℕ) :
    semInst f c x a ∈ K ↔
      if a = instBound c x.length then f (x ++ List.replicate (padLen x.length) true) ∈ K
      else x ∈ K := by
  unfold semInst
  split_ifs with h
  · exact hK.replicate_append_mem _ _
  · rw [hK.replicate_append_mem]
    conv_rhs => rw [eq_replicate_append_dropWhile x]
    rw [hK.replicate_append_mem]

end Cslib.Complexity.EasyWitness.QuasiPoly.Protocol
