/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Promise.Time
public import CslibFrontier.Computability.Complexity.Reduction.BitHard
import CslibFrontier.Computability.Complexity.Classes.Padding.Translation
import CslibFrontier.Computability.Complexity.Classes.Time.TimedReduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Foundations.Data.Nat.AffineBound

/-!
# Translation and degree-preserving padding for `PromiseBPTIME`

Proves native translational padding for bounded-error probabilistic promise time (`PromiseBPTIME`):
if `PromiseBPTIME encBits f₁ ⊆ PromiseBPTIME encBits f₂`, then
`PromiseBPTIME encBits (f₁ ∘ G) ⊆ PromiseBPTIME encBits (f₂ ∘ G)` for every polynomial-time
binary-computable padding function `G : ℕ → ℕ` with `n < G n`, whenever `f₁` is monotone and
`n ≤ f₁ n`, `n ≤ f₂ n`. Specializing to `G n = (n + 1) ^ k` yields degree-preserving polynomial
padding with zero degree loss: a collapse from `(n + 1) ^ b` to `(n + 1) ^ a` propagates to a
collapse from `(n + 1) ^ (b * k)` to `(n + 1) ^ (a * k)`, supplying the integer-degree padding
step used for the native total-halting `PromiseBPTIME` hierarchy (related to [He, ECCC TR25-004,
January 2025 Corollary 5 (p. 5) / Revision 1 Corollary 6 (p. 5)][He2025]; padding method
[Fortnow and Santhanam, §3.3, Lemma 5][FortnowSanthanam2006]).

The prefix padding, guarded unpadding transducer, and padding writer are shared with deterministic
and language probabilistic translation in
`CslibFrontier.Computability.Complexity.Classes.Padding.Translation`; this module supplies the
promise-problem probabilistic preimage composition (`preimage_mem_PromiseBPTIME`), general
translation (`PromiseBPTIME_comp_subset_of_subset`), and integer-degree padding
(`PromiseBPTIME_pow_mul_subset_of_subset`). Both `PromiseBPTIME` and `preimage_mem_PromiseBPTIME`
use the native total-halting model (`MultiTapePTM.SolvesPromiseWithBoundedErrorInTime`, halting on
all inputs including those outside the promise).

## Main results

* `Cslib.Complexity.preimage_mem_PromiseBPTIME`: `PromiseBPTIME` is closed under timed
  deterministic reductions.
* `Cslib.Complexity.PromiseBPTIME_comp_subset_of_subset`: a `PromiseBPTIME` inclusion transfers
  along any polynomial-time binary-computable padding function `G` with `n < G n`.
* `Cslib.Complexity.PromiseBPTIME_pow_mul_subset_of_subset`: a polynomial `PromiseBPTIME` collapse
  propagates after multiplying both exponents by the same positive integer.

## References

* [S. He, *A note on a hierarchy theorem for promise-BPTIME*][He2025]
* [L. Fortnow and R. Santhanam, §3.3, Lemma 5][FortnowSanthanam2006]
-/

public section

namespace Cslib.Complexity

open Cslib Cslib.Complexity Cslib.Probability Turing.MultiTapeTM

/-- **`PromiseBPTIME` under timed deterministic reductions.** If a promise problem `Q` is solvable
with bounded error within time `O(t₁ m)` on instances whose encoding has length `m`, and `f` is
computable within time `O(T a)`, then `Q.preimage f` is solvable with bounded error within time
`O(t₂ n)` on instances whose encoding has length `n`, whenever `T a + t₁ |encB (f a)|` is within
`O(t₂ |enc a|)`: compute `f a`, then run the probabilistic machine for `Q`. -/
theorem preimage_mem_PromiseBPTIME {α β : Type} {enc : α ↪ List Bool} {encB : β ↪ List Bool}
    {Q : PromiseProblem β} {t₁ t₂ : ℕ → ℕ} {f : α → β} {T S : α → ℕ} {C : ℕ}
    (hQ : Q ∈ PromiseBPTIME encB t₁) (hf : ComputableInOWithOutput f enc encB T S)
    (hbound : ∀ a : α, T a + t₁ (encB (f a)).length ≤ C * t₂ (enc a).length + C) :
    Q.preimage f ∈ PromiseBPTIME enc t₂ := by
  obtain ⟨c₁, c₂, k, State, _, m, hm⟩ := hQ
  obtain ⟨c₁', c₂', k', State', hfinite, m', hm'⟩ :=
    m.exists_computesInTimeOn_preimage (fun b => (hm b).1) hf hbound
  refine ⟨c₁', c₂', k', State', hfinite, m', fun a => ⟨(hm' a).2, ?_⟩⟩
  rw [← (hm' a).1, coe_encBits, PMF.map_id]
  exact (hm (f a)).2

/-- **Translational padding for `PromiseBPTIME`**: if
`PromiseBPTIME encBits f₁ ⊆ PromiseBPTIME encBits f₂`, then the collapse transfers along every
polynomial-time binary-computable padding function `G` with `n < G n`:
`PromiseBPTIME encBits (f₁ ∘ G) ⊆ PromiseBPTIME encBits (f₂ ∘ G)`. -/
theorem PromiseBPTIME_comp_subset_of_subset {G f₁ f₂ : ℕ → ℕ} (hf₁ : Monotone f₁)
    (hf₁n : ∀ n, n ≤ f₁ n) (hf₂n : ∀ n, n ≤ f₂ n)
    (hG : ComputableInPolyTime G encNat encNat) (hlt : ∀ n, n < G n)
    (h : PromiseBPTIME encBits f₁ ⊆ PromiseBPTIME encBits f₂) :
    PromiseBPTIME encBits (f₁ ∘ G) ⊆ PromiseBPTIME encBits (f₂ ∘ G) := by
  intro Q hQ
  have hpre : (Q.preimage (Translation.guardedUnpad G)).preimage
      (fun x => Translation.pad (G x.length) x) = Q := by
    ext x <;>
      simp only [PromiseProblem.preimage, Set.mem_preimage, Translation.guardedUnpad_pad hlt]
  rw [← hpre]
  exact preimage_mem_PromiseBPTIME
    (h (preimage_mem_PromiseBPTIME hQ (Translation.computableInO_guardedUnpad hG)
      (Translation.length_add_comp_guardedUnpad_le hf₁ hf₁n)))
    (Translation.computableInO_pad hG hlt) (Translation.pad_add_comp_le hf₂n hlt)

/-- **Degree-preserving polynomial padding for native total-halting `PromiseBPTIME`**: a collapse
between positive polynomial time degrees propagates after multiplying both exponents by the same
positive integer `k`, by padding inputs of length `n` to length `(n + 1) ^ k` (used for the
native total-halting integer-degree hierarchy, related to [He, ECCC TR25-004, January 2025
Corollary 5 (p. 5) / Revision 1 Corollary 6 (p. 5)][He2025]). -/
theorem PromiseBPTIME_pow_mul_subset_of_subset {a b k : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hk : 1 ≤ k)
    (h : PromiseBPTIME encBits (fun n => (n + 1) ^ b) ⊆
      PromiseBPTIME encBits (fun n => (n + 1) ^ a)) :
    PromiseBPTIME encBits (fun n => (n + 1) ^ (b * k)) ⊆
      PromiseBPTIME encBits (fun n => (n + 1) ^ (a * k)) := by
  have hG : ComputableInPolyTime (fun n : ℕ => (n + 1) ^ k) encNat encNat :=
    ComputableInPolyTime.binary_pow' (by fun_prop) (.const k)
  have hlt (n : ℕ) : n < (n + 1) ^ k :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_self_pow (by omega) _)
  have hT := PromiseBPTIME_comp_subset_of_subset
    (fun _ _ hmn => Nat.pow_le_pow_left (by omega) b)
    (fun n => (Nat.le_succ n).trans (Nat.le_self_pow (by omega) _))
    (fun n => (Nat.le_succ n).trans (Nat.le_self_pow (by omega) _)) hG hlt h
  refine (PromiseBPTIME_mono fun n => ?_).trans
    (hT.trans (PromiseBPTIME_mono_of_le_mul_add (C := 2 ^ a) fun n => ?_))
  · rw [Function.comp_apply, Nat.mul_comm b k, pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_succ _) b
  · rw [Function.comp_apply, Nat.mul_comm a k, pow_mul]
    exact Nat.add_one_pow_le_two_pow_mul_add a _

private example :
    PromiseBPTIME encBits ((fun n => (n + 1) ^ 2) ∘ fun n => 2 * n + 1) ⊆
      PromiseBPTIME encBits ((fun n => (n + 1) ^ 2) ∘ fun n => 2 * n + 1) ∧
    PromiseBPTIME encBits (fun n => (n + 1) ^ (2 * 3)) ⊆
      PromiseBPTIME encBits fun n => (n + 1) ^ (2 * 3) :=
  ⟨PromiseBPTIME_comp_subset_of_subset (fun _ _ hmn => Nat.pow_le_pow_left (by omega) 2)
      (fun n => by nlinarith) (fun n => by nlinarith) (by fun_prop) (fun n => by omega)
      Set.Subset.rfl,
    PromiseBPTIME_pow_mul_subset_of_subset (by omega) le_rfl (by omega) Set.Subset.rfl⟩

end Cslib.Complexity
