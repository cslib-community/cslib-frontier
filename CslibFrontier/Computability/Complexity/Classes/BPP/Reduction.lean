/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Advice
public import CslibFrontier.Computability.Complexity.Classes.BPP
public import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Complexity.Classes.TruncatedVerifier

/-!
# BPP is closed under polynomial-time reductions

If `A` reduces to `B` in polynomial time and `B` is in `BPP`, then so is `A`
(`Cslib.Complexity.PolyTimeReducible.mem_BPP`): run the decider of `B` on the reduced instance.
The random string for an instance `a` of `A` must have a length fixed by the length of `a` alone,
so it is taken polynomially long enough for the reduced instance, and the decider reads only the
prefix it expects (`Cslib.Complexity.exists_truncated_verifier`). Every prefix is extended by the
same number of strings, so the fractions of right answers are unchanged
(`Cslib.BitString.mul_two_pow_le_mul_card_filter_take`).

## Main results

* `Cslib.Complexity.PolyTimeReducible.mem_BPP`: `BPP` is closed under polynomial-time reductions.
* `Cslib.Complexity.BPP_subset_WithAdvice`, `Cslib.Complexity.WithAdvice_BPP_zero_eq`,
  `Cslib.Complexity.BPP_subset_WithPolyAdvice`, `Cslib.Complexity.compl_mem_WithAdvice_BPP`,
  `Cslib.Complexity.compl_mem_WithPolyAdvice_BPP`: `WithAdvice` and `WithPolyAdvice` API for `BPP`.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
-/

public section

namespace Cslib.Complexity

variable {α β : Type} {enc : α ↪ List Bool} {encB : β ↪ List Bool} {A : Set α} {B : Set β}

/-- **`BPP` is closed under polynomial-time reductions.** The decider of `A` runs the decider of
`B` on the reduced instance and on the prefix of the random string that this decider expects. -/
theorem PolyTimeReducible.mem_BPP (h : PolyTimeReducible enc encB A B) (hB : B ∈ BPP encB) :
    A ∈ BPP enc := by
  obtain ⟨f, hf, hAB⟩ := h
  obtain ⟨q, W, hW, hWB⟩ := hB
  obtain ⟨P, V, hV, hle, hVW⟩ := exists_truncated_verifier hf q hW
  have key (a : α) (b : Bool) (hb : BoundedErrorAt encB q W (f a) b) :
      BoundedErrorAt enc P V a b := by
    simp only [BoundedErrorAt, hVW]
    exact BitString.mul_two_pow_le_mul_card_filter_take (hle a) (fun w => W (f a, w) = b) hb
  exact ⟨P, V, hV, fun a => ⟨fun ha => key a true ((hWB (f a)).1 ((hAB a).1 ha)),
    fun ha => key a false ((hWB (f a)).2 fun hb => ha ((hAB a).2 hb))⟩⟩

/-- **`BPP` ignores advice of any specified length.** -/
theorem BPP_subset_WithAdvice (enc : α ↪ List Bool) (length : ℕ → ℕ) :
    BPP enc ⊆ WithAdvice BPP enc length :=
  subset_WithAdvice length fun _ hA =>
    PolyTimeReducible.mem_BPP
      ⟨Prod.snd, Turing.MultiTapeTM.ComputableInPolyTime.snd _ enc, fun _ => Iff.rfl⟩ hA

/-- Zero advice recovers ordinary `BPP enc`. -/
@[simp, scoped grind =] theorem WithAdvice_BPP_zero_eq (enc : α ↪ List Bool) :
    WithAdvice BPP enc (fun _ => 0) = BPP enc :=
  WithAdvice_zero_eq
    (fun _ hA =>
      PolyTimeReducible.mem_BPP
        ⟨Prod.snd, Turing.MultiTapeTM.ComputableInPolyTime.snd _ enc, fun _ => Iff.rfl⟩ hA)
    (fun _ hB =>
      PolyTimeReducible.mem_BPP
        ⟨fun a => ([], a),
          (Turing.MultiTapeTM.ComputableInPolyTime.const ([] : List Bool)).prod
            Turing.MultiTapeTM.ComputableInPolyTime.id',
          fun _ => Iff.rfl⟩ hB)

/-- **`BPP ⊆ BPP/poly`** for any encoding `enc`. -/
theorem BPP_subset_WithPolyAdvice (enc : α ↪ List Bool) :
    BPP enc ⊆ WithPolyAdvice BPP enc :=
  (BPP_subset_WithAdvice enc (fun _ => 0)).trans
    (WithAdvice_subset_WithPolyAdvice (PolynomiallyBounded.const 0))

/-- `WithAdvice BPP enc length` is closed under complement. -/
theorem compl_mem_WithAdvice_BPP {length : ℕ → ℕ} (h : A ∈ WithAdvice BPP enc length) :
    Aᶜ ∈ WithAdvice BPP enc length :=
  compl_mem_WithAdvice (fun _ hB => compl_mem_BPP hB) h

/-- `WithPolyAdvice BPP enc` is closed under complement. -/
theorem compl_mem_WithPolyAdvice_BPP (h : A ∈ WithPolyAdvice BPP enc) :
    Aᶜ ∈ WithPolyAdvice BPP enc :=
  compl_mem_WithPolyAdvice (fun _ hB => compl_mem_BPP hB) h

end Cslib.Complexity
