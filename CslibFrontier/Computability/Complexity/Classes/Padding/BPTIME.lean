/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Computability.Complexity.Classes.Time

import CslibFrontier.Computability.Complexity.Classes.Padding.PromiseBPTIME
import CslibFrontier.Computability.Complexity.Classes.Padding.Translation

/-!
# Translation of Bounded-Error Probabilistic Time Collapses

Proves native translational padding for bounded-error probabilistic time (`BPTIME`): if
`BPTIME encBits f₁ ⊆ BPTIME encBits f₂`, then `BPTIME encBits (f₁ ∘ G) ⊆ BPTIME encBits (f₂ ∘ G)`
for every polynomial-time binary-computable padding function `G : ℕ → ℕ` with `n < G n`, whenever
`f₁` is monotone and `n ≤ f₁ n`, `n ≤ f₂ n`.

The ones/zero prefix padding, inverse law, linear-time unpadding transducer, and length guard are
shared with deterministic translation in
`CslibFrontier.Computability.Complexity.Classes.Padding.Translation`; this module supplies the
probabilistic preimage composition and bounded-error transfer.

## Main results

* `Cslib.Complexity.preimage_mem_BPTIME`: `BPTIME` is closed under timed deterministic reductions.
* `Cslib.Complexity.BPTIME_comp_subset_of_subset`: a bounded-error probabilistic time
  inclusion transfers along any polynomial-time binary-computable padding function `G` with
  `n < G n`.
-/

public section

namespace Cslib.Complexity

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM

/-- **`BPTIME` under timed reductions.** If `B` is decidable with bounded error within time
`O(t₁ m)` on instances whose encoding has length `m`, and `f` is computable within time `O(T a)`,
then `f ⁻¹' B` is decidable with bounded error within time `O(t₂ n)` on instances whose encoding
has length `n`, as soon as `T a + t₁ |encB (f a)|` is within `O(t₂ |enc a|)`: compute `f a`, then
decide whether it is in `B`. -/
theorem preimage_mem_BPTIME {α β : Type} {enc : α ↪ List Bool} {encB : β ↪ List Bool}
    {B : Set β} {t₁ t₂ : ℕ → ℕ} {f : α → β} {T S : α → ℕ} {C : ℕ}
    (hB : B ∈ BPTIME encB t₁) (hf : ComputableInOWithOutput f enc encB T S)
    (hbound : ∀ a : α, T a + t₁ (encB (f a)).length ≤ C * t₂ (enc a).length + C) :
    f ⁻¹' B ∈ BPTIME enc t₂ :=
  ofSet_mem_PromiseBPTIME.mp
    (preimage_mem_PromiseBPTIME (ofSet_mem_PromiseBPTIME.mpr hB) hf hbound)

/-- **Translational padding for `BPTIME`**: if `BPTIME encBits f₁ ⊆ BPTIME encBits f₂`, then the
collapse transfers along every polynomial-time binary-computable padding function `G` with
`n < G n`: `BPTIME encBits (f₁ ∘ G) ⊆ BPTIME encBits (f₂ ∘ G)`. -/
theorem BPTIME_comp_subset_of_subset {G f₁ f₂ : ℕ → ℕ} (hf₁ : Monotone f₁)
    (hf₁n : ∀ n, n ≤ f₁ n) (hf₂n : ∀ n, n ≤ f₂ n)
    (hG : ComputableInPolyTime G encNat encNat) (hlt : ∀ n, n < G n)
    (h : BPTIME encBits f₁ ⊆ BPTIME encBits f₂) :
    BPTIME encBits (f₁ ∘ G) ⊆ BPTIME encBits (f₂ ∘ G) := by
  intro A hA
  have hB_mem : Translation.guardedUnpad G ⁻¹' A ∈ BPTIME encBits f₁ :=
    preimage_mem_BPTIME hA (Translation.computableInO_guardedUnpad hG)
      (Translation.length_add_comp_guardedUnpad_le hf₁ hf₁n)
  have hpre : A = (fun x => Translation.pad (G x.length) x) ⁻¹'
      (Translation.guardedUnpad G ⁻¹' A) := by
    ext x
    simp only [Set.mem_preimage, Translation.guardedUnpad_pad hlt]
  rw [hpre]
  exact preimage_mem_BPTIME (C := 2) (h hB_mem) (Translation.computableInO_pad hG hlt) fun x => by
    have h1 := hf₂n (G x.length)
    simp only [Function.comp_apply, encBits_apply, Translation.length_pad (hlt x.length)]
    omega

end Cslib.Complexity
