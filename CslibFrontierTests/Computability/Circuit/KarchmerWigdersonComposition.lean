/-
Copyright (c) 2026 Nissan Hajaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nissan Hajaj
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Computability.Circuit.KarchmerWigdersonComposition
import CslibFrontier.Computability.Circuit.Boolean.KarchmerWigderson
import CslibFrontier.Computability.Circuit.Boolean.KhrapchenkoDepth
import CslibFrontier.Computability.Circuit.Monotone.KarchmerWigderson
import CslibFrontier.Foundations.Data.BitString.Parity
import CslibFrontier.Foundations.Data.BitString.Threshold

/-!
# Tests for Karchmer–Wigderson protocol composition

Concrete witnesses for `CslibFrontier.Computability.Circuit.KarchmerWigdersonComposition`:

* Empty-block boundary cases (`k = 0` and `m = 0`), where no `KWProtocol (Fin 0)` exists and
  `Protocol.ecomplexity = ⊤`.
* Direct `Protocol.kwCompose` witnesses exercising both leaf-polarity branches (`q` on `id1 ⋄ g`
  and `q.swap` on `not1 ⋄ g`) with exact depth `p.depth + q.depth`.
* Exact tightness of `Boolean.ecomplexity_differsAt_blockCompose_le` on
  `parity (2 ^ a) ⋄ parity (2 ^ b)` via `Boolean.formulaDepth_eq_ecomplexity`, plus a concrete
  depth-4 protocol witness for `parity 2 ⋄ parity 2`.
* Monotone `Protocol.monotoneKWCompose` and `Monotone.exists_kwProtocol_comp` witnesses on
  `threshold 2 1 ⋄ threshold 2 2` (exact depth `p.depth + q.depth` and bound `≤ 2`), plus the
  non-monotone `⊤` branch of `Monotone.ecomplexity_exceedsAt_blockCompose_le`.
-/

namespace CslibFrontierTests.Computability.Circuit.KarchmerWigdersonComposition

open Cslib Cslib.BitString Cslib.Circuits Cslib.Communication
open scoped Cslib.Circuits

/-! ### Empty-block boundary witnesses (`m = 0`, `k = 0`) -/

-- When `k = 0` or `m = 0`, `Fin (m * k)` is empty, so no `KWProtocol (Fin (m * k))` exists and
-- `ecomplexity = ⊤`.
example {m k : ℕ} (f : BooleanFunction m) (g : BooleanFunction k) :
    Protocol.ecomplexity DiffersAt
        {x | (f ⋄ parity 0) x = true} {y | (f ⋄ parity 0) y = false} = ⊤ ∧
      Protocol.ecomplexity ExceedsAt
        {x | (parity 0 ⋄ g) x = true} {y | (parity 0 ⋄ g) y = false} = ⊤ := by
  have noZero : ∀ r : KWProtocol (Fin 0), False := fun r => by
    induction r with
    | output i => exact i.elim0
    | alice _ _ _ ih₀ _ | bob _ _ _ ih₀ _ => exact ih₀
  refine ⟨not_ne_iff.1 (Protocol.ecomplexity_ne_top_iff.not.2 fun ⟨r, _⟩ => noZero r),
    not_ne_iff.1 (Protocol.ecomplexity_ne_top_iff.not.2 fun ⟨r, _⟩ =>
      noZero (by simpa only [Nat.zero_mul] using r))⟩

/-! ### Direct `Protocol.kwCompose` leaf-polarity witnesses (`q` and `q.swap`) -/

-- Both leaf-polarity branches of `Protocol.kwCompose`:
-- * Positive (`id1 ⋄ threshold 2 1`): `kwCompose` runs `q` directly, depth `0 + q.depth`.
-- * Negative (`not1 ⋄ threshold 2 1`): every `x ∈ A` has `x 0 = false`, so `kwCompose` runs
--   `q.swap` and still achieves exact depth `0 + q.depth`.
example :
    let id1 : BooleanFunction 1 := fun x => x 0
    let not1 : BooleanFunction 1 := fun x => !x 0
    let p : KWProtocol (Fin 1) := .output 0
    ∃ q : KWProtocol (Fin 2),
      (Protocol.kwCompose (threshold 2 1) p q {x | id1 x = true}).Solves DiffersAt
        {x | (id1 ⋄ threshold 2 1) x = true} {y | (id1 ⋄ threshold 2 1) y = false} ∧
      (Protocol.kwCompose (threshold 2 1) p q {x | id1 x = true}).depth = q.depth ∧
      (Protocol.kwCompose (threshold 2 1) p q {x | not1 x = true}).Solves DiffersAt
        {x | (not1 ⋄ threshold 2 1) x = true} {y | (not1 ⋄ threshold 2 1) y = false} ∧
      (Protocol.kwCompose (threshold 2 1) p q {x | not1 x = true}).depth = q.depth := by
  intro id1 not1 p
  have hor : (Monotone.or (.input 0) (.input 1) : Formula Monotone.signature 2).Computes
      Monotone.interpretation (threshold 2 1) := fun x => by
    rw [threshold_one_right]
    cases hx0 : x 0 <;> cases hx1 : x 1 <;> simp [Fin.exists_fin_two, hx0, hx1]
  obtain ⟨q, hq, _⟩ := Monotone.exists_kwProtocol_of_computes hor
  have hqDiff : q.Solves DiffersAt
      {u | threshold 2 1 u = true} {v | threshold 2 1 v = false} :=
    hq.of_imp fun _ _ _ h => h.differsAt
  have hpId : p.Solves DiffersAt {x | id1 x = true} {y | id1 y = false} := by
    intro x hx y hy
    change x 0 ≠ y 0
    change x 0 = true at hx
    change y 0 = false at hy
    simp [hx, hy]
  have hpNot : p.Solves DiffersAt {x | not1 x = true} {y | not1 y = false} := by
    intro x hx y hy
    change x 0 ≠ y 0
    change (!x 0) = true at hx
    change (!y 0) = false at hy
    simp_all
  refine ⟨q, Protocol.solves_kwCompose hpId hqDiff, ?_, Protocol.solves_kwCompose hpNot hqDiff, ?_⟩
  · simp only [p, Protocol.depth_kwCompose, Protocol.depth_output, Nat.zero_add]
  · simp only [p, Protocol.depth_kwCompose, Protocol.depth_output, Nat.zero_add]

/-! ### Tightness via parity composition -/

-- Exact tightness of `Boolean.ecomplexity_differsAt_blockCompose_le` on powers of two via
-- `Boolean.formulaDepth_eq_ecomplexity`.
example (a b : ℕ) :
    Protocol.ecomplexity DiffersAt
        {x | (parity (2 ^ a) ⋄ parity (2 ^ b)) x = true}
        {y | (parity (2 ^ a) ⋄ parity (2 ^ b)) y = false} =
      Protocol.ecomplexity DiffersAt
        {x | parity (2 ^ a) x = true} {y | parity (2 ^ a) y = false} +
      Protocol.ecomplexity DiffersAt
        {u | parity (2 ^ b) u = true} {v | parity (2 ^ b) v = false} := by
  have hpar : ∀ m k : ℕ, parity m ⋄ parity k = parity (m * k) := fun m k => by
    funext x
    simp only [BooleanFunction.blockCompose_apply, BitString.block_apply, parity, parityOn_eq_sum]
    rw [← Fintype.sum_prod_type']
    exact finProdFinEquiv.sum_comp x
  rw [← Boolean.formulaDepth_eq_ecomplexity, ← Boolean.formulaDepth_eq_ecomplexity,
    ← Boolean.formulaDepth_eq_ecomplexity, hpar, ← pow_add,
    Boolean.formulaDepth_parity_two_pow, Boolean.formulaDepth_parity_two_pow,
    Boolean.formulaDepth_parity_two_pow]
  norm_cast
  omega

-- Concrete non-monotone KW protocol witness via `Boolean.ecomplexity_differsAt_blockCompose_le`.
example : ∃ r : KWProtocol (Fin 4),
    r.Solves DiffersAt {x | (parity 2 ⋄ parity 2) x = true}
      {y | (parity 2 ⋄ parity 2) y = false} ∧ r.depth ≤ 4 := by
  have hle := Boolean.ecomplexity_differsAt_blockCompose_le (parity 2) (parity 2)
  rw [← Boolean.formulaDepth_eq_ecomplexity (parity 2)] at hle
  have h2 : Boolean.formulaDepth (parity 2) = 2 := by
    simpa using Boolean.formulaDepth_parity_two_pow 1
  rw [h2] at hle
  exact Protocol.ecomplexity_le_iff.1 (hle.trans (by norm_cast))

/-! ### Monotone KW composition witnesses -/

-- Concrete monotone KW protocol witness for `threshold 2 1 ⋄ threshold 2 2`: exact depth of
-- `Protocol.monotoneKWCompose` and existential composition via `Monotone.exists_kwProtocol_comp`.
example :
    (∃ (p q : KWProtocol (Fin 2)),
      (Protocol.monotoneKWCompose (threshold 2 2) p q).depth = p.depth + q.depth ∧
      (Protocol.monotoneKWCompose (threshold 2 2) p q).Solves ExceedsAt
        {x | (threshold 2 1 ⋄ threshold 2 2) x = true}
        {y | (threshold 2 1 ⋄ threshold 2 2) y = false}) ∧
    (∃ r : KWProtocol (Fin 4),
      r.Solves ExceedsAt {x | (threshold 2 1 ⋄ threshold 2 2) x = true}
        {y | (threshold 2 1 ⋄ threshold 2 2) y = false} ∧ r.depth ≤ 2) := by
  let or2F : Formula Monotone.signature 2 := Monotone.or (.input 0) (.input 1)
  let and2F : Formula Monotone.signature 2 := Monotone.and (.input 0) (.input 1)
  have hor : or2F.Computes Monotone.interpretation (threshold 2 1) := fun x => by
    rw [threshold_one_right]
    cases hx0 : x 0 <;> cases hx1 : x 1 <;> simp [or2F, Fin.exists_fin_two, hx0, hx1]
  have hand : and2F.Computes Monotone.interpretation (threshold 2 2) := fun x => by
    rw [threshold_self]
    cases hx0 : x 0 <;> cases hx1 : x 1 <;> simp [and2F, Fin.forall_fin_two, hx0, hx1]
  obtain ⟨p, hp, hdp⟩ := Monotone.exists_kwProtocol_of_computes hor
  obtain ⟨q, hq, hdq⟩ := Monotone.exists_kwProtocol_of_computes hand
  obtain ⟨r, hr, hdr⟩ := Monotone.exists_kwProtocol_comp hp hq
  have hd1 : or2F.depthWith Monotone.binaryCost = 1 := by
    simp [or2F, Monotone.binaryCost]
  have hd2 : and2F.depthWith Monotone.binaryCost = 1 := by
    simp [and2F, Monotone.binaryCost]
  exact ⟨⟨p, q, Protocol.depth_monotoneKWCompose _ p q, Protocol.solves_monotoneKWCompose hp hq⟩,
    ⟨r, hr, hdr.trans (by omega)⟩⟩

-- Non-monotone outer function (`parity 2`) exercises the `⊤` branch of
-- `Monotone.ecomplexity_exceedsAt_blockCompose_le`.
example :
    Protocol.ecomplexity ExceedsAt {x | (parity 2 ⋄ threshold 2 2) x = true}
        {y | (parity 2 ⋄ threshold 2 2) y = false} ≤
      Protocol.ecomplexity ExceedsAt {x | parity 2 x = true} {y | parity 2 y = false} +
        Protocol.ecomplexity ExceedsAt
          {u | threshold 2 2 u = true} {v | threshold 2 2 v = false} :=
  Monotone.ecomplexity_exceedsAt_blockCompose_le (parity 2) (threshold 2 2)

end CslibFrontierTests.Computability.Circuit.KarchmerWigdersonComposition
