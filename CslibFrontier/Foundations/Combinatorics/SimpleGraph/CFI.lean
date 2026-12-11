/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Combinatorics/SimpleGraph/CFI.lean`)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.CFI.General

/-!
# Cai–Fürer–Immerman graphs over complete base graphs

This module specializes the general Cai–Fürer–Immerman construction of
`CslibFrontier.Foundations.Combinatorics.SimpleGraph.CFI.General` to the complete base graph
`K_m = (⊤ : SimpleGraph (Fin m))` ([CaiFurerImmerman1992], Section 6).

For a base vertex count `m` and a twist function `f : Fin m → ZMod 2`, `SimpleGraph.CFIVertex m f`
and `SimpleGraph.cfiGraph m f` are abbreviations for `CFIVertexOn (⊤ : SimpleGraph (Fin m)) f` and
`cfiGraphOn (⊤ : SimpleGraph (Fin m)) f`, so the general adjacency lemmas, vertex supports,
`Fintype` / `DecidableEq` / `DecidableRel` instances, and edge- and walk-twist isomorphisms
(`SimpleGraph.cfiFlipIsoOn`, `SimpleGraph.cfiSingleFlipIsoOn`) apply directly.

* **Isomorphism classification.** Specializing `SimpleGraph.nonempty_iso_cfiGraphOn_iff_sum_eq` to
  the connected graph `⊤ : SimpleGraph (Fin m)` shows that for `3 ≤ m`, `cfiGraph m f` and
  `cfiGraph m g` are isomorphic if and only if `∑ v, f v = ∑ v, g v`
  (`SimpleGraph.nonempty_iso_cfiGraph_iff_sum_eq`, [CaiFurerImmerman1992], Section 6).
* **Even and odd lower-bound family.** Setting `m = 2 * k + 4` gives the non-isomorphic pair
  `SimpleGraph.cfiEven k` (`f = 0`) and `SimpleGraph.cfiOdd k` (`f = Pi.single 0 1`) used in
  `CslibFrontier.Logics.FirstOrder.FiniteVariable.CFI`. Using `K_{2k + 4}` avoids degree-`3`
  expanders at the cost of `O(k · 2^{2k})` vertices rather than `O(k)`.

## Main definitions

* `SimpleGraph.CFIVertex`: vertices of the CFI graph over `K_m` with twist `f : Fin m → ZMod 2`,
  abbreviating `CFIVertexOn (⊤ : SimpleGraph (Fin m)) f`.
* `SimpleGraph.cfiGraph`: the uncolored simple CFI graph on `CFIVertex m f`, abbreviating
  `cfiGraphOn (⊤ : SimpleGraph (Fin m)) f`.
* `SimpleGraph.cfiEven`, `SimpleGraph.cfiOdd`: the even (`f = 0`) and odd (`f = Pi.single 0 1`) CFI
  graphs over `K_{2k + 4}`.

## Main results

* `SimpleGraph.isEmpty_iso_cfiGraph_of_sum_ne`, `SimpleGraph.not_nonempty_iso_cfiGraph_of_sum_ne`,
  `SimpleGraph.nonempty_iso_cfiGraph_iff_sum_eq`: `cfiGraph m f` and `cfiGraph m g` (`3 ≤ m`) are
  isomorphic iff `∑ v, f v = ∑ v, g v`.
* `SimpleGraph.isEmpty_iso_cfiEven_cfiOdd`, `SimpleGraph.not_nonempty_iso_cfiEven_cfiOdd`:
  `cfiEven k` and `cfiOdd k` are non-isomorphic for every `k : ℕ`.

## References

* [J.-Y. Cai, M. Fürer, N. Immerman, *An optimal lower bound on the number of variables for graph
  identification*][CaiFurerImmerman1992], Section 6.
-/

public section

namespace SimpleGraph

/-- Vertices of the uncolored Cai–Fürer–Immerman graph over `K_m` with twist `f : Fin m → ZMod 2`,
specializing `SimpleGraph.CFIVertexOn` to `⊤ : SimpleGraph (Fin m)`. -/
abbrev CFIVertex (m : ℕ) (f : Fin m → ZMod 2) : Type :=
  CFIVertexOn (⊤ : SimpleGraph (Fin m)) f

instance {n : ℕ} {f : Fin (n + 2) → ZMod 2} : Inhabited (CFIVertex (n + 2) f) :=
  ⟨.apex s(0, 1) Fin.zero_ne_one⟩

/-- The uncolored Cai–Fürer–Immerman simple graph over `K_m` with twist `f : Fin m → ZMod 2`,
specializing `SimpleGraph.cfiGraphOn` to `⊤ : SimpleGraph (Fin m)`. -/
abbrev cfiGraph (m : ℕ) (f : Fin m → ZMod 2) : SimpleGraph (CFIVertex m f) :=
  cfiGraphOn (⊤ : SimpleGraph (Fin m)) f

/-- The even Cai–Fürer–Immerman graph at dimension `k`: `cfiGraph (2 * k + 4) 0`. -/
abbrev cfiEven (k : ℕ) : SimpleGraph (CFIVertex (2 * k + 4) 0) :=
  cfiGraph (2 * k + 4) 0

/-- The odd Cai–Fürer–Immerman graph at dimension `k`: `cfiGraph (2 * k + 4) (Pi.single 0 1)`. -/
abbrev cfiOdd (k : ℕ) : SimpleGraph (CFIVertex (2 * k + 4) (Pi.single 0 1)) :=
  cfiGraph (2 * k + 4) (Pi.single 0 1)

/-! ### Exact isomorphism classification by parity sum -/

section NonIsomorphism

variable {m : ℕ}

/-- **Cai–Fürer–Immerman non-isomorphism** ([CaiFurerImmerman1992], Section 6): when `3 ≤ m` and
`∑ v, f v ≠ ∑ v, g v`, `cfiGraph m f` and `cfiGraph m g` have no graph isomorphism. -/
theorem isEmpty_iso_cfiGraph_of_sum_ne (hm : 3 ≤ m) {f g : Fin m → ZMod 2}
    (hsum : ∑ v, f v ≠ ∑ v, g v) : IsEmpty (cfiGraph m f ≃g cfiGraph m g) := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  exact isEmpty_iso_cfiGraphOn_of_sum_ne connected_top hsum

/-- `¬ Nonempty` form of `SimpleGraph.isEmpty_iso_cfiGraph_of_sum_ne`. -/
theorem not_nonempty_iso_cfiGraph_of_sum_ne (hm : 3 ≤ m) {f g : Fin m → ZMod 2}
    (hsum : ∑ v, f v ≠ ∑ v, g v) : ¬ Nonempty (cfiGraph m f ≃g cfiGraph m g) :=
  fun ⟨φ⟩ => (isEmpty_iso_cfiGraph_of_sum_ne hm hsum).false φ

/-- **Cai–Fürer–Immerman isomorphism classification** ([CaiFurerImmerman1992], Section 6): for
`3 ≤ m`, `cfiGraph m f` and `cfiGraph m g` are isomorphic if and only if their twist functions have
the same `ZMod 2`-sum. -/
theorem nonempty_iso_cfiGraph_iff_sum_eq (hm : 3 ≤ m) {f g : Fin m → ZMod 2} :
    Nonempty (cfiGraph m f ≃g cfiGraph m g) ↔ ∑ v, f v = ∑ v, g v := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  exact nonempty_iso_cfiGraphOn_iff_sum_eq connected_top

/-- `cfiEven k` and `cfiOdd k` have no graph isomorphism for any `k : ℕ`. -/
theorem isEmpty_iso_cfiEven_cfiOdd (k : ℕ) : IsEmpty (cfiEven k ≃g cfiOdd k) := by
  refine isEmpty_iso_cfiGraph_of_sum_ne (by omega) ?_
  simp only [Pi.zero_apply, Finset.sum_const_zero, Fintype.sum_pi_single']
  decide

/-- `¬ Nonempty` form of `SimpleGraph.isEmpty_iso_cfiEven_cfiOdd`. -/
theorem not_nonempty_iso_cfiEven_cfiOdd (k : ℕ) : ¬ Nonempty (cfiEven k ≃g cfiOdd k) :=
  fun ⟨φ⟩ => (isEmpty_iso_cfiEven_cfiOdd k).false φ

end NonIsomorphism

end SimpleGraph
