/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# Circular Modular-Window Index Recovery

This module provides pure natural-number arithmetic for bijective residue indexing on a sliding
length-`M` interval `[base, base + M)`:

* `Cslib.DataStructure.circOffset M base c` computes the unique offset `t ∈ [0, M)` such that
  `(base + t) % M = c` (when `c < M`), returning `0` when `M = 0`.
* `Cslib.DataStructure.denseOfCirc M base c` recovers the unique coordinate `d ∈ [base, base + M)`
  with `d % M = c` (returning `base` when `M = 0`, matching `base + circOffset M base c`).

These pure identities are shared by
`CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinct.Compaction` and
`CslibFrontier.DataStructure.WordRAM.Resizable.IncrementalRebuild` without
introducing data-structure-specific dependencies.

## Main definitions

* `Cslib.DataStructure.circOffset`: modular forward offset `(c + M - base % M) % M` from `base`
  modulo `M` (`0` when `M = 0`).
* `Cslib.DataStructure.denseOfCirc`: unique index in `[base, base + M)` matching residue `c`
  modulo `M` (`base` when `M = 0`).

## Main results

* `circOffset_lt`, `denseOfCirc_ge`, `denseOfCirc_lt`: range bounds on `circOffset` and
  `denseOfCirc`.
* `denseOfCirc_mod`, `add_circOffset_mod`, `denseOfCirc_mod_self`, `denseOfCirc_eq_self_iff`,
  `circOffset_mod_self`, `circOffset_add_mod`: round-trip inversion between `[base, base + M)` and
  residues modulo `M`.
* `mod_inj_of_range`: injectivity of `· % M` on any half-open interval `[L, L + M)`.
* `denseOfCirc_succ_of_ne_mod`, `denseOfCirc_pred_of_lt`: window-base shift invariance for
  residues not leaving `[b, b + M)`.
-/

public section

namespace Cslib.DataStructure

/-- Modular forward offset `t ∈ [0, M)` from `base` to residue `c` modulo `M`, returning `0` when
`M = 0`. For `c < M`, `t = d - base` where `d` is the unique index in `[base, base + M)` with
`d % M = c`. -/
@[expose] def circOffset (M base c : ℕ) : ℕ :=
  if M = 0 then 0 else (c + M - base % M) % M

/-- Recover the unique `d ∈ [base, base + M)` with `d % M = c` (for `c < M`), returning `base`
when `M = 0`. -/
@[expose] def denseOfCirc (M base c : ℕ) : ℕ :=
  if M = 0 then base else base + (c + M - base % M) % M

/-- `denseOfCirc M base c` equals `base + circOffset M base c`. -/
theorem denseOfCirc_eq_add_circOffset (M base c : ℕ) :
    denseOfCirc M base c = base + circOffset M base c := by
  unfold denseOfCirc circOffset
  split_ifs <;> omega

/-- `circOffset M base c` lies strictly below `M` whenever `0 < M`. -/
theorem circOffset_lt {M base c : ℕ} (hM : 0 < M) : circOffset M base c < M := by
  unfold circOffset
  rw [ite_eq_right hM.ne']
  exact Nat.mod_lt _ hM

/-- `denseOfCirc M b c` is always at least `b`. -/
theorem denseOfCirc_ge (M b c : ℕ) : b ≤ denseOfCirc M b c := by
  rw [denseOfCirc_eq_add_circOffset]
  exact Nat.le_add_right _ _

/-- `denseOfCirc M b c` lies strictly below `b + M` whenever `0 < M`. -/
theorem denseOfCirc_lt {M b c : ℕ} (hM : 0 < M) : denseOfCirc M b c < b + M := by
  rw [denseOfCirc_eq_add_circOffset]
  exact Nat.add_lt_add_left (circOffset_lt hM) b

/-- `denseOfCirc M base c` has residue `c` modulo `M` for `c < M`. -/
theorem denseOfCirc_mod {M base c : ℕ} (hc : c < M) :
    denseOfCirc M base c % M = c := by
  have hM : 0 < M := Nat.zero_lt_of_lt hc
  unfold denseOfCirc
  have hsplit : base + (c + M - base % M) = c + M * (base / M + 1) := by
    have := Nat.div_add_mod base M
    have := Nat.mod_lt base hM
    rw [Nat.mul_add, Nat.mul_one]
    omega
  rw [ite_eq_right hM.ne', Nat.add_mod_mod, hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]

/-- Adding `circOffset M base c` to `base` recovers residue `c` modulo `M` for `c < M`. -/
theorem add_circOffset_mod {M base c : ℕ} (hc : c < M) :
    (base + circOffset M base c) % M = c := by
  rw [← denseOfCirc_eq_add_circOffset]
  exact denseOfCirc_mod hc

/-- `denseOfCirc M base (d % M) = d` for every `d ∈ [base, base + M)`. -/
theorem denseOfCirc_mod_self {M base d : ℕ} (hlo : base ≤ d) (hhi : d < base + M) :
    denseOfCirc M base (d % M) = d := by
  have hM : 0 < M := by omega
  set x := denseOfCirc M base (d % M)
  have hx_lo : base ≤ x := denseOfCirc_ge M base (d % M)
  have hx_hi : x < base + M := denseOfCirc_lt hM
  have hmod : x % M = d % M := denseOfCirc_mod (Nat.mod_lt d hM)
  have hx_div := Nat.div_add_mod x M
  have hd_div := Nat.div_add_mod d M
  have hle {a b : ℕ} (hab : M * a < M * b + M) : a ≤ b :=
    Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left (a := M) (Nat.mul_succ M b ▸ hab))
  have h1 : x / M ≤ d / M := hle (by omega)
  have h2 : d / M ≤ x / M := hle (by omega)
  rw [← hx_div, ← hd_div, Nat.le_antisymm h1 h2, hmod]

/-- `circOffset M base (d % M) = d - base` for every `d ∈ [base, base + M)`. -/
theorem circOffset_mod_self {M base d : ℕ} (hlo : base ≤ d) (hhi : d < base + M) :
    circOffset M base (d % M) = d - base := by
  have h := denseOfCirc_mod_self hlo hhi
  rw [denseOfCirc_eq_add_circOffset] at h
  omega

/-- Recover offset `t < M` from the circular ring slot `(base + t) % M`. -/
theorem circOffset_add_mod {M base t : ℕ} (ht : t < M) :
    circOffset M base ((base + t) % M) = t := by
  have h := circOffset_mod_self (M := M) (base := base) (d := base + t)
    (Nat.le_add_right base t) (Nat.add_lt_add_left ht base)
  omega

/-- Equivalence `denseOfCirc M b c = d ↔ c = d % M` on `[b, b + M)` for `c < M`. -/
theorem denseOfCirc_eq_self_iff {M b c d : ℕ} (hc : c < M) (hlo : b ≤ d) (hhi : d < b + M) :
    denseOfCirc M b c = d ↔ c = d % M :=
  ⟨fun heq => by rw [← heq, denseOfCirc_mod hc], fun h => h ▸ denseOfCirc_mod_self hlo hhi⟩

/-- Modulo `M` is injective on any half-open interval `[L, L + M)` of length `M`. -/
theorem mod_inj_of_range {M L a b : ℕ}
    (ha_lo : L ≤ a) (ha_hi : a < L + M) (hb_lo : L ≤ b) (hb_hi : b < L + M)
    (heq : a % M = b % M) : a = b :=
  (denseOfCirc_mod_self ha_lo ha_hi).symm.trans (heq ▸ denseOfCirc_mod_self hb_lo hb_hi)

/-- Incrementing the window base from `b` to `b + 1` preserves `denseOfCirc M b c` whenever
`c < M` and `c ≠ b % M`. -/
theorem denseOfCirc_succ_of_ne_mod {M b c : ℕ} (hc : c < M) (hne : c ≠ b % M) :
    denseOfCirc M (b + 1) c = denseOfCirc M b c := by
  have hM : 0 < M := Nat.zero_lt_of_lt hc
  set d := denseOfCirc M b c
  have hlo : b ≤ d := denseOfCirc_ge M b c
  have hhi : d < b + M := denseOfCirc_lt hM
  have hne_d : d ≠ b :=
    fun hd => hne ((denseOfCirc_eq_self_iff hc (Nat.le_refl b) (by omega)).mp hd)
  rw [← denseOfCirc_mod (base := b) hc]
  exact denseOfCirc_mod_self (by omega) (by omega)

/-- Decrementing the window base from `b + 1` to `b` preserves `denseOfCirc` and excludes `b % M`
whenever `c < M` and `denseOfCirc M (b + 1) c < b + M`. -/
theorem denseOfCirc_pred_of_lt {M b c : ℕ} (hc : c < M)
    (hhi : denseOfCirc M (b + 1) c < b + M) :
    denseOfCirc M b c = denseOfCirc M (b + 1) c ∧ c ≠ b % M := by
  set d := denseOfCirc M (b + 1) c
  have hlo : b + 1 ≤ d := denseOfCirc_ge M (b + 1) c
  have heq : denseOfCirc M b c = d :=
    denseOfCirc_mod hc ▸ denseOfCirc_mod_self (by omega) hhi
  refine ⟨heq, fun hmod_b => ?_⟩
  have hdb : denseOfCirc M b c = b := hmod_b ▸ denseOfCirc_mod_self (Nat.le_refl b) (by omega)
  omega

end Cslib.DataStructure
