/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.Multigraph
public import Mathlib.Data.ZMod.Basic

/-!
# Oriented `ZMod q` Multigraph Incidence Signs and Root-of-Unity Powers

Shared leaf module providing the oriented `ZMod q` multigraph incidence sign
`Cslib.Logic.PL.modQIncSign`, its canonical endpoint choice `Cslib.Logic.PL.modQEndpointPair`,
and the `ZMod q`-indexed root-of-unity power `Cslib.Logic.PL.zPow`, supporting modular counting
and Tseitin-style algebraic encodings over `ZMod q` [BussGrigorievImpagliazzoPitassi2001].

## Main definitions

* `Cslib.Logic.PL.modQEndpointPair`: arbitrary ordered endpoint pair for each edge of a multigraph.
* `Cslib.Logic.PL.modQIncSign`: skew-symmetric `ZMod q` incidence signs (`+1`, `-1`, or `0`).
* `Cslib.Logic.PL.zPow`: `ZMod q`-indexed power `ω ^ c.val` in a commutative ring.

## Main results

* `Cslib.Logic.PL.modQEndpointPair_spec`: `ends e = s((modQEndpointPair ends e).1, ...)`.
* `Cslib.Logic.PL.modQIncSign_eq_zero_of_isDiag`, `Cslib.Logic.PL.modQIncSign_eq_zero_of_notMem`,
  `Cslib.Logic.PL.modQIncSign_ne_zero_iff`, `Cslib.Logic.PL.sum_modQIncSign_eq_zero`,
  `Cslib.Logic.PL.modQIncSign_other_eq_neg`, `Cslib.Logic.PL.modQIncSign_fst_of_not_isDiag`,
  `Cslib.Logic.PL.modQIncSign_snd_of_not_isDiag`,
  `Cslib.Logic.PL.modQIncSign_eq_one_or_neg_one_of_mem`,
  `Cslib.Logic.PL.sum_modQIncSign_mul`: incidence-sign and coboundary identities.
* `Cslib.Logic.PL.zPow_zero`, `Cslib.Logic.PL.zPow_add`, `Cslib.Logic.PL.zPow_sum`:
  homomorphism laws for `zPow` when `ω ^ q = 1`.
-/

public section

namespace Cslib.Logic.PL

open Finset

/-! ### 1. Oriented `ZMod q` multigraph incidence signs -/

/-- Unordered endpoint pair chosen arbitrarily for each edge `e`. -/
noncomputable def modQEndpointPair {V E : Type*} (ends : E → Sym2 V) (e : E) : V × V :=
  Quot.out (ends e)

/-- `modQEndpointPair ends e` represents `ends e`. -/
theorem modQEndpointPair_spec {V E : Type*} (ends : E → Sym2 V) (e : E) :
    ends e = s((modQEndpointPair ends e).1, (modQEndpointPair ends e).2) :=
  (Quot.out_eq (ends e)).symm

/-- Oriented `ZMod q` incidence sign (`+1`, `-1`, or `0`) of edge `e` at vertex `v` in the
multigraph `ends : E → Sym2 V`. Self-loops and non-incident edges carry weight `0`, while every
non-loop edge receives opposite signs `+1` and `-1` at its two distinct endpoints. -/
noncomputable def modQIncSign (q : ℕ) {V E : Type*} [DecidableEq V]
    (ends : E → Sym2 V) (v : V) (e : E) : ZMod q :=
  let p := modQEndpointPair ends e
  if (ends e).IsDiag then 0
  else if v = p.1 then 1
  else if v = p.2 then -1
  else 0

/-- `modQIncSign` vanishes on self-loops. -/
theorem modQIncSign_eq_zero_of_isDiag (q : ℕ) {V E : Type*} [DecidableEq V]
    {ends : E → Sym2 V} (v : V) {e : E} (he : (ends e).IsDiag) :
    modQIncSign q ends v e = 0 := by
  simp [modQIncSign, he]

/-- `modQIncSign` vanishes on any vertex not incident to `e`. -/
theorem modQIncSign_eq_zero_of_notMem (q : ℕ) {V E : Type*} [DecidableEq V]
    {ends : E → Sym2 V} {v : V} {e : E} (hv : v ∉ ends e) :
    modQIncSign q ends v e = 0 := by
  have hs := modQEndpointPair_spec ends e
  rw [hs, Sym2.mem_iff, not_or] at hv
  simp [modQIncSign, hv.1, hv.2]

/-- For `2 ≤ q`, `modQIncSign q ends v e ≠ 0` iff `e ∈ Multigraph.incidence ends v`. -/
theorem modQIncSign_ne_zero_iff {q : ℕ} (hq : 2 ≤ q) {V E : Type*} [Fintype E] [DecidableEq V]
    (ends : E → Sym2 V) (v : V) (e : E) :
    modQIncSign q ends v e ≠ 0 ↔ e ∈ Multigraph.incidence ends v := by
  have : Fact (1 < q) := ⟨by omega⟩
  have h10 : (1 : ZMod q) ≠ 0 := by
    intro h
    have := congrArg ZMod.val h
    rw [ZMod.val_one, ZMod.val_zero] at this
    omega
  have hm10 : (-1 : ZMod q) ≠ 0 := neg_ne_zero.2 h10
  have hs := modQEndpointPair_spec ends e
  simp only [modQIncSign, Multigraph.mem_incidence, hs, Sym2.mem_iff]
  split_ifs with hd h1 h2
  · simp [hd]
  · exact ⟨fun _ => ⟨Or.inl h1, hd⟩, fun _ => h10⟩
  · exact ⟨fun _ => ⟨Or.inr h2, hd⟩, fun _ => hm10⟩
  · simp [h1, h2]

/-- The oriented `ZMod q` incidence signs of any edge sum to `0` across all vertices. -/
theorem sum_modQIncSign_eq_zero (q : ℕ) {V E : Type*} [Fintype V] [DecidableEq V]
    (ends : E → Sym2 V) (e : E) :
    ∑ v : V, modQIncSign q ends v e = 0 := by
  by_cases hd : (ends e).IsDiag
  · exact Finset.sum_eq_zero fun v _ => modQIncSign_eq_zero_of_isDiag q v hd
  · have hs := modQEndpointPair_spec ends e
    have hne : (modQEndpointPair ends e).1 ≠ (modQEndpointPair ends e).2 := by
      rw [hs, Sym2.mk_isDiag_iff] at hd
      exact hd
    calc ∑ v : V, modQIncSign q ends v e
        = modQIncSign q ends (modQEndpointPair ends e).1 e +
            modQIncSign q ends (modQEndpointPair ends e).2 e := by
          rw [← Finset.sum_subset (s₁ := {(modQEndpointPair ends e).1,
              (modQEndpointPair ends e).2}) (Finset.subset_univ _)]
          · rw [Finset.sum_pair hne]
          · intro v _ hv
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
            simp [modQIncSign, hd, hv.1, hv.2]
      _ = 1 + -1 := by simp [modQIncSign, hd, hne.symm]
      _ = 0 := add_neg_cancel 1

/-- On every non-loop edge `e` joining distinct vertices `v ≠ w`, the two incidence signs are
negatives of each other in `ZMod q`. -/
theorem modQIncSign_other_eq_neg (q : ℕ) {V E : Type*} [DecidableEq V]
    {ends : E → Sym2 V} {v w : V} {e : E} (hne : v ≠ w)
    (hv : v ∈ ends e) (hw : w ∈ ends e) :
    modQIncSign q ends w e = - modQIncSign q ends v e := by
  have hs := modQEndpointPair_spec ends e
  have hd : ¬ (ends e).IsDiag := by
    intro hd
    rw [hs, Sym2.mem_iff] at hv hw
    rw [hs, Sym2.mk_isDiag_iff] at hd
    rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;> simp_all
  have hne_ep : (modQEndpointPair ends e).1 ≠ (modQEndpointPair ends e).2 := by
    rw [hs, Sym2.mk_isDiag_iff] at hd; exact hd
  rw [hs, Sym2.mem_iff] at hv hw
  simp only [modQIncSign, hd, ↓reduceIte]
  rcases hv with rfl | rfl <;> rcases hw with h | h
  · exact absurd h.symm hne
  · subst h; simp [hne_ep.symm]
  · subst h; simp [hne_ep.symm]
  · exact absurd h.symm hne

/-- On a non-loop edge `e`, the first canonical endpoint has incidence sign `+1`. -/
theorem modQIncSign_fst_of_not_isDiag (q : ℕ) {V E : Type*} [DecidableEq V]
    (ends : E → Sym2 V) {e : E} (hne : ¬ (ends e).IsDiag) :
    modQIncSign q ends (modQEndpointPair ends e).1 e = 1 := by
  simp [modQIncSign, hne]

/-- On a non-loop edge `e`, the second canonical endpoint has incidence sign `-1`. -/
theorem modQIncSign_snd_of_not_isDiag (q : ℕ) {V E : Type*} [DecidableEq V]
    (ends : E → Sym2 V) {e : E} (hne : ¬ (ends e).IsDiag) :
    modQIncSign q ends (modQEndpointPair ends e).2 e = -1 := by
  have hne_ep : (modQEndpointPair ends e).1 ≠ (modQEndpointPair ends e).2 := by
    rwa [modQEndpointPair_spec ends e, Sym2.mk_isDiag_iff] at hne
  simp only [modQIncSign, hne, ↓reduceIte, hne_ep.symm]

/-- On a non-loop edge `e`, any incident vertex `v ∈ ends e` has incidence sign `1` or `-1`. -/
theorem modQIncSign_eq_one_or_neg_one_of_mem (q : ℕ) {V E : Type*} [DecidableEq V]
    {ends : E → Sym2 V} {v : V} {e : E} (hv : v ∈ ends e) (hnd : ¬ (ends e).IsDiag) :
    modQIncSign q ends v e = 1 ∨ modQIncSign q ends v e = -1 := by
  have hs := modQEndpointPair_spec ends e
  have hpne : (modQEndpointPair ends e).1 ≠ (modQEndpointPair ends e).2 := by
    rwa [hs, Sym2.mk_isDiag_iff] at hnd
  rw [hs, Sym2.mem_iff] at hv
  rcases hv with h1 | h2
  · left; simp [modQIncSign, hnd, h1]
  · by_cases h1 : v = (modQEndpointPair ends e).1
    · left; simp [modQIncSign, hnd, h1]
    · right; simp [modQIncSign, hnd, h2, hpne.symm]

/-- Evaluating the `ZMod q` coboundary of `u : V → ZMod q` on edge `e`. -/
theorem sum_modQIncSign_mul (q : ℕ) {V E : Type*} [Fintype V] [DecidableEq V]
    (ends : E → Sym2 V) (u : V → ZMod q) (e : E) :
    ∑ v : V, modQIncSign q ends v e * u v =
      if (ends e).IsDiag then 0
      else u (modQEndpointPair ends e).1 - u (modQEndpointPair ends e).2 := by
  by_cases hd : (ends e).IsDiag
  · simp only [hd, ↓reduceIte]
    exact Finset.sum_eq_zero fun v _ => by rw [modQIncSign_eq_zero_of_isDiag q v hd, zero_mul]
  · simp only [hd, ↓reduceIte]
    have hs := modQEndpointPair_spec ends e
    have hne : (modQEndpointPair ends e).1 ≠ (modQEndpointPair ends e).2 := by
      rwa [hs, Sym2.mk_isDiag_iff] at hd
    have hsub : ∑ v : V, modQIncSign q ends v e * u v =
        ∑ v ∈ ({(modQEndpointPair ends e).1, (modQEndpointPair ends e).2} : Finset V),
          modQIncSign q ends v e * u v := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      simp only [modQIncSign, hd, ↓reduceIte, hv.1, hv.2, zero_mul]
    rw [hsub, Finset.sum_pair hne]
    simp only [modQIncSign, hd, ↓reduceIte, one_mul, hne.symm, neg_mul, sub_eq_add_neg]

/-! ### 2. `ZMod q`-indexed root-of-unity powers -/

/-- `ZMod q`-indexed power `ω ^ c.val` in a commutative ring. -/
@[expose] def zPow {q : ℕ} {L : Type*} [CommRing L] (ω : L) (c : ZMod q) : L :=
  ω ^ c.val

/-- `zPow ω 0 = 1`. -/
theorem zPow_zero {q : ℕ} {L : Type*} [CommRing L] (ω : L) :
    zPow ω (0 : ZMod q) = 1 := by
  simp [zPow]

/-- Whenever `0 < q` and `ω ^ q = 1`, `zPow ω` converts `ZMod q` addition into multiplication. -/
theorem zPow_add {q : ℕ} (hq : 0 < q) {L : Type*} [CommRing L] {ω : L}
    (hω : ω ^ q = 1) (a b : ZMod q) : zPow ω (a + b) = zPow ω a * zPow ω b := by
  have : NeZero q := ⟨by omega⟩
  simp only [zPow, ZMod.val_add]
  have hdiv : a.val + b.val = q * ((a.val + b.val) / q) + (a.val + b.val) % q :=
    (Nat.div_add_mod (a.val + b.val) q).symm
  calc ω ^ ((a.val + b.val) % q)
      = 1 * ω ^ ((a.val + b.val) % q) := (one_mul _).symm
    _ = (ω ^ q) ^ ((a.val + b.val) / q) * ω ^ ((a.val + b.val) % q) := by
        rw [hω, one_pow]
    _ = ω ^ (q * ((a.val + b.val) / q) + (a.val + b.val) % q) := by
        rw [pow_add, pow_mul]
    _ = ω ^ (a.val + b.val) := by rw [← hdiv]
    _ = ω ^ a.val * ω ^ b.val := pow_add ω a.val b.val

/-- Whenever `0 < q` and `ω ^ q = 1`, `zPow ω` converts finite `ZMod q` sums into products. -/
theorem zPow_sum {q : ℕ} (hq : 0 < q) {ι L : Type*} [CommRing L] {ω : L}
    (hω : ω ^ q = 1) (s : Finset ι) (f : ι → ZMod q) :
    zPow ω (∑ i ∈ s, f i) = ∏ i ∈ s, zPow ω (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zPow_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, zPow_add hq hω, ih]

end Cslib.Logic.PL
