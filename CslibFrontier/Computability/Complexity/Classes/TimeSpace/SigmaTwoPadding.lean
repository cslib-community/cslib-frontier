/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Padding.Language
public import CslibFrontier.Computability.Complexity.Classes.Time.SigmaTwo
public import CslibFrontier.Init
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.NondeterministicPolynomial
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Slowdown
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolynomialPadding
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.Linarith

/-!
# Polynomial padding and collapse contradiction for `Σ₂TIME`

Transfers a polynomial-time collapse `Σ₂TIME((n + 1) ^ b) ⊆ Σ₂TIME((n + 1) ^ a)` (`2 ≤ a`)
upward by any multiplier `k` with zero degree loss:
`Σ₂TIME((n + 1) ^ (b * k)) ⊆ Σ₂TIME((n + 1) ^ (a * k))`
(`Cslib.Complexity.SigmaTwoTIME_pow_mul_subset_of_subset`).

Unlike `Cslib.Complexity.NTIME_pow_mul_subset_of_subset`, `Σ₂TIME` accepts every certificate length
above its threshold, so neither padding nor unpadding needs a unary rounded-power clock and the
degree is preserved exactly for `a ≥ 2` (and unpadding holds for all `a` at degree
`max (a * k) (k + 1)`). Iterating this transfer collapses every polynomial degree
`Σ₂TIME((n + 1) ^ d)` down to a fixed degree; combined with a deterministic simulation
`NTIME(n) ⊆ DTIME(t)` and the slowdown lemma `SigmaTwoTIME_succ_pow_subset_NTIME_succ_pow`, this
yields a contradiction with `NTIME_succ_pow_ssubset_NTIME_succ_pow`
(`Cslib.Complexity.SigmaTwoTIME_collapse_contradiction`) for any `B < A` with `2 ≤ A`, without
requiring a separate `Σ₂` time hierarchy theorem.

## Main results

* `Cslib.Complexity.polynomialPadded_mem_SigmaTwoTIME`: padding into `Σ₂TIME`.
* `Cslib.Complexity.mem_SigmaTwoTIME_of_polynomialPadded_mem`: unpadding out of `Σ₂TIME`.
* `Cslib.Complexity.SigmaTwoTIME_pow_mul_subset_of_subset`: degree-preserving padding transfer.
* `Cslib.Complexity.SigmaTwoTIME_collapse_contradiction`: any strict polynomial `Σ₂TIME` collapse
  with `2 ≤ A` contradicts `NTIME(n) ⊆ DTIME(t)` for polynomially bounded `t`.
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

/-- **Padding into `Σ₂TIME`.** If `A ∈ Σ₂TIME((n + 1) ^ (b * k))` with `2 ≤ b`, then
`polynomialPadded A k ∈ Σ₂TIME((n + 1) ^ b)`. -/
theorem polynomialPadded_mem_SigmaTwoTIME {A : Set (List Bool)} {b k : ℕ} (hb : 2 ≤ b)
    (hA : A ∈ SigmaTwoTIME encBits (fun n => (n + 1) ^ (b * k))) :
    polynomialPadded A k ∈ SigmaTwoTIME encBits (fun n => (n + 1) ^ b) := by
  obtain ⟨V, c, hV, hc⟩ := mem_SigmaTwoTIME_iff.mp hA
  let guard (x : List Bool) : Bool := decide (((undelimit x).length + 1) ^ k ≤ x.length)
  let V' (p : List Bool × (List Bool × List Bool)) : Bool :=
    if guard p.1 then V (undelimit p.1, p.2) else false
  have hfst := ComputableInO.fst encBits (encProd encBits encBits)
  have hsnd := ComputableInO.snd encBits (encProd encBits encBits)
  have hguard := (computableInO_polynomialPaddingGuard k).comp hfst
  have hpair := (ComputableInO.undelimit.comp hfst).prod hsnd
  have hV' := hguard.ite (hV.comp hpair)
    (ComputableInO.const (encIn := encProd encBits (encProd encBits encBits)) (encMid := encBool)
      false)
  refine mem_SigmaTwoTIME_of_time_le (V := V') (c := c + 1) (K := 64) hV'
    (fun x L hL u v hu hv => ?_) (fun x L hL => ?_)
  · set n := x.length
    have hsq : (n + 1) ^ 2 ≤ (n + 1) ^ b := Nat.pow_le_pow_right (by omega) hb
    have hunf : (undelimit x).length ≤ n := length_undelimit_le x
    have hL_ge : (n + 1) ^ b ≤ L := by
      have : (n + 1) ^ b ≤ (c + 1) * (n + 1) ^ b + (c + 1) := by nlinarith
      exact this.trans hL
    have hlen_in : L ≤ (encCertTriple encBits (x, u, v)).length := by
      enc_len [encCertTriple, hu, hv]
    have hn_le : n ≤ (encCertTriple encBits (x, u, v)).length := by
      enc_len [encCertTriple]
    have hpair_le : (encCertTriple encBits (undelimit x, u, v)).length ≤
        (encCertTriple encBits (x, u, v)).length := by
      enc_len [encCertTriple]
    dsimp only [Function.comp_apply, encCertTriple] at hlen_in hn_le hpair_le ⊢
    simp only [encBits_apply] at hL hL_ge ⊢
    split_ifs <;> omega
  · rw [mem_polynomialPadded_iff]
    by_cases hg : ((undelimit x).length + 1) ^ k ≤ x.length
    · simp only [V', guard, hg, decide_true, ↓reduceIte, true_and]
      have hpow : ((undelimit x).length + 1) ^ (b * k) ≤ (x.length + 1) ^ b := by
        calc ((undelimit x).length + 1) ^ (b * k)
            = (((undelimit x).length + 1) ^ k) ^ b := by rw [← pow_mul, Nat.mul_comm]
          _ ≤ (x.length + 1) ^ b := Nat.pow_le_pow_left (by omega) b
      have hL' : c * ((undelimit x).length + 1) ^ (b * k) + c ≤ L := by
        simp only [encBits_apply] at hL
        have h1 := Nat.mul_le_mul_left c hpow
        have h2 : c * (x.length + 1) ^ b ≤ (c + 1) * (x.length + 1) ^ b :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      exact hc (undelimit x) L (by simpa only [encBits_apply] using hL')
    · simp only [V', guard, hg, decide_false, Bool.false_eq_true, ↓reduceIte, false_and, false_iff,
        not_exists, not_and]
      intro u _ h
      have := h (List.replicate L false) List.length_replicate
      cases this

/-- **Unpadding out of `Σ₂TIME`.** If `polynomialPadded A k ∈ Σ₂TIME((n + 1) ^ a)` with `1 ≤ k`,
then `A ∈ Σ₂TIME((n + 1) ^ max (a * k) (k + 1))`. When `2 ≤ a`, `max (a * k) (k + 1) = a * k`. -/
theorem mem_SigmaTwoTIME_of_polynomialPadded_mem {A : Set (List Bool)} {a k : ℕ} (hk : 1 ≤ k)
    (hB : polynomialPadded A k ∈ SigmaTwoTIME encBits (fun n => (n + 1) ^ a)) :
    A ∈ SigmaTwoTIME encBits (fun n => (n + 1) ^ max (a * k) (k + 1)) := by
  obtain ⟨V, c, hV, hc⟩ := mem_SigmaTwoTIME_iff.mp hB
  let d : ℕ := max (a * k) (k + 1)
  let R (y : List Bool) : ℕ := 2 ^ (k * Nat.size (y.length + 1))
  let pad (y : List Bool) : List Bool := delimit y ++ List.replicate (R y) true
  let V' (p : List Bool × (List Bool × List Bool)) : Bool := V (pad p.1, p.2)
  have hpad_ub (y : List Bool) : (pad y).length + 1 ≤ 3 * 2 ^ k * (y.length + 1) ^ k := by
    have h1 : y.length + 1 ≤ (y.length + 1) ^ k := Nat.le_self_pow (by omega) _
    have h2 : (pad y).length = 2 * y.length + 1 + R y := by
      simp only [pad, List.length_append, length_delimit, List.length_replicate]
    have h3 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have h4 : R y ≤ 2 ^ k * (y.length + 1) ^ k := (polynomialPaddingPower_bounds k y.length).2
    nlinarith
  have hpow_pad (y : List Bool) :
      ((pad y).length + 1) ^ a ≤ (3 * 2 ^ k) ^ a * (y.length + 1) ^ d := by
    calc ((pad y).length + 1) ^ a
        ≤ (3 * 2 ^ k * (y.length + 1) ^ k) ^ a := Nat.pow_le_pow_left (hpad_ub y) a
      _ = (3 * 2 ^ k) ^ a * (y.length + 1) ^ (a * k) := by
          rw [mul_pow, ← pow_mul, Nat.mul_comm k a]
      _ ≤ (3 * 2 ^ k) ^ a * (y.length + 1) ^ d :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _))
  have hfst := ComputableInO.fst encBits (encProd encBits encBits)
  have hsnd := ComputableInO.snd encBits (encProd encBits encBits)
  have hV' := hV.comp (((computableInO_roundedPolynomialPadding hk).comp hfst).prod hsnd)
  let c' : ℕ := c * (3 * 2 ^ k) ^ a + 3 * 2 ^ k + c + 1
  refine mem_SigmaTwoTIME_of_time_le (V := V') (c := c') (K := 64) hV'
    (fun y L hL u v hu hv => ?_) (fun y L hL => ?_)
  · have hpow_k1 : (y.length + 1) ^ (k + 1) ≤ (y.length + 1) ^ d :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)
    have hpow_k : (y.length + 1) ^ k ≤ (y.length + 1) ^ d :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
    have hpad_le_L : (pad y).length ≤ L :=
      ((Nat.le_succ _).trans (hpad_ub y)).trans
        (((Nat.mul_le_mul (by dsimp only [c']; omega) hpow_k).trans (Nat.le_add_right _ _)).trans
          hL)
    have hk1_le_L : (y.length + 1) ^ (k + 1) ≤ L :=
      hpow_k1.trans (((Nat.le_mul_of_pos_left _ (by dsimp only [c']; omega)).trans
        (Nat.le_add_right _ _)).trans hL)
    have hL_le : L ≤ (encCertTriple encBits (y, u, v)).length := by
      enc_len [encCertTriple, hu, hv]
    have huv_le : (encProd encBits encBits (u, v)).length ≤
        (encCertTriple encBits (y, u, v)).length := by
      enc_len [encCertTriple]
    have hpad_eq : (delimit y ++ List.replicate (2 ^ (k * (y.length + 1).size)) true).length =
        (pad y).length := rfl
    enc_len [Function.comp_apply, encCertTriple, hpad_eq] at hL_le huv_le ⊢
  · have hL' : c * ((pad y).length + 1) ^ a + c ≤ L := by
      have h1 := Nat.mul_le_mul_left c (hpow_pad y)
      rw [← Nat.mul_assoc] at h1
      have h2 : c * (3 * 2 ^ k) ^ a ≤ c' := by dsimp only [c']; omega
      have h3 : c ≤ c' := by dsimp only [c']; omega
      exact (Nat.add_le_add (h1.trans (Nat.mul_le_mul_right _ h2)) h3).trans hL
    exact (delimit_append_replicate_mem_polynomialPadded_iff
      (polynomialPaddingPower_bounds k y.length).1).symm.trans
      (hc (pad y) L (by simpa only [encBits_apply] using hL'))

/-- **Exact polynomial padding transfer for `Σ₂TIME`.** A collapse
`Σ₂TIME((n + 1) ^ b) ⊆ Σ₂TIME((n + 1) ^ a)` with `2 ≤ a` scales up by any multiplier `k`:
`Σ₂TIME((n + 1) ^ (b * k)) ⊆ Σ₂TIME((n + 1) ^ (a * k))`. -/
theorem SigmaTwoTIME_pow_mul_subset_of_subset {a b k : ℕ} (ha : 2 ≤ a)
    (h : SigmaTwoTIME encBits (fun n => (n + 1) ^ b) ⊆
      SigmaTwoTIME encBits (fun n => (n + 1) ^ a)) :
    SigmaTwoTIME encBits (fun n => (n + 1) ^ (b * k)) ⊆
      SigmaTwoTIME encBits (fun n => (n + 1) ^ (a * k)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact subset_rfl
  rcases lt_or_ge b 2 with hb | hb
  · exact SigmaTwoTIME_mono fun n =>
      Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.mul_le_mul_right k (by omega))
  · intro A hA
    have hmax : max (a * k) (k + 1) = a * k := max_eq_left (by nlinarith)
    simpa only [hmax] using
      mem_SigmaTwoTIME_of_polynomialPadded_mem hk (h (polynomialPadded_mem_SigmaTwoTIME hb hA))

/-- **Zero-hierarchy contradiction from a strict polynomial `Σ₂TIME` collapse.** If
`Σ₂TIME((n + 1) ^ A) ⊆ Σ₂TIME((n + 1) ^ B)` for `B < A` with `2 ≤ A` and `NTIME(n) ⊆ DTIME(t')`
with polynomially bounded `t'`, then `False` — derived directly from `SigmaTwoTIME` padding,
`SigmaTwoTIME_succ_pow_subset_NTIME_succ_pow`, and `NTIME_succ_pow_ssubset_NTIME_succ_pow`. -/
theorem SigmaTwoTIME_collapse_contradiction {t' : ℕ → ℕ} {p q A B C : ℕ}
    (hN : NTIME encBits id ⊆ DTIME encBits t') (ht' : ∀ m, t' m ^ q ≤ C * (m + 1) ^ p)
    (hq : 0 < q) (hA : 2 ≤ A) (hBA : B < A)
    (hcol : SigmaTwoTIME encBits (fun n => (n + 1) ^ A) ⊆
      SigmaTwoTIME encBits (fun n => (n + 1) ^ B)) :
    False := by
  have ⟨A', B', hB', hBA', hcol'⟩ : ∃ A' B', 2 ≤ B' ∧ B' < A' ∧
      SigmaTwoTIME encBits (fun n => (n + 1) ^ A') ⊆
        SigmaTwoTIME encBits (fun n => (n + 1) ^ B') := by
    by_cases hB2 : 2 ≤ B
    · exact ⟨A, B, hB2, hBA, hcol⟩
    by_cases hA3 : 3 ≤ A
    · exact ⟨A, 2, le_rfl, by omega,
        hcol.trans (SigmaTwoTIME_mono fun n => Nat.pow_le_pow_right (Nat.succ_pos n) (by omega))⟩
    obtain rfl : A = 2 := by omega
    refine ⟨4, 3, by omega, by omega, fun L hL => ?_⟩
    have hpad : polynomialPadded L 2 ∈ SigmaTwoTIME encBits (fun n => (n + 1) ^ 1) :=
      (hcol.trans (SigmaTwoTIME_mono fun n => Nat.pow_le_pow_right (Nat.succ_pos n) (by omega)))
        (polynomialPadded_mem_SigmaTwoTIME (b := 2) (k := 2) le_rfl hL)
    exact mem_SigmaTwoTIME_of_polynomialPadded_mem (a := 1) (k := 2) (by omega) hpad
  let D : ℕ := A' * A'
  have hcollapse : ∀ d : ℕ, SigmaTwoTIME encBits (fun n => (n + 1) ^ d) ⊆
      SigmaTwoTIME encBits (fun n => (n + 1) ^ D) := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      by_cases hd : d ≤ D
      · exact SigmaTwoTIME_mono fun n => Nat.pow_le_pow_right (Nat.succ_pos n) hd
      · set k := d / A' + 1
        have hdk : d ≤ A' * k := by
          have hdiv := Nat.div_add_mod d A'
          have hmod := Nat.mod_lt d (by omega : 0 < A')
          dsimp only [k]
          nlinarith
        have hBk_lt : B' * k < d := by
          have hqA : A' ≤ d / A' := (Nat.le_div_iff_mul_le (by omega : 0 < A')).mpr
            (by dsimp only [D] at hd; omega)
          have hdiv := Nat.div_add_mod d A'
          have hB1 : B' + 1 ≤ A' := by omega
          have hmul : (B' + 1) * (d / A' + 1) ≤ A' * (d / A' + 1) := Nat.mul_le_mul_right _ hB1
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_add A', Nat.mul_one] at hmul
          dsimp only [k]
          omega
        exact (SigmaTwoTIME_mono fun n => Nat.pow_le_pow_right (Nat.succ_pos n) hdk).trans
          ((SigmaTwoTIME_pow_mul_subset_of_subset hB' hcol').trans (ih (B' * k) hBk_lt))
  let b_fin : ℕ := D * p + D + 1
  have hD_pos : 1 ≤ D := by dsimp only [D]; nlinarith
  have hDb : D ≤ b_fin := by dsimp only [b_fin]; omega
  have hDpq : D * p ≤ b_fin * q :=
    (show D * p ≤ b_fin by dsimp only [b_fin]; omega).trans (Nat.le_mul_of_pos_right _ hq)
  have hS2_N : SigmaTwoTIME encBits (fun n => (n + 1) ^ D) ⊆
      NTIME encBits (fun n => (n + 1) ^ b_fin) :=
    SigmaTwoTIME_succ_pow_subset_NTIME_succ_pow hN ht' hq hD_pos hDb hDpq
  have hN_sub : NTIME encBits (fun n => (n + 1) ^ (b_fin + 1)) ⊆
      NTIME encBits (fun n => (n + 1) ^ b_fin) :=
    NTIME_subset_SigmaTwoTIME.trans ((hcollapse (b_fin + 1)).trans hS2_N)
  exact (NTIME_succ_pow_ssubset_NTIME_succ_pow (by dsimp only [b_fin]; omega)
    (Nat.lt_succ_self b_fin)).not_subset hN_sub

end Cslib.Complexity
