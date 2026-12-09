/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.PolynomialTime
public import CslibFrontier.Computability.Circuit.Boolean.Substitution
public import CslibFrontier.Computability.Complexity.Classes.EasyWitness.QuasiPoly.Structured
import CslibFrontier.Tactic.EncLen

/-!
# The hardness argument of Murray and Williams, Theorem 3.1

A language `L₁` whose slices are decided by a Merlin–Arthur protocol with advice cannot have small
circuits at both of two lengths `n` and `s₂ n`, for all large `n`: this is the lower-bound half of
the proof of [MurrayWilliams2018], Theorem 3.1, for an abstract structured `PSPACE`-hard language
`K` (`Cslib.Complexity.EasyWitness.QuasiPoly.Structured`) and an abstract diagonal language `Ld`
that is hard at every large length (`Cslib.Complexity.EasyWitness.QuasiPoly.padLen` and
`exists_padded_PSPACE_eventually_lt` provide one).

The advice at length `n` is the largest `ℓ ≤ s₂ n` such that `K` at length `ℓ` has a circuit of at
most `s₁ n` gates (`adviceLength`). When it is `s₂ n`, the protocol checks a circuit for `K` at
length `s₂ n` and decides `Ld` (`hbr₁`). Otherwise it decides `K` itself on the words whose
leading `true`s are stripped (`hbr₂`). Then:

* **Proposition 1.** At a large length where `L₁` has circuits of at most `s m` gates, the second
  branch runs, since otherwise `L₁` would agree with `Ld` there.
* **Lemma 3.1.** At such a length `m`, `K` has circuits of at most `s m + 2` gates at every length
  `ℓ ≤ m`. This is by induction on `ℓ`, using downward self-reducibility in circuit form
  (`Structured.exists_complexity_slice_succ_le`), which puts the circuit for `K` at length `ℓ + 1`
  below `s₁ m`, hence inside the advice, and then fixing `m - ℓ - 1` inputs of the circuit for
  `L₁` to `true`.
* **Conclusion.** Small circuits at `n` and at `s₂ n` make the advice at `n` equal to `s₂ n`,
  against Proposition 1 at `n`.

## Main definitions

* `Cslib.Complexity.EasyWitness.QuasiPoly.adviceLength`: the advice at a length.

## Main results

* `Cslib.Complexity.EasyWitness.QuasiPoly.Structured.exists_complexity_slice_succ_le`: downward
  self-reducibility in circuit form.
* `Cslib.Complexity.EasyWitness.QuasiPoly.eventually_lt_or_lt`: for all large `n`, `L₁` needs more
  than `s n` gates at length `n` or more than `s (s₂ n)` gates at length `s₂ n`.
* `Cslib.Complexity.EasyWitness.QuasiPoly.eventually_poly_lt_or_lt`: the same with a polynomial
  bound in place of `s`.

## References

* [C. D. Murray, R. R. Williams, *Circuit lower bounds for nondeterministic quasi-polytime: an
  easy witness lemma for NP and NQP*][MurrayWilliams2018], Theorem 3.1
-/

open Turing.MultiTapeTM Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Filter

public section

namespace Cslib.Complexity.EasyWitness.QuasiPoly

/-- The circuit form of downward self-reducibility of a structured language
([MurrayWilliams2018], Theorem 3.1): a circuit with `S` gates for `K` at length `ℓ` gives a
circuit with at most `d * (ℓ + S + 2) ^ d` gates for `K` at length `ℓ + 1`, for a constant `d`.
The polynomial-time `F` of `Structured.dsr` has circuits of polynomial size, and the encoded
circuit for length `ℓ` is fixed as part of its input. -/
theorem Structured.exists_complexity_slice_succ_le {K : Language Bool} (hK : Structured K) :
    ∃ d : ℕ, ∀ ℓ S : ℕ, complexity interpretation (single (K.slice ℓ)) ≤ S →
      complexity interpretation (single (K.slice (ℓ + 1))) ≤ d * (ℓ + S + 2) ^ d := by
  obtain ⟨F, hF, hdsr⟩ := hK.dsr
  obtain ⟨L, hL, hFL⟩ := PPoly.exists_of_polyTime hF
  obtain ⟨c, hc⟩ := mem_PPoly_iff_exists_mem_SIZE.mp hL
  refine ⟨c * 250 ^ c + 2 + 2 * c, fun ℓ S hS => ?_⟩
  obtain ⟨D, hD, hDS⟩ := complexity_le_iff.mp hS
  have hdsr' : ∀ (y : List Bool) (_ : 0 < y.length) (n : ℕ) (_ : n = y.length - 1)
      (D : Circuit signature n 1), D.Computes interpretation (single (K.slice n)) →
      (F (evalPrefix D, y) = true ↔ y ∈ K) := by
    intro y hy n hn D hD
    subst hn
    exact hdsr y hy D hD
  have hlen : (evalPrefix D).length ≤ 124 * (ℓ + S + 2) ^ 2 :=
    (length_evalPrefix_le_of_le (M := ℓ) le_rfl D hDS).trans (by
      rw [sq, ← mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))
  have hK1 : complexity interpretation (single (K.slice (ℓ + 1))) ≤
      complexity interpretation
        (single (L.slice ((delimit (evalPrefix D)).length + (ℓ + 1)))) + 2 := by
    refine complexity_le_of_append_take L (delimit (evalPrefix D)) (le_refl (ℓ + 1)) ?_
    intro r
    rw [Language.slice_eq_true_iff, List.take_of_length_le (by simp),
      ← hdsr' (List.ofFn r) (by simp) ℓ (by simp) D hD, hFL]
    simp
  have h3 : complexity interpretation
      (single (L.slice ((delimit (evalPrefix D)).length + (ℓ + 1)))) ≤
      c * ((delimit (evalPrefix D)).length + (ℓ + 1) + 1) ^ c :=
    hc ((delimit (evalPrefix D)).length + (ℓ + 1))
  have hulen : (delimit (evalPrefix D)).length ≤ 248 * (ℓ + S + 2) ^ 2 + 1 := by enc_len
  have hQ : ℓ + S + 2 ≤ (ℓ + S + 2) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hQ1 : 1 ≤ (ℓ + S + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hm : (delimit (evalPrefix D)).length + (ℓ + 1) + 1 ≤ 250 * (ℓ + S + 2) ^ 2 := by omega
  have hB : 1 ≤ (ℓ + S + 2) ^ (2 * c) := Nat.one_le_pow _ _ (by omega)
  calc complexity interpretation (single (K.slice (ℓ + 1)))
      ≤ c * ((delimit (evalPrefix D)).length + (ℓ + 1) + 1) ^ c + 2 := by omega
    _ ≤ c * (250 * (ℓ + S + 2) ^ 2) ^ c + 2 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left c (Nat.pow_le_pow_left hm c)) 2
    _ = c * 250 ^ c * (ℓ + S + 2) ^ (2 * c) + 2 := by rw [mul_pow, ← pow_mul]; ring
    _ ≤ (c * 250 ^ c + 2) * (ℓ + S + 2) ^ (2 * c) := by nlinarith
    _ ≤ (c * 250 ^ c + 2 + 2 * c) * (ℓ + S + 2) ^ (c * 250 ^ c + 2 + 2 * c) :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))

/-- The advice length ([MurrayWilliams2018], Theorem 3.1): the largest `ℓ ≤ s₂` such that `K` at
length `ℓ` has a circuit of at most `s₁` gates. -/
@[expose] noncomputable def adviceLength (K : Language Bool) (s₁ s₂ : ℕ) : ℕ :=
  Nat.findGreatest (fun ℓ => complexity interpretation (single (K.slice ℓ)) ≤ s₁) s₂

/-- The advice length is at most the bound `s₂` on it. -/
theorem adviceLength_le (K : Language Bool) (s₁ s₂ : ℕ) : adviceLength K s₁ s₂ ≤ s₂ :=
  Nat.findGreatest_le _

/-- A length `ℓ ≤ s₂` at which `K` has a circuit of at most `s₁` gates is within the advice
length. -/
private theorem le_adviceLength {K : Language Bool} {s₁ s₂ ℓ : ℕ} (hℓ : ℓ ≤ s₂)
    (h : complexity interpretation (single (K.slice ℓ)) ≤ s₁) : ℓ ≤ adviceLength K s₁ s₂ :=
  Nat.le_findGreatest hℓ h

/-- Stripping leading `true`s: prepending `true`s does not change the word after the leading
`true`s are dropped. -/
private theorem dropWhile_replicate_append (k : ℕ) (u : List Bool) :
    (List.replicate k true ++ u).dropWhile (· = true) = u.dropWhile (· = true) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ]

/-- Prepending `true`s to a word does not change its membership in a structured language. -/
theorem Structured.replicate_append_mem {K : Language Bool} (hK : Structured K) (k : ℕ)
    (u : List Bool) : List.replicate k true ++ u ∈ K ↔ u ∈ K := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [List.replicate_succ, hK.cons_true] using ih

/-- **The hardness argument of [MurrayWilliams2018], Theorem 3.1.** Let `K` be structured and
`Ld` hard against `s n` gates at all large `n`. Let `L₁` agree with `Ld` at length `n` when the
advice length is `s₂ n` (`hbr₁`), and with `K` on the words whose leading `true`s are stripped
(a word whose stripped part is longer than the advice is rejected) otherwise (`hbr₂`). Then for
all large `n`, `L₁` needs more than `s n` gates at length `n` or more than `s (s₂ n)` gates at
length `s₂ n`. -/
theorem eventually_lt_or_lt {K Ld L₁ : Language Bool} (hK : Structured K) {s s₁ s₂ : ℕ → ℕ}
    (hdiag : ∀ᶠ n in atTop, s n < complexity interpretation (single (Ld.slice n)))
    (hbr₁ : ∀ᶠ n in atTop, adviceLength K (s₁ n) (s₂ n) = s₂ n →
      ∀ y : List Bool, y.length = n → (y ∈ L₁ ↔ y ∈ Ld))
    (hbr₂ : ∀ᶠ n in atTop, adviceLength K (s₁ n) (s₂ n) < s₂ n → ∀ y : List Bool,
      y.length = n →
      (y ∈ L₁ ↔ (y.dropWhile (· = true)).length ≤ adviceLength K (s₁ n) (s₂ n) ∧ y ∈ K))
    (hs₂ : ∀ n, n ≤ s₂ n)
    (hs₁ : ∀ d : ℕ, ∀ᶠ m in atTop, d * (m + s m + 4) ^ d ≤ s₁ m)
    (hs₁₂ : ∀ n, s (s₂ n) + 2 ≤ s₁ n) :
    ∀ᶠ n in atTop, s n < complexity interpretation (single (L₁.slice n)) ∨
      s (s₂ n) < complexity interpretation (single (L₁.slice (s₂ n))) := by
  obtain ⟨d, hd⟩ := hK.exists_complexity_slice_succ_le
  -- Proposition 1: small circuits for `L₁` force the second branch.
  have prop1 : ∀ᶠ m in atTop, complexity interpretation (single (L₁.slice m)) ≤ s m →
      adviceLength K (s₁ m) (s₂ m) < s₂ m := by
    filter_upwards [hdiag, hbr₁] with m hm hbr hle
    by_contra hge
    have heq := le_antisymm (adviceLength_le K (s₁ m) (s₂ m)) (not_lt.mp hge)
    have hslice : L₁.slice m = Ld.slice m := by
      funext x
      rw [Bool.eq_iff_iff, Language.slice_eq_true_iff, Language.slice_eq_true_iff]
      exact hbr heq _ List.length_ofFn
    rw [hslice] at hle
    omega
  -- In the second branch, circuits for `L₁` give circuits for `K` at the lengths in the advice.
  have sub : ∀ m, (adviceLength K (s₁ m) (s₂ m) < s₂ m → ∀ y : List Bool, y.length = m →
        (y ∈ L₁ ↔ (y.dropWhile (· = true)).length ≤ adviceLength K (s₁ m) (s₂ m) ∧ y ∈ K)) →
      complexity interpretation (single (L₁.slice m)) ≤ s m →
      adviceLength K (s₁ m) (s₂ m) < s₂ m → ∀ ℓ, ℓ ≤ m → ℓ ≤ adviceLength K (s₁ m) (s₂ m) →
        complexity interpretation (single (K.slice ℓ)) ≤ s m + 2 := by
    intro m hbr hle hadv ℓ hℓm hℓa
    have key := complexity_le_of_append_take L₁ (List.replicate (m - ℓ) true)
      (P := ℓ) (Q := ℓ) le_rfl (f := K.slice ℓ) ?_
    · rw [List.length_replicate, Nat.sub_add_cancel hℓm] at key
      omega
    · intro r
      rw [Language.slice_eq_true_iff, List.take_of_length_le (by simp),
        hbr hadv _ (by simp [Nat.sub_add_cancel hℓm]), dropWhile_replicate_append,
        hK.replicate_append_mem]
      refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
      exact (List.length_dropWhile_le _ _).trans (hℓa.trans' (by simp))
  -- Lemma 3.1: bootstrapping from length `0` to length `m`.
  have lem : ∀ m, (adviceLength K (s₁ m) (s₂ m) < s₂ m → ∀ y : List Bool, y.length = m →
        (y ∈ L₁ ↔ (y.dropWhile (· = true)).length ≤ adviceLength K (s₁ m) (s₂ m) ∧ y ∈ K)) →
      d * (m + s m + 4) ^ d ≤ s₁ m →
      complexity interpretation (single (L₁.slice m)) ≤ s m →
      adviceLength K (s₁ m) (s₂ m) < s₂ m →
      ∀ ℓ, ℓ ≤ m → complexity interpretation (single (K.slice ℓ)) ≤ s m + 2 := by
    intro m hbr hs₁m hle hadv ℓ
    induction ℓ with
    | zero => exact fun _ => sub m hbr hle hadv 0 (Nat.zero_le _) (Nat.zero_le _)
    | succ ℓ ih =>
      intro hℓ
      have h2 := hd ℓ (s m + 2) (ih (by omega))
      have h3 : d * (ℓ + (s m + 2) + 2) ^ d ≤ s₁ m :=
        le_trans (Nat.mul_le_mul_left d (Nat.pow_le_pow_left (by omega) d)) hs₁m
      have h4 : ℓ + 1 ≤ adviceLength K (s₁ m) (s₂ m) :=
        le_adviceLength (by have := hs₂ m; omega) (h2.trans h3)
      exact sub m hbr hle hadv (ℓ + 1) hℓ h4
  have hgood := (hs₁ d).and (prop1.and hbr₂)
  filter_upwards [hgood, (tendsto_atTop_mono hs₂ tendsto_id).eventually hgood] with n hn hn'
  by_contra hcon
  obtain ⟨h1, h2⟩ := not_or.mp hcon
  rw [not_lt] at h1 h2
  have hK' := lem (s₂ n) hn'.2.2 hn'.1 h2 (hn'.2.1 h2) (s₂ n) le_rfl
  have hadv : adviceLength K (s₁ n) (s₂ n) = s₂ n :=
    le_antisymm (adviceLength_le _ _ _)
      (le_adviceLength le_rfl (hK'.trans (by have := hs₁₂ n; omega)))
  have := hn.2.1 h1
  omega

/-- **The hardness argument of [MurrayWilliams2018], Theorem 3.1, for polynomial bounds.** If
`s` also exceeds every polynomial `C * (n + 1) ^ e` at all large `n`, then for all large `n`,
`L₁` needs more than `C * (n + 1) ^ e` gates at length `n` or more than
`C * (s₂ n + 1) ^ e` gates at length `s₂ n`. -/
theorem eventually_poly_lt_or_lt {K Ld L₁ : Language Bool} (hK : Structured K)
    {s s₁ s₂ : ℕ → ℕ}
    (hdiag : ∀ᶠ n in atTop, s n < complexity interpretation (single (Ld.slice n)))
    (hbr₁ : ∀ᶠ n in atTop, adviceLength K (s₁ n) (s₂ n) = s₂ n →
      ∀ y : List Bool, y.length = n → (y ∈ L₁ ↔ y ∈ Ld))
    (hbr₂ : ∀ᶠ n in atTop, adviceLength K (s₁ n) (s₂ n) < s₂ n → ∀ y : List Bool,
      y.length = n →
      (y ∈ L₁ ↔ (y.dropWhile (· = true)).length ≤ adviceLength K (s₁ n) (s₂ n) ∧ y ∈ K))
    (hs₂ : ∀ n, n ≤ s₂ n)
    (hs₁ : ∀ d : ℕ, ∀ᶠ m in atTop, d * (m + s m + 4) ^ d ≤ s₁ m)
    (hs₁₂ : ∀ n, s (s₂ n) + 2 ≤ s₁ n)
    (hpoly : ∀ C e : ℕ, ∀ᶠ n in atTop, C * (n + 1) ^ e ≤ s n) (C e : ℕ) :
    ∀ᶠ n in atTop, C * (n + 1) ^ e < complexity interpretation (single (L₁.slice n)) ∨
      C * (s₂ n + 1) ^ e < complexity interpretation (single (L₁.slice (s₂ n))) := by
  have hT : Tendsto s₂ atTop atTop := tendsto_atTop_mono hs₂ tendsto_id
  filter_upwards [eventually_lt_or_lt hK hdiag hbr₁ hbr₂ hs₂ hs₁ hs₁₂, hpoly C e,
    hT.eventually (hpoly C e)] with n h h1 h2
  rcases h with h | h
  · exact Or.inl (h1.trans_lt h)
  · exact Or.inr (h2.trans_lt h)

end Cslib.Complexity.EasyWitness.QuasiPoly
