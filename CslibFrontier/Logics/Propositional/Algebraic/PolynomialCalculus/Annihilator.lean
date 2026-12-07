/-
Copyright (c) 2026 Josh Liebow-Feeser, Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser, Daniel M. Borkhus
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.PigeonLinear
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.SigmaPiSigmaRestriction
public import Mathlib.Analysis.SpecialFunctions.Exp
import CslibFrontier.Foundations.LinearAlgebra.FinrankMap
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The annihilator count for `ΠΣ` circuits of large rank

**Lemma 3.6** of [AlekseevGryaznovItsyksonPitassiRobereTzameret2026]: if `S` is a set of `ΠΣ`
circuits over the bit pigeonhole variables, each of rank greater than `3 ℓ (k + 1)`, and
`|S| ≤ exp (k ^ 2 / m) / 4`, then some nonzero pigeon-linear function of degree at most `k`
annihilates every circuit in `S` (`exists_pigeonLinear_annihilator`).

The proof is the paper's counting argument, phrased with dimensions. Multiplication by a circuit of
rank `r` has rank at most the number `c` of sets of at most `k` of `m ℓ - r` coordinates on the
functions of degree at most `k` (`PiSigma.finrank_map_mulLeft_lowDegree_le`), so intersecting the
kernels over `S` leaves a subspace of the pigeon-linear space of dimension at least `N - |S| c`,
where `N ≥ C(m, k) ℓ ^ k` (`choose_mul_pow_le_finrank_pigeonLinear`). The estimates
`c ≤ C(m ℓ - r + k, k) ≤ (ℓ (m - 2 k)) ^ k / k!` and `N ≥ (ℓ (m + 1 - k)) ^ k / k!` give
`c ≤ N exp (- k ^ 2 / m)`, hence `|S| c ≤ N / 4 < N`.

Unlike the paper, no hypothesis `1 ≤ k ≤ m` is needed: when no circuit of rank greater than
`3 ℓ (k + 1)` exists, `S` is empty and `p = 1` works.

## Main results

* `Cslib.Logic.PL.SemanticPC.exists_pigeonLinear_annihilator`: Lemma 3.6.

## References

* [Y. Alekseev, S. Gryaznov, D. Itsykson, T. Pitassi, R. Robere, I. Tzameret, *Hard Instances for
  Strong Semantic Proof Systems*][AlekseevGryaznovItsyksonPitassiRobereTzameret2026],
  Definition 3.4 and Lemma 3.6 (pp. 21–22).
-/

public section

namespace Cslib.Logic.PL.SemanticPC

open Finset Module Cslib.BitString

/-- The rank of a `ΠΣ` circuit is at most the number of variables. -/
theorem PiSigma.rank_le_card {V : Type*} [Fintype V] (f : PiSigma V) :
    f.rank ≤ Fintype.card V := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_cases hf : f.eval = 0
  · simp [PiSigma.rank, hf]
  · exact (f.rank_le_rank_mat hf).trans (Matrix.rank_le_card_width _)

/-- The numerical heart of Lemma 3.6: with `D = m ℓ - (3 ℓ (k + 1) + 1)`,
`s · C(D + k, k) < N` whenever `N ≥ C(m, k) ℓ ^ k` and `s ≤ exp (k ^ 2 / m) / 4`. -/
private theorem card_mul_choose_lt {m ℓ k N s : ℕ} (hℓ : 1 ≤ ℓ) (hm : 3 * (k + 1) < m)
    (hN : m.choose k * ℓ ^ k ≤ N) (hs : (s : ℝ) ≤ Real.exp ((k : ℝ) ^ 2 / m) / 4) :
    s * (m * ℓ - (3 * ℓ * (k + 1) + 1) + k).choose k < N := by
  set D := m * ℓ - (3 * ℓ * (k + 1) + 1) with hD
  have hkm : k ≤ m := by omega
  have h2km : 2 * k ≤ m := by omega
  -- `D + k ≤ ℓ (m - 2 k)`.
  have hDk : D + k ≤ ℓ * (m - 2 * k) := by
    have hlk : k ≤ ℓ * k := Nat.le_mul_of_pos_left k hℓ
    have hlm : 3 * (ℓ * k) + 3 * ℓ < ℓ * m := by nlinarith
    rw [Nat.mul_sub, hD]
    have : 3 * ℓ * (k + 1) = 3 * (ℓ * k) + 3 * ℓ := by ring
    rw [this, mul_comm m ℓ]
    have : ℓ * (2 * k) = 2 * (ℓ * k) := by ring
    rw [this]
    omega
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hkf : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  -- Upper bound on the binomial coefficient.
  have hc : ((D + k).choose k : ℝ) ≤ ((ℓ : ℝ) * ((m : ℝ) - 2 * k)) ^ k / k.factorial := by
    refine (Nat.choose_le_pow_div k (D + k)).trans ?_
    gcongr
    have : ((D + k : ℕ) : ℝ) ≤ ((ℓ * (m - 2 * k) : ℕ) : ℝ) := by exact_mod_cast hDk
    simpa [Nat.cast_sub h2km] using this
  -- Lower bound on `N`.
  have hNr : (((m + 1 - k : ℕ) : ℝ) ^ k / k.factorial) * (ℓ : ℝ) ^ k ≤ N := by
    have h1 := Nat.pow_le_choose (α := ℝ) k m
    have h2 : ((m.choose k * ℓ ^ k : ℕ) : ℝ) ≤ N := by exact_mod_cast hN
    push_cast at h2
    calc (((m + 1 - k : ℕ) : ℝ) ^ k / k.factorial) * (ℓ : ℝ) ^ k
        ≤ (m.choose k : ℝ) * (ℓ : ℝ) ^ k := by gcongr
      _ ≤ N := h2
  -- The ratio `(m - 2 k) / (m + 1 - k) ≤ 1 - k / m ≤ exp (- k / m)`.
  have hratio : (m : ℝ) - 2 * k ≤ (1 - (k : ℝ) / m) * ((m + 1 - k : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    have hkmr : (k : ℝ) ≤ m := by exact_mod_cast hkm
    have heq : (1 - (k : ℝ) / m) * ((m : ℝ) + 1 - k) = ((m - k) * (m + 1 - k)) / m := by
      field_simp
    rw [heq, le_div_iff₀ hmpos]
    nlinarith [sq_nonneg (k : ℝ)]
  have hsub_nonneg : 0 ≤ 1 - (k : ℝ) / m := by
    rw [sub_nonneg, div_le_one hmpos]; exact_mod_cast hkm
  have hexp : (1 - (k : ℝ) / m) ^ k ≤ Real.exp (-((k : ℝ) ^ 2 / m)) := by
    calc (1 - (k : ℝ) / m) ^ k ≤ Real.exp (-((k : ℝ) / m)) ^ k := by
          gcongr
          linarith [Real.add_one_le_exp (-((k : ℝ) / m))]
      _ = Real.exp (-((k : ℝ) ^ 2 / m)) := by
          rw [← Real.exp_natCast_mul]; congr 1; ring
  -- `C(D + k, k) ≤ N · exp (- k ^ 2 / m)`.
  have hcN : ((D + k).choose k : ℝ) ≤ N * Real.exp (-((k : ℝ) ^ 2 / m)) := by
    have hlm : (0 : ℝ) ≤ (ℓ : ℝ) * ((m : ℝ) - 2 * k) := by
      have : (2 * k : ℝ) ≤ m := by exact_mod_cast h2km
      positivity
    calc ((D + k).choose k : ℝ) ≤ ((ℓ : ℝ) * ((m : ℝ) - 2 * k)) ^ k / k.factorial := hc
      _ ≤ ((ℓ : ℝ) * ((1 - (k : ℝ) / m) * ((m + 1 - k : ℕ) : ℝ))) ^ k / k.factorial := by
          gcongr
      _ = (1 - (k : ℝ) / m) ^ k * ((((m + 1 - k : ℕ) : ℝ) ^ k / k.factorial) * (ℓ : ℝ) ^ k) := by
          rw [mul_pow, mul_pow]; ring
      _ ≤ Real.exp (-((k : ℝ) ^ 2 / m)) * N := by gcongr
      _ = N * Real.exp (-((k : ℝ) ^ 2 / m)) := mul_comm _ _
  -- `N ≥ 1`.
  have hN1 : (1 : ℝ) ≤ N := by
    have : 1 ≤ m.choose k * ℓ ^ k :=
      Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (Nat.choose_pos hkm).ne'
        (pow_ne_zero _ (by omega)))
    exact_mod_cast this.trans hN
  have hfinal : (s : ℝ) * ((D + k).choose k : ℝ) < N := by
    calc (s : ℝ) * ((D + k).choose k : ℝ)
        ≤ (Real.exp ((k : ℝ) ^ 2 / m) / 4) * (N * Real.exp (-((k : ℝ) ^ 2 / m))) := by
          gcongr
      _ = N / 4 := by
          rw [show Real.exp ((k : ℝ) ^ 2 / m) / 4 * (N * Real.exp (-((k : ℝ) ^ 2 / m))) =
              N * (Real.exp ((k : ℝ) ^ 2 / m) * Real.exp (-((k : ℝ) ^ 2 / m))) / 4 by ring,
            ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ < N := by linarith
  exact_mod_cast hfinal

/-- **Lemma 3.6 (annihilator count).** Let `S` be a finite set of `ΠΣ` circuits over the bit
pigeonhole variables, each of rank greater than `3 ℓ (k + 1)`. If
`|S| ≤ exp (k ^ 2 / m) / 4`, some nonzero pigeon-linear function of degree at most `k`
annihilates every circuit in `S`. -/
theorem exists_pigeonLinear_annihilator {m ℓ k : ℕ} (S : Finset (PiSigma (Fin m × Fin ℓ)))
    (hrank : ∀ f ∈ S, 3 * ℓ * (k + 1) < f.rank)
    (hS : (#S : ℝ) ≤ Real.exp ((k : ℝ) ^ 2 / m) / 4) :
    ∃ p ∈ pigeonLinear m ℓ k, p ≠ 0 ∧ ∀ f ∈ S, f.eval * p = 0 := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  -- With no circuits, `p = 1` works.
  by_cases hS0 : S = ∅
  · refine ⟨1, ?_, one_ne_zero, by simp [hS0]⟩
    rw [← monomial_empty (R := ZMod 2)]
    exact Submodule.subset_span ⟨∅, ⟨by simp, by simp⟩, rfl⟩
  obtain ⟨f₀, hf₀⟩ := Finset.nonempty_of_ne_empty hS0
  -- A circuit of rank greater than `3 ℓ (k + 1)` forces `ℓ ≥ 1` and `m > 3 (k + 1)`.
  have hcardV : Fintype.card (Fin m × Fin ℓ) = m * ℓ := by simp
  have hbig : 3 * ℓ * (k + 1) < m * ℓ := (hrank f₀ hf₀).trans_le (hcardV ▸ f₀.rank_le_card)
  have hℓ : 1 ≤ ℓ := by
    rcases Nat.eq_zero_or_pos ℓ with h | h
    · simp [h] at hbig
    · exact h
  have hm : 3 * (k + 1) < m := by
    have : ℓ * (3 * (k + 1)) < ℓ * m := by nlinarith
    exact Nat.lt_of_mul_lt_mul_left this
  set H := pigeonLinear m ℓ k
  set D := m * ℓ - (3 * ℓ * (k + 1) + 1)
  set c := #{T : Finset (Fin D) | #T ≤ k}
  let φ : PiSigma (Fin m × Fin ℓ) → ((Fin m × Fin ℓ → Bool) → ZMod 2) →ₗ[ZMod 2]
      ((Fin m × Fin ℓ → Bool) → ZMod 2) := fun f => LinearMap.mulLeft (ZMod 2) f.eval
  -- Each circuit costs at most `c` dimensions.
  have hcost (f) (hf : f ∈ S) (K : Submodule (ZMod 2) _) (hK : K ≤ H) :
      finrank (ZMod 2) (K.map (φ f)) ≤ c := by
    calc finrank (ZMod 2) (K.map (φ f))
        ≤ finrank (ZMod 2) ((lowDegree (ZMod 2) (Fin m × Fin ℓ) k).map (φ f)) :=
          Submodule.finrank_mono (Submodule.map_mono (hK.trans (pigeonLinear_le_lowDegree m ℓ k)))
      _ ≤ #{T : Finset (Fin (Fintype.card (Fin m × Fin ℓ) - f.rank)) | #T ≤ k} :=
          f.finrank_map_mulLeft_lowDegree_le k
      _ ≤ c := card_filter_card_le_mono (by rw [hcardV]; have := hrank f hf; omega) k
  -- Intersecting the kernels loses at most `c` dimensions per circuit.
  let Kt : Finset (PiSigma (Fin m × Fin ℓ)) → Submodule (ZMod 2) _ := fun T =>
    T.inf (fun f => LinearMap.ker (φ f)) ⊓ H
  have hKt : ∀ T ⊆ S, finrank (ZMod 2) H ≤ finrank (ZMod 2) (Kt T) + #T * c := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      have h0 : Kt ∅ = H := by
        change (Finset.inf ∅ fun f => LinearMap.ker (φ f)) ⊓ H = H
        rw [Finset.inf_empty, top_inf_eq]
      rw [h0, card_empty, zero_mul, add_zero]
    | insert f T hfT ih =>
      intro hTS
      have ih := ih ((Finset.subset_insert f T).trans hTS)
      have hf : f ∈ S := hTS (Finset.mem_insert_self f T)
      have hstep := LinearMap.finrank_map_add_finrank_inf_ker (φ f) (Kt T)
      have hle : Kt T ⊓ LinearMap.ker (φ f) = Kt (insert f T) := by
        simp only [Kt, Finset.inf_insert]
        rw [inf_comm (LinearMap.ker (φ f)), inf_assoc, inf_assoc, inf_comm (LinearMap.ker (φ f))]
      rw [hle] at hstep
      have := hcost f hf (Kt T) inf_le_right
      rw [card_insert_of_notMem hfT]
      nlinarith
  have hmain := hKt S subset_rfl
  -- The dimension count leaves a nonzero vector.
  have hlt : #S * c < finrank (ZMod 2) H :=
    (Nat.mul_le_mul_left _ (card_filter_card_le_le_add_choose D k)).trans_lt
      (card_mul_choose_lt hℓ hm (choose_mul_pow_le_finrank_pigeonLinear m ℓ k) hS)
  have hne : Kt S ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hmain
    omega
  obtain ⟨p, hp, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨p, (Submodule.mem_inf.mp hp).2, hp0, fun f hf => ?_⟩
  have hker : p ∈ LinearMap.ker (φ f) :=
    (Finset.inf_le (f := fun f => LinearMap.ker (φ f)) hf) (Submodule.mem_inf.mp hp).1
  simpa [φ] using hker

end Cslib.Logic.PL.SemanticPC
