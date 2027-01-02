/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.TrellisLinear
public import Mathlib.Data.ENat.Lattice
import CslibFrontier.Foundations.Data.Code.LinearStateMachineRank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.MaximalMinor
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Anticipation of a trellis encoder

The anticipation of an encoder is the least `N` such that the start state and the first `N + 1`
labels of a path always determine its first tag. It is zero for deterministic encoders, and finite
anticipation implies losslessness. The converse holds for linear state machines over a finite
field. There any nonzero maximal minor of the response bounds the
anticipation by the exponent of the indeterminate in the minor.

## Main definitions

* `Cslib.Code.Trellis.Encoder.DeterminesFirstTag` and
  `Cslib.Code.Trellis.Encoder.anticipation`.

## Main results

* `Cslib.Code.Trellis.Encoder.anticipation_eq_zero_iff`: the deterministic encoders.
* `Cslib.Code.Trellis.Encoder.DeterminesFirstTag.take_eq`: all but the last `N` tags are determined.
* `Cslib.Code.Trellis.Encoder.lossless_of_anticipation_lt_top`: finite anticipation gives
  losslessness.
* `Cslib.Code.LinearStateMachine.determinesFirstTag_of_not_dvd_det` and
  `Cslib.Code.LinearStateMachine.lossless_iff_anticipation_lt_top`: linear state machines.

## References

* [R. M. Roth, *Introduction to Coding Theory*, Problem 14.5, p. 503, and Problem 14.16,
  p. 509][Roth2006]
-/

public section

namespace Cslib.Code

namespace Trellis.Encoder

variable {σ α β : Type*} (G : Encoder σ α β)

/-- Two paths of length `N + 1` with the same start state and the same labels have the same first
tag, as in [Roth2006], Problem 14.5, p. 503. -/
@[expose] def DeterminesFirstTag (N : ℕ) : Prop :=
  ∀ (s : σ) (u v : List α), u.length = N + 1 → G.encode s u = G.encode s v → u.head? = v.head?

/-- The least `N` such that `N + 1` labels determine the first tag, or `⊤` if there is none,
[Roth2006], Problem 14.5, p. 503. -/
noncomputable def anticipation : ℕ∞ :=
  ⨅ N : ℕ, ⨅ _ : G.DeterminesFirstTag N, (N : ℕ∞)

variable {G}

private theorem encode_take_list (s : σ) (u : List α) (l : ℕ) :
    G.encode s (u.take l) = (G.encode s u).take l := by
  induction u generalizing s l with
  | nil => simp [encode]
  | cons a u ih =>
    cases l with
    | zero => rfl
    | succ l => simp [encode, ih]

/-- [Roth2006], Problem 14.5, part 3, p. 503. If `N + 1` labels determine the first tag, two paths
with the same start state and the same labels agree except perhaps in the last `N` tags. -/
theorem DeterminesFirstTag.take_eq {N : ℕ} (h : G.DeterminesFirstTag N) {s : σ} {u v : List α}
    (he : G.encode s u = G.encode s v) : u.take (u.length - N) = v.take (u.length - N) := by
  induction u generalizing s v with
  | nil => simp
  | cons a u ih =>
    obtain _ | ⟨b, v⟩ := v
    · simp [encode] at he
    rcases le_or_gt (u.length + 1) N with hl | hl
    · simp [List.length_cons, Nat.sub_eq_zero_of_le hl]
    have hab := h s ((a :: u).take (N + 1)) ((b :: v).take (N + 1))
      (by rw [List.length_take, List.length_cons]; omega)
      (by rw [encode_take_list, encode_take_list, he])
    simp only [List.take_succ_cons, List.head?_cons, Option.some.injEq] at hab
    subst hab
    have hl' : (a :: u).length - N = (u.length - N) + 1 := by rw [List.length_cons]; omega
    rw [hl', List.take_succ_cons, List.take_succ_cons, ih (List.cons.inj he).2]

/-- More labels than necessary still determine the first tag. -/
theorem DeterminesFirstTag.mono {N M : ℕ} (h : G.DeterminesFirstTag N) (hNM : N ≤ M) :
    G.DeterminesFirstTag M := by
  intro s u v hu he
  have ht := h.take_eq he
  rw [show u.length - N = M - N + 1 by omega] at ht
  have hh := congrArg List.head? ht
  rwa [List.head?_take, List.head?_take, ite_eq_right (Nat.succ_ne_zero _),
    ite_eq_right (Nat.succ_ne_zero _)] at hh

theorem anticipation_le_iff {N : ℕ} : G.anticipation ≤ N ↔ G.DeterminesFirstTag N := by
  refine ⟨fun h => ?_, fun h => iInf₂_le N h⟩
  by_contra hN
  have : ((N + 1 : ℕ) : ℕ∞) ≤ G.anticipation :=
    le_iInf₂ fun M hM => Nat.cast_le.mpr (Nat.lt_of_not_ge fun hle => hN (hM.mono hle))
  exact absurd (this.trans h) (by simpa using Nat.cast_lt.mpr (Nat.lt_succ_self N))

theorem anticipation_lt_top_iff : G.anticipation < ⊤ ↔ ∃ N, G.DeterminesFirstTag N := by
  constructor
  · intro h
    obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.mp h.ne
    exact ⟨N, anticipation_le_iff.mp hN.ge⟩
  · rintro ⟨N, hN⟩
    exact (anticipation_le_iff.mpr hN).trans_lt (ENat.natCast_lt_top N)

/-- [Roth2006], Problem 14.5, part 1, p. 503. The anticipation is zero exactly when the edges out of
each state have distinct labels. -/
theorem anticipation_eq_zero_iff :
    G.anticipation = 0 ↔ ∀ s, Function.Injective (G.label s) := by
  rw [← nonpos_iff_eq_zero, ← Nat.cast_zero, anticipation_le_iff]
  constructor
  · intro h s a b he
    simpa using h s [a] [b] rfl (by simp [encode, he])
  · intro h s u v hu he
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hu
    obtain _ | ⟨b, v⟩ := v
    · simp [encode] at he
    simp [h s (List.cons.inj he).1]

/-- [Roth2006], Problem 14.5, part 4, p. 503. An encoder with finite anticipation is lossless. Two
paths with the same ends and labels are continued by the same tags until the anticipation is
covered. -/
theorem lossless_of_anticipation_lt_top (h : G.anticipation < ⊤) : G.Lossless := by
  obtain ⟨N, hN⟩ := anticipation_lt_top_iff.mp h
  intro s u v hs he
  rcases isEmpty_or_nonempty α with _ | ⟨⟨a⟩⟩
  · exact Subsingleton.elim u v
  have hl : v.length = u.length := by simpa using congrArg List.length he.symm
  have ht := hN.take_eq (s := s) (u := u ++ List.replicate N a) (v := v ++ List.replicate N a)
    (by rw [encode_append, encode_append, he, hs])
  simpa [hl] using ht

end Trellis.Encoder

namespace LinearStateMachine

open Matrix PowerSeries Trellis.Encoder

variable {F : Type*} {k n m : ℕ} (G : LinearStateMachine F k n m)

/-- [Roth2006], Problem 14.16, p. 509. Choose `k` columns of the response. If `X ^ (r + 1)` does not
divide their determinant, then `r + 1` labels determine the first tag. -/
theorem determinesFirstTag_of_not_dvd_det [CommRing F] [IsDomain F] (f : Fin k → Fin n) {r : ℕ}
    (h : ¬ (X : PowerSeries F) ^ (r + 1) ∣ (G.response.submatrix id f).det) :
    G.encoder.DeterminesFirstTag r := by
  intro s u v hu he
  have hv : v.length = r + 1 := by simpa [hu] using (congrArg List.length he).symm
  obtain ⟨u, rfl⟩ := exists_stream u hu
  obtain ⟨v, rfl⟩ := exists_stream v hv
  rw [(G.encoder_prefix s u _).2, (G.encoder_prefix s v _).2] at he
  have he (t : ℕ) (ht : t < r + 1) : G.output 0 (u - v) t = 0 := by
    have := congrFun (List.ofFn_injective he) ⟨t, ht⟩
    rw [← sub_self s, output_sub]
    exact sub_eq_zero.mpr this
  have hdvd (j : Fin n) : (X : PowerSeries F) ^ (r + 1) ∣ (series (u - v) ᵥ* G.response) j := by
    rw [← series_output_zero, X_pow_dvd_iff]
    intro t ht
    rw [coeff_series, he t ht, Pi.zero_apply]
  have key (i : Fin k) : (X : PowerSeries F) ^ (r + 1) ∣
      (G.response.submatrix id f).det * series (u - v) i := by
    have e : (series (u - v) ᵥ* G.response) ∘ f ᵥ* (G.response.submatrix id f).adjugate =
        (G.response.submatrix id f).det • series (u - v) := by
      rw [show (series (u - v) ᵥ* G.response) ∘ f =
        series (u - v) ᵥ* G.response.submatrix id f from rfl, vecMul_vecMul, mul_adjugate,
        vecMul_smul, vecMul_one]
    have := congrFun e i
    rw [Pi.smul_apply, smul_eq_mul] at this
    rw [← this]
    change _ ∣ ∑ j, (series (u - v) ᵥ* G.response) (f j) *
      (G.response.submatrix id f).adjugate j i
    exact Finset.dvd_sum fun j _ => (hdvd (f j)).mul_right _
  have hz : u 0 = v 0 := by
    funext i
    by_contra hne
    refine h (prime_X.pow_dvd_of_dvd_mul_right _ (fun h0 => ?_) (key i))
    rw [X_dvd_iff, ← coeff_zero_eq_constantCoeff_apply, coeff_series] at h0
    revert h0
    exact sub_ne_zero.mpr hne
  simp [hz]

/-- [Roth2006], Problem 14.5, part 4, and Problem 14.16, pp. 503 and 509. Over a finite field a
linear state machine is lossless exactly when it has finite anticipation. -/
theorem lossless_iff_anticipation_lt_top [Field F] [Finite F] :
    G.encoder.Lossless ↔ G.encoder.anticipation < ⊤ := by
  refine ⟨fun h => ?_, lossless_of_anticipation_lt_top⟩
  obtain ⟨f, hf⟩ := ForMathlib.Matrix.exists_det_ne_zero_of_linearIndependent
    (G.lossless_iff_linearIndependent.mp h)
  obtain ⟨t, ht⟩ : ∃ t, coeff t (G.response.submatrix id f).det ≠ 0 := by
    by_contra! h0
    exact hf (PowerSeries.ext h0)
  exact anticipation_lt_top_iff.mpr ⟨t, G.determinesFirstTag_of_not_dvd_det f fun hd =>
    ht (X_pow_dvd_iff.mp hd t (Nat.lt_succ_self t))⟩

end LinearStateMachine

-- The machine of Figure 14.4 with two states and a label that depends on the state and on the next
-- state. The edges out of the first state have the same label, so one label does not determine the
-- tag. The next label does.
private example : (⟨⟨fun _ a => a⟩, fun s _ => s⟩ :
    Trellis.Encoder Bool Bool Bool).anticipation = 1 := by
  refine le_antisymm ?_ (Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr fun h => ?_))
  · rw [← Nat.cast_one, Trellis.Encoder.anticipation_le_iff]
    intro s u v hu he
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hu
    obtain _ | ⟨c, _ | ⟨d, v⟩⟩ := v <;> simp_all [Trellis.Encoder.encode]
  · exact Bool.false_ne_true (Trellis.Encoder.anticipation_eq_zero_iff.mp h false rfl)

end Cslib.Code
