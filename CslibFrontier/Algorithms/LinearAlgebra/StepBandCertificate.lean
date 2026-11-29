/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearAlgebra.ImpulseCertificate
public import CslibFrontier.Algorithms.LinearAlgebra.DescriptorCertificate
public import CslibFrontier.Foundations.Analysis.ODE.StepResponse
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Kernel-checked step-response bands

A *band* (`Cslib.LinearAlgebra.StepBand`) is a list of rows `(tₖ, loₖ, hiₖ)` with rational
entries and `t₀ = 0`. Row `k < N` claims `loₖ ≤ y t ≤ hiₖ` on `[tₖ, tₖ₊₁]`, and the last row
claims it on `[t_N, ∞)` (`Cslib.LinearAlgebra.StepBand.Encloses`). Read as piecewise-constant
functions (`StepBand.lo`, `StepBand.hi`), it encloses `y` on `[0, ∞)`
(`StepBand.Encloses.lo_le_and_le_hi`). Claims an engineer reads from a step response are checked
on the band alone: a bound on the response (`StepBand.maxLe`, for overshoot), settling within
`ε` of a value from a stated time on (`StepBand.settles`), and the enclosure at each row's time
(`StepBand.Encloses.mem_rows`, for a lower bound on the peak).

`Cslib.LinearAlgebra.StepBandCert.check` checks a band for the step response
`LTISystem.stepResponse` of a rational model `G` (`Cslib.LinearAlgebra.RatLTI`, no direct
feedthrough) to the constant input `v`, at output `o`. An untrusted tool supplies:

* a decay certificate (`Cslib.LinearAlgebra.DecayCert`) with matrix `P`, rate `α` and output gain
  `γ` (`Cᵀ C ⪯ γ P`), and a rational `g ≥ 0` with `γ ≤ g²`;
* the final state `x∞`, checked exactly: `A x∞ + B v = 0`. The step response is then
  `C x∞ + C z t` with `z t = exp (t A) (-x∞)` (`LTISystem.stepResponse_eq`);
* for each grid time `tₖ`, a center `cₖ` (rounded, for instance to dyadic rationals), a radius
  `rₖ` and a slope bound `sₖ`.

The checker proves by induction that `‖z tₖ - cₖ‖_P ≤ rₖ`, where `‖w‖_P = √(wᵀ P w)`. It starts
from `c₀ = -x∞` and `r₀ ≥ 0`. For a step `h = tₖ₊₁ - tₖ > 0` it computes exactly the Taylor sum
`T = ∑_{j < K} (h ^ j / j!) A ^ j cₖ` and the first omitted term `q = (h ^ K / K!) A ^ K cₖ`, and
checks `2 (dᵀ P d + qᵀ P q) ≤ (rₖ₊₁ - rₖ)²` for `d = T - cₖ₊₁`. This suffices: the flow does
not increase `‖·‖_P` (`Matrix.dotProduct_mulVec_exp_smul_le`), the Taylor remainder is at most
`‖q‖_P` (`Matrix.dotProduct_mulVec_exp_smul_sub_sum_le`), and `d` is the rounding error. The
output at `tₖ` then lies within `g rₖ` of `C (x∞ + cₖ)`.

Between grid points the derivative of `y` is `C A z t = C exp (t A) (B v)`, so the decay
certificate bounds it by `√(γ e^{-2 α tₖ} (B v)ᵀ P (B v)) ≤ sₖ` on `[tₖ, ∞)`; the check uses
`expLower`, a rational lower bound for `e^{2 α tₖ}`. The row bounds must contain both endpoint
enclosures widened by `sₖ h / 2`. After `t_N`, `|y t - C x∞| ≤ g ‖z t‖_P ≤ g (‖c_N‖_P + r_N)`,
checked through squares.

Every check is exact rational arithmetic that the kernel evaluates (`decide +kernel`). The
soundness theorem `Cslib.LinearAlgebra.StepBandCert.encloses` states the band for the step
response of `G.toSystem`, and `Cslib.LinearAlgebra.StepBandCert.tendsto_stepResponse` that the
response tends to the rational final value `C x∞`. A rejected certificate proves nothing.

## Main definitions

* `Cslib.LinearAlgebra.BandRow`, `Cslib.LinearAlgebra.StepBand`, `StepBand.lo`, `StepBand.hi`,
  `StepBand.Encloses`, `StepBand.maxLe`, `StepBand.settles`.
* `Cslib.LinearAlgebra.StepBandCert`, `Cslib.LinearAlgebra.StepBandCert.check`.

## Main results

* `Cslib.LinearAlgebra.StepBand.Encloses.lo_le_and_le_hi`,
  `Cslib.LinearAlgebra.StepBand.Encloses.le_of_maxLe`,
  `Cslib.LinearAlgebra.StepBand.Encloses.abs_sub_le_of_settles`,
  `Cslib.LinearAlgebra.StepBand.Encloses.mem_rows`.
* `Cslib.LinearAlgebra.StepBandCert.encloses`,
  `Cslib.LinearAlgebra.StepBandCert.lo_le_and_le_hi`,
  `Cslib.LinearAlgebra.StepBandCert.tendsto_stepResponse`.
-/

public section

open Set Matrix NormedSpace Filter Topology Mathlib.Tactic.Matrix

namespace Cslib.LinearAlgebra

/-! ### Bands -/

/-- A row of a step-response band: from time `t` to the next row's time, or from `t` on for the
last row, the response lies in `[lo, hi]`. -/
structure BandRow where
  /-- The time at which the row starts. -/
  t : ℚ
  /-- The lower bound on the row. -/
  lo : ℚ
  /-- The upper bound on the row. -/
  hi : ℚ

/-- A step-response band: its rows, the first starting at time `0`. -/
structure StepBand where
  /-- The rows, in order of time. -/
  rows : List BandRow

namespace StepBand

/-- The lower envelope of rows at time `t`: the bound of the first row whose interval ends at or
after `t`, and of the last row after that. -/
noncomputable def loOf : List BandRow → ℝ → ℝ
  | [], _ => 0
  | [r], _ => r.lo
  | r :: s :: rest, t => if t ≤ (s.t : ℝ) then r.lo else loOf (s :: rest) t

/-- The upper envelope of rows at time `t`, as `StepBand.loOf`. -/
noncomputable def hiOf : List BandRow → ℝ → ℝ
  | [], _ => 0
  | [r], _ => r.hi
  | r :: s :: rest, t => if t ≤ (s.t : ℝ) then r.hi else hiOf (s :: rest) t

/-- The lower envelope of a band, a piecewise-constant function with rational values. -/
noncomputable def lo (b : StepBand) : ℝ → ℝ := loOf b.rows

/-- The upper envelope of a band, a piecewise-constant function with rational values. -/
noncomputable def hi (b : StepBand) : ℝ → ℝ := hiOf b.rows

/-- Rows enclose `y`: the times increase, every row but the last bounds `y` on `[tₖ, tₖ₊₁]`,
and the last row bounds it on `[t_N, ∞)`. An empty list of rows encloses nothing. -/
def EnclosesRows (y : ℝ → ℝ) : List BandRow → Prop
  | [] => False
  | [r] => ∀ t : ℝ, (r.t : ℝ) ≤ t → (r.lo : ℝ) ≤ y t ∧ y t ≤ r.hi
  | r :: s :: rest => (r.t : ℝ) ≤ s.t ∧
      (∀ t ∈ Icc (r.t : ℝ) s.t, (r.lo : ℝ) ≤ y t ∧ y t ≤ r.hi) ∧ EnclosesRows y (s :: rest)

/-- The band `b` encloses `y`: its rows enclose `y` (`StepBand.EnclosesRows`), and the first row
starts at time `0`. -/
def Encloses (b : StepBand) (y : ℝ → ℝ) : Prop :=
  (b.rows.head?.map BandRow.t = some 0) ∧ EnclosesRows y b.rows

/-- Whether every upper bound of the band is at most `M`. -/
@[expose] def maxLe (b : StepBand) (M : ℚ) : Bool := b.rows.all (·.hi ≤ M)

/-- Whether the rows settle within `ε` of `yf` from time `Ts` on: every row whose interval
reaches `Ts` has `yf - ε ≤ lo` and `hi ≤ yf + ε`. -/
@[expose] def settlesRows (yf ε Ts : ℚ) : List BandRow → Bool
  | [] => false
  | [r] => decide (yf - ε ≤ r.lo) && decide (r.hi ≤ yf + ε)
  | r :: s :: rest => (decide (s.t < Ts) || (decide (yf - ε ≤ r.lo) && decide (r.hi ≤ yf + ε))) &&
      settlesRows yf ε Ts (s :: rest)

/-- Whether the band settles within `ε` of `yf` from time `Ts ≥ 0` on. -/
@[expose] def settles (b : StepBand) (yf ε Ts : ℚ) : Bool :=
  decide (0 ≤ Ts) && settlesRows yf ε Ts b.rows

variable {y : ℝ → ℝ}

private theorem enclosesRows_lo_le : ∀ {rows : List BandRow} {r : BandRow}, rows.head? = some r →
    EnclosesRows y rows → ∀ {t : ℝ}, (r.t : ℝ) ≤ t → loOf rows t ≤ y t ∧ y t ≤ hiOf rows t
  | [], _, h, _, _, _ => by simp at h
  | [r], _, h, he, t, ht => by
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    exact he t ht
  | r :: s :: rest, _, h, he, t, ht => by
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    simp only [loOf, hiOf]
    split_ifs with hts
    · exact he.2.1 t ⟨ht, hts⟩
    · exact enclosesRows_lo_le rfl he.2.2 (le_of_lt (not_le.1 hts))

/-- **A band encloses on `[0, ∞)`.** If `b` encloses `y`, then `lo b t ≤ y t ≤ hi b t` for
every `t ≥ 0`. -/
theorem Encloses.lo_le_and_le_hi {b : StepBand} (h : b.Encloses y) {t : ℝ} (ht : 0 ≤ t) :
    b.lo t ≤ y t ∧ y t ≤ b.hi t := by
  obtain ⟨h0, he⟩ := h
  cases hb : b.rows with
  | nil => rw [hb] at he; exact he.elim
  | cons r rest =>
    rw [hb] at h0 he
    simp only [List.head?_cons, Option.map_some, Option.some.injEq] at h0
    exact enclosesRows_lo_le rfl he (t := t) (by rw [h0]; exact_mod_cast ht) |>.imp
      (by rw [lo, hb]; exact id) (by rw [hi, hb]; exact id)

private theorem enclosesRows_mem : ∀ {rows : List BandRow}, EnclosesRows y rows →
    ∀ r ∈ rows, (r.lo : ℝ) ≤ y r.t ∧ y r.t ≤ r.hi
  | [], h, _, _ => h.elim
  | [r], h, _, hr => by
    rw [List.mem_singleton] at hr
    subst hr
    exact h _ le_rfl
  | r :: s :: rest, h, x, hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h.2.1 _ ⟨le_rfl, h.1⟩
    · exact enclosesRows_mem h.2.2 x hx

private theorem enclosesRows_head_le :
    ∀ {rows : List BandRow} {r₀ : BandRow}, rows.head? = some r₀ →
    EnclosesRows y rows → ∀ r ∈ rows, (r₀.t : ℝ) ≤ r.t
  | [], _, h, _, _, _ => by simp at h
  | [r], _, h, _, x, hx => by
    simp only [List.head?_cons, Option.some.injEq] at h
    rw [List.mem_singleton] at hx
    subst h hx
    exact le_rfl
  | r :: s :: rest, _, h, he, x, hx => by
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact le_rfl
    · exact he.1.trans (enclosesRows_head_le rfl he.2.2 x hx)

/-- **The enclosure at a row's time.** If `b` encloses `y`, each row's time is nonnegative and
the row bounds `y` at that time. A row with `lo ≥ M` thus proves that `y` reaches `M`, for
instance a lower bound on the overshoot. -/
theorem Encloses.mem_rows {b : StepBand} (h : b.Encloses y) :
    ∀ r ∈ b.rows, 0 ≤ (r.t : ℝ) ∧ (r.lo : ℝ) ≤ y r.t ∧ y r.t ≤ r.hi := by
  intro r hr
  refine ⟨?_, enclosesRows_mem h.2 r hr⟩
  obtain ⟨h0, he⟩ := h
  cases hb : b.rows with
  | nil => rw [hb] at hr; simp at hr
  | cons r₀ rest =>
    rw [hb] at h0 he hr
    simp only [List.head?_cons, Option.map_some, Option.some.injEq] at h0
    have := enclosesRows_head_le rfl he r hr
    rwa [h0, Rat.cast_zero] at this

private theorem enclosesRows_le_of_all :
    ∀ {rows : List BandRow} {r : BandRow}, rows.head? = some r →
    EnclosesRows y rows → ∀ {M : ℚ}, rows.all (·.hi ≤ M) = true →
      ∀ {t : ℝ}, (r.t : ℝ) ≤ t → y t ≤ M
  | [], _, h, _, _, _, _, _ => by simp at h
  | [r], _, h, he, M, hM, t, ht => by
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    simp only [List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq] at hM
    exact (he t ht).2.trans (by exact_mod_cast hM)
  | r :: s :: rest, _, h, he, M, hM, t, ht => by
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    rw [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hM
    by_cases hts : t ≤ s.t
    · exact (he.2.1 t ⟨ht, hts⟩).2.trans (by exact_mod_cast hM.1)
    · exact enclosesRows_le_of_all rfl he.2.2 hM.2 (le_of_lt (not_le.1 hts))

/-- **A bound on the response, from the band.** If `b` encloses `y` and `b.maxLe M`, then
`y t ≤ M` for every `t ≥ 0`. With `M = (1 + θ) y∞` for the final value `y∞ > 0`, this bounds
the overshoot by `θ`. -/
theorem Encloses.le_of_maxLe {b : StepBand} (h : b.Encloses y) {M : ℚ} (hM : b.maxLe M = true)
    {t : ℝ} (ht : 0 ≤ t) : y t ≤ M := by
  obtain ⟨h0, he⟩ := h
  cases hb : b.rows with
  | nil => rw [hb] at he; exact he.elim
  | cons r rest =>
    rw [hb] at h0 he
    rw [maxLe, hb] at hM
    simp only [List.head?_cons, Option.map_some, Option.some.injEq] at h0
    exact enclosesRows_le_of_all rfl he hM (by rw [h0]; exact_mod_cast ht)

private theorem enclosesRows_settles : ∀ {rows : List BandRow} {r : BandRow}, rows.head? = some r →
    EnclosesRows y rows → ∀ {yf ε Ts : ℚ}, settlesRows yf ε Ts rows = true →
      ∀ {t : ℝ}, (r.t : ℝ) ≤ t → (Ts : ℝ) ≤ t → |y t - yf| ≤ ε
  | [], _, h, _, _, _, _, _, _, _, _ => by simp at h
  | [r], _, h, he, yf, ε, Ts, hs, t, ht, _ => by
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    simp only [settlesRows, Bool.and_eq_true, decide_eq_true_eq] at hs
    have := he t ht
    have h1 : ((yf - ε : ℚ) : ℝ) ≤ r.lo := by exact_mod_cast hs.1
    have h2 : (r.hi : ℝ) ≤ ((yf + ε : ℚ) : ℝ) := by exact_mod_cast hs.2
    push_cast at h1 h2
    rw [abs_le]; constructor <;> linarith [this.1, this.2]
  | r :: s :: rest, _, h, he, yf, ε, Ts, hs, t, ht, hTs => by
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    rw [settlesRows, Bool.and_eq_true] at hs
    by_cases hts : t ≤ s.t
    · have hrow := he.2.1 t ⟨ht, hts⟩
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hs
      rcases hs.1 with hlt | ⟨h1, h2⟩
      · exact absurd (hTs.trans hts) (not_le.2 (by exact_mod_cast hlt))
      · have h1 : ((yf - ε : ℚ) : ℝ) ≤ r.lo := by exact_mod_cast h1
        have h2 : (r.hi : ℝ) ≤ ((yf + ε : ℚ) : ℝ) := by exact_mod_cast h2
        push_cast at h1 h2
        rw [abs_le]; constructor <;> linarith [hrow.1, hrow.2]
    · exact enclosesRows_settles rfl he.2.2 hs.2 (le_of_lt (not_le.1 hts)) hTs

/-- **Settling, from the band.** If `b` encloses `y` and `b.settles yf ε Ts`, then
`|y t - yf| ≤ ε` for every `t ≥ Ts`. -/
theorem Encloses.abs_sub_le_of_settles {b : StepBand} (h : b.Encloses y) {yf ε Ts : ℚ}
    (hs : b.settles yf ε Ts = true) {t : ℝ} (ht : (Ts : ℝ) ≤ t) : |y t - yf| ≤ ε := by
  obtain ⟨h0, he⟩ := h
  rw [settles, Bool.and_eq_true, decide_eq_true_eq] at hs
  cases hb : b.rows with
  | nil => rw [hb] at he; exact he.elim
  | cons r rest =>
    rw [hb] at h0 he hs
    simp only [List.head?_cons, Option.map_some, Option.some.injEq] at h0
    have hT : (0 : ℝ) ≤ Ts := by exact_mod_cast hs.1
    exact enclosesRows_settles rfl he hs.2 (by rw [h0]; push_cast; linarith) ht

/-- Rows that enclose `y` enclose every `y'` that agrees with `y` from the first row's time on. -/
theorem enclosesRows_congr {y' : ℝ → ℝ} {t₀ : ℝ} (hy : ∀ t, t₀ ≤ t → y t = y' t) :
    ∀ {rows : List BandRow} {r : BandRow}, rows.head? = some r → t₀ ≤ r.t →
      EnclosesRows y rows → EnclosesRows y' rows
  | [], _, _, _, h => h.elim
  | [r], _, h, h0, he => by
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    exact fun t ht => hy t (h0.trans ht) ▸ he t ht
  | r :: s :: rest, _, h, h0, he => by
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    exact ⟨he.1, fun t ht => hy t (h0.trans ht.1) ▸ he.2.1 t ht,
      enclosesRows_congr hy rfl (h0.trans he.1) he.2.2⟩

end StepBand

/-! ### Exact vector operations -/

/-- The first `n` entries of `a • v + b • w`, for `v`, `w` padded with zeros. -/
@[expose] def vecLin (n : ℕ) (a b : ℚ) (v w : List ℚ) : List ℚ :=
  List.ofFn fun i : Fin n => a * v.getD i 0 + b * w.getD i 0

/-- `vecLin` computes `a • v + b • w` over `ℝ`. -/
theorem realOfList_vecLin (n : ℕ) (a b : ℚ) (v w : List ℚ) :
    realOfList n (vecLin n a b v w) = (a : ℝ) • realOfList n v + (b : ℝ) • realOfList n w := by
  funext i
  simp [realOfList, vecLin, ofList_apply, List.getD_eq_getElem?_getD]

/-- The empty list reads as the zero vector. -/
theorem realOfList_nil (n : ℕ) : realOfList n [] = 0 := by
  funext i
  simp [realOfList, ofList_apply]

/-- `rowsMulVec` computes the matrix-vector product over `ℝ`. -/
theorem realOfList_rowsMulVec (m n : ℕ) (A : List (List ℚ)) (v : List ℚ) :
    realOfList m (rowsMulVec m n A v) = realOfRows m n A *ᵥ realOfList n v := by
  funext i
  simp only [realOfList, ofList_rowsMulVec, realOfRows, mulVec, dotProduct, map_apply,
    Rat.cast_sum, Rat.cast_mul]

/-- `quadForm` computes the real quadratic form `xᵀ P x`. -/
theorem cast_quadForm (n : ℕ) (P : List (List ℚ)) (x : List ℚ) :
    (quadForm n P x : ℝ) = realOfList n x ⬝ᵥ realOfRows n n P *ᵥ realOfList n x := by
  simp only [quadForm_eq, realOfList, realOfRows, mulVec, dotProduct, map_apply, Rat.cast_sum,
    Rat.cast_mul]

/-- The Taylor recurrence from index `j`: with `term = (h ^ j / j!) A ^ j c` and
`sum = ∑_{i < j} (h ^ i / i!) A ^ i c`, `K` more steps give the sum up to `j + K` and the term of
index `j + K`. -/
@[expose] def taylorAux (n : ℕ) (A : List (List ℚ)) (h : ℚ) :
    ℕ → ℕ → List ℚ → List ℚ → List ℚ × List ℚ
  | _, 0, term, sum => (sum, term)
  | j, K + 1, term, sum => taylorAux n A h (j + 1) K
      (vecLin n (h / (j + 1)) 0 (rowsMulVec n n A term) []) (vecLin n 1 1 sum term)

/-- The Taylor sum `∑_{j < K} (h ^ j / j!) A ^ j c` and the first omitted term
`(h ^ K / K!) A ^ K c`, in exact rational arithmetic. -/
@[expose] def taylor (n : ℕ) (A : List (List ℚ)) (h : ℚ) (K : ℕ) (c : List ℚ) :
    List ℚ × List ℚ :=
  taylorAux n A h 0 K c []

private theorem taylorAux_spec (n : ℕ) (A : List (List ℚ)) (h : ℚ) (c₀ : Fin n → ℝ) :
    ∀ (K j : ℕ) (term sum : List ℚ),
      realOfList n term = ((h : ℝ) ^ j / j.factorial) • (realOfRows n n A ^ j *ᵥ c₀) →
      realOfList n sum = ∑ i ∈ Finset.range j,
        ((h : ℝ) ^ i / i.factorial) • (realOfRows n n A ^ i *ᵥ c₀) →
      realOfList n (taylorAux n A h j K term sum).1 = ∑ i ∈ Finset.range (j + K),
          ((h : ℝ) ^ i / i.factorial) • (realOfRows n n A ^ i *ᵥ c₀) ∧
        realOfList n (taylorAux n A h j K term sum).2 =
          ((h : ℝ) ^ (j + K) / (j + K).factorial) • (realOfRows n n A ^ (j + K) *ᵥ c₀)
  | 0, j, term, sum, ht, hs => by simpa [taylorAux] using ⟨hs, ht⟩
  | K + 1, j, term, sum, ht, hs => by
    rw [taylorAux, show j + (K + 1) = j + 1 + K by omega]
    refine taylorAux_spec n A h c₀ K (j + 1) _ _ ?_ ?_
    · rw [realOfList_vecLin, realOfList_nil, realOfList_rowsMulVec, ht, mulVec_smul,
        mulVec_mulVec, ← pow_succ', smul_zero, add_zero, smul_smul, Nat.factorial_succ]
      congr 1
      push_cast
      field_simp
      ring
    · rw [realOfList_vecLin, hs, ht, Finset.sum_range_succ]
      simp

/-- **Soundness of the Taylor computation.** -/
theorem realOfList_taylor (n : ℕ) (A : List (List ℚ)) (h : ℚ) (K : ℕ) (c : List ℚ) :
    realOfList n (taylor n A h K c).1 = ∑ j ∈ Finset.range K,
        ((h : ℝ) ^ j / j.factorial) • (realOfRows n n A ^ j *ᵥ realOfList n c) ∧
      realOfList n (taylor n A h K c).2 =
        ((h : ℝ) ^ K / K.factorial) • (realOfRows n n A ^ K *ᵥ realOfList n c) := by
  simpa [taylor] using taylorAux_spec n A h (realOfList n c) K 0 c [] (by simp)
    (by simp [realOfList_nil])

/-! ### Certificates -/

/-- The data of a step-response certificate at one grid time `tₖ`. -/
structure GridPoint where
  /-- The center `cₖ` of the deviation `x tₖ - x∞` of the state from its final value. -/
  c : List ℚ
  /-- A radius `rₖ` with `‖x tₖ - x∞ - cₖ‖_P ≤ rₖ`. -/
  r : ℚ
  /-- A bound `sₖ` on the slope `|y'|` of the response on `[tₖ, ∞)`. -/
  s : ℚ

/-- An untrusted certificate for a step-response band. -/
structure StepBandCert where
  /-- The decay certificate: `P`, `α`, `γ` and their witnesses. -/
  decay : DecayCert
  /-- The final state `x∞`, with `A x∞ + B v = 0`. -/
  xinf : List ℚ
  /-- A gain `g ≥ 0` with `γ ≤ g²`. -/
  g : ℚ
  /-- The Taylor order `K`. -/
  order : ℕ
  /-- The number of terms of `expLower` in the slope checks. -/
  expTerms : ℕ
  /-- The data at the grid times, one per row of the band. -/
  points : List GridPoint

namespace StepBandCert

variable {n m p : ℕ} (c : StepBandCert) (G : RatLTI n m p) (v : List ℚ) (o : Fin p)

/-- The final value `C x∞` of output `o`. -/
@[expose] def yinf : ℚ := (rowsMulVec p n G.C c.xinf).getD o 0

/-- The output `(C w)_o` of a deviation `w` of the state. -/
@[expose] def outDev (w : List ℚ) : ℚ := (rowsMulVec p n G.C w).getD o 0

/-- The slope energy `γ (B v)ᵀ P (B v)`. -/
@[expose] def slopeEnergy : ℚ := c.decay.γ * quadForm n c.decay.P (rowsMulVec n m G.B v)

/-- The check of one step from row `b` (with grid data `q`) to row `b'` (with `q'`). -/
@[expose] def stepOk (b b' : BandRow) (q q' : GridPoint) : Bool :=
  let h := b'.t - b.t
  let tay := taylor n G.A h c.order q.c
  let d := vecLin n 1 (-1) tay.1 q'.c
  let δ := q'.r - q.r
  let y₁ := c.yinf G o + outDev G o q.c
  let y₂ := c.yinf G o + outDev G o q'.c
  let w := q.s * h / 2
  decide (0 < h) && decide (0 ≤ δ) &&
    decide (2 * (quadForm n c.decay.P d + quadForm n c.decay.P tay.2) ≤ δ ^ 2) &&
    decide (0 ≤ q.s) &&
    decide (c.slopeEnergy G v ≤ q.s ^ 2 * expLower c.expTerms (2 * c.decay.α * b.t)) &&
    decide (b.lo + w ≤ y₁ - c.g * q.r) && decide (b.lo + w ≤ y₂ - c.g * q'.r) &&
    decide (y₁ + c.g * q.r ≤ b.hi - w) && decide (y₂ + c.g * q'.r ≤ b.hi - w)

/-- The check of the last row `b` (with grid data `q`), on `[t_N, ∞)`. -/
@[expose] def tailOk (b : BandRow) (q : GridPoint) : Bool :=
  let e₁ := c.yinf G o - b.lo - c.g * q.r
  let e₂ := b.hi - c.yinf G o - c.g * q.r
  let Q := quadForm n c.decay.P q.c
  decide (0 ≤ e₁) && decide (0 ≤ e₂) && decide (c.g ^ 2 * Q ≤ e₁ ^ 2) &&
    decide (c.g ^ 2 * Q ≤ e₂ ^ 2)

/-- The checks of consecutive rows and of the last row. -/
@[expose] def rowsOk : List BandRow → List GridPoint → Bool
  | [b], [q] => c.tailOk G o b q
  | b :: b' :: bs, q :: q' :: qs => c.stepOk G v o b b' q q' && rowsOk (b' :: bs) (q' :: qs)
  | _, _ => false

/-- The checks of the first row: time `0`, center `-x∞` and radius `r₀ ≥ 0`. -/
@[expose] def headOk (k : ℕ) : List BandRow → List GridPoint → Bool
  | b :: _, q :: _ => b.t == 0 && sumIsZero k q.c c.xinf && decide (0 ≤ q.r)
  | _, _ => false

/-- Whether `c` certifies the band `band` for the step response of `G` to the constant input
`v` at output `o`: the decay certificate is accepted (so `G` has no direct feedthrough),
`A x∞ + B v = 0`, `g ≥ 0` with `γ ≤ g²`, and the first row, the steps and the last row are
accepted. -/
@[expose] def check (band : StepBand) : Bool :=
  c.decay.check G && sumIsZero n (rowsMulVec n n G.A c.xinf) (rowsMulVec n m G.B v) &&
    decide (0 ≤ c.g) && decide (c.decay.γ ≤ c.g ^ 2) && c.headOk n band.rows c.points &&
    c.rowsOk G v o band.rows c.points

/-! ### Soundness -/

private theorem getD_add_getD_eq_zero : ∀ {k : ℕ} {a b : List ℚ}, sumIsZero k a b = true →
    ∀ i < k, a.getD i 0 + b.getD i 0 = 0
  | 0, _, _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | k + 1, a, b, h, i, hi => by
    simp only [sumIsZero, Bool.and_eq_true, beq_iff_eq] at h
    rcases i with _ | i
    · cases a <;> cases b <;> simp_all
    · have := getD_add_getD_eq_zero h.2 i (by omega)
      cases a <;> cases b <;> simp_all

private theorem eq_neg_of_sumIsZero {k : ℕ} {a b : List ℚ} (h : sumIsZero k a b = true) :
    realOfList k a = -realOfList k b := by
  funext i
  have := eq_neg_of_add_eq_zero_left (getD_add_getD_eq_zero h i i.is_lt)
  simp only [realOfList, ofList_apply, Pi.neg_apply]
  exact_mod_cast this

variable {c G v o}

private theorem cast_getD_rowsMulVec (k : ℕ) (C : List (List ℚ)) (w : List ℚ) (i : Fin p) :
    ((rowsMulVec p k C w).getD i 0 : ℝ) = (realOfRows p k C *ᵥ realOfList k w) i := by
  rw [← realOfList_rowsMulVec]
  simp [realOfList, ofList_apply]

/-- The deviation `x t - x∞ = exp (t A) (-x∞)` of the step response's state. -/
private noncomputable abbrev zc (c : StepBandCert) (G : RatLTI n m p) (t : ℝ) : Fin n → ℝ :=
  exp (t • G.toSystem.A) *ᵥ -realOfList n c.xinf

/-- The step response `C x∞ + C (x t - x∞)` at output `o`. -/
private noncomputable abbrev Yc (c : StepBandCert) (G : RatLTI n m p) (o : Fin p) (t : ℝ) : ℝ :=
  (c.yinf G o : ℝ) + (G.toSystem.C *ᵥ zc c G t) o

/-- The energy seminorm `‖w‖_P`, through a factor `F` of `P`. -/
private noncomputable abbrev nrm (F : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) : ℝ :=
  ‖WithLp.toLp 2 (F *ᵥ w)‖

private theorem nrm_add_le (F : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n → ℝ) :
    nrm F (a + b) ≤ nrm F a + nrm F b := by
  simp only [nrm, mulVec_add, WithLp.toLp_add]
  exact norm_add_le _ _

section Sound

variable {τ : ℚ} {F : Matrix (Fin n) (Fin n) ℝ}
  (hF : ∀ w, w ⬝ᵥ realOfRows n n c.decay.P *ᵥ w = ‖WithLp.toLp 2 (F *ᵥ w)‖ ^ 2)
  (hI : DecayInequalities G.toSystem (realOfRows n n c.decay.P) c.decay.toDecayConstants τ)
include hF hI

omit hF in
private theorem posSemidef_P : (realOfRows n n c.decay.P).PosSemidef := by
  have h := hI.lo_le.add (Matrix.PosSemidef.one.smul (by exact_mod_cast hI.lo_pos.le :
    (0 : ℝ) ≤ c.decay.lo))
  simpa using h

omit hF in
private theorem posSemidef_lyap :
    (-(G.toSystem.Aᵀ * realOfRows n n c.decay.P +
      realOfRows n n c.decay.P * G.toSystem.A)).PosSemidef := by
  have h := hI.decay.add ((posSemidef_P hI).smul (by
    have := hI.α_pos; positivity : (0 : ℝ) ≤ 2 * (c.decay.α : ℝ)))
  convert h using 1
  abel

omit hF in
private theorem out_sq_le (w : Fin n → ℝ) :
    (G.toSystem.C *ᵥ w) o ^ 2 ≤ c.decay.γ * (w ⬝ᵥ realOfRows n n c.decay.P *ᵥ w) := by
  have h1 : (G.toSystem.C *ᵥ w) o ^ 2 ≤ G.toSystem.C *ᵥ w ⬝ᵥ G.toSystem.C *ᵥ w := by
    rw [dotProduct, sq]
    exact Finset.single_le_sum (f := fun i => (G.toSystem.C *ᵥ w) i * (G.toSystem.C *ᵥ w) i)
      (fun i _ => mul_self_nonneg _) (Finset.mem_univ o)
  have h2 := hI.output.dotProduct_mulVec_nonneg w
  rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul,
    ← mulVec_mulVec, dotProduct_mulVec w G.toSystem.Cᵀ, vecMul_transpose] at h2
  linarith

private theorem abs_out_le (hγ : c.decay.γ ≤ c.g ^ 2) (hg : 0 ≤ c.g) (w : Fin n → ℝ) :
    |(G.toSystem.C *ᵥ w) o| ≤ c.g * nrm F w := by
  have h := (out_sq_le hI (o := o) w).trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast hγ : (c.decay.γ : ℝ) ≤ (c.g : ℝ) ^ 2)
    ((posSemidef_P hI).dotProduct_mulVec_nonneg w |>.trans_eq (by simp)))
  rw [hF, ← mul_pow, ← sq_abs] at h
  exact (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) two_ne_zero).1 h

private theorem nrm_exp_le (w : Fin n → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    nrm F (exp (t • G.toSystem.A) *ᵥ w) ≤ nrm F w := by
  have h := dotProduct_mulVec_exp_smul_le (posSemidef_lyap hI) w ht
  rw [hF, hF] at h
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

end Sound

private theorem zc_add (t h : ℝ) : zc c G (t + h) = exp (h • G.toSystem.A) *ᵥ zc c G t := by
  rw [zc, zc, mulVec_mulVec, add_smul, add_comm, Matrix.exp_add_of_commute _ _
    (((Commute.refl G.toSystem.A).smul_left h).smul_right t)]

private theorem exp_neg_le_of_expLower {N : ℕ} {x : ℚ} (hx : 0 ≤ x) {a b : ℝ} (hb : 0 ≤ b)
    (h : a ≤ b * expLower N x) : a * Real.exp (-x) ≤ b := by
  have hle := mul_le_mul_of_nonneg_left (expLower_le_exp N hx) hb
  have := Real.exp_pos (-(x : ℝ))
  calc a * Real.exp (-x) ≤ b * Real.exp x * Real.exp (-x) :=
        mul_le_mul_of_nonneg_right (h.trans hle) this.le
    _ = b := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

section Sound2

variable {τ : ℚ} {F : Matrix (Fin n) (Fin n) ℝ}
  (hF : ∀ w, w ⬝ᵥ realOfRows n n c.decay.P *ᵥ w = ‖WithLp.toLp 2 (F *ᵥ w)‖ ^ 2)
  (hI : DecayInequalities G.toSystem (realOfRows n n c.decay.P) c.decay.toDecayConstants τ)
  (hX : G.toSystem.A *ᵥ realOfList n c.xinf + G.toSystem.B *ᵥ realOfList m v = 0)
  (hγ : c.decay.γ ≤ c.g ^ 2) (hg : 0 ≤ c.g)
include hF hI

/-- One step of the grid: the enclosure of the state at `t` and the step checks give the
enclosure at `t + h`. -/
private theorem step_nrm {t : ℝ} {h : ℚ} (hh : 0 < h) {cq cq' : List ℚ}
    {r δ : ℚ} (hz : nrm F (zc c G t - realOfList n cq) ≤ r) (hδ : 0 ≤ δ)
    (hchk : 2 * (quadForm n c.decay.P (vecLin n 1 (-1) (taylor n G.A h c.order cq).1 cq') +
      quadForm n c.decay.P (taylor n G.A h c.order cq).2) ≤ δ ^ 2) :
    nrm F (zc c G (t + h) - realOfList n cq') ≤ r + δ := by
  obtain ⟨hT, hQ⟩ := realOfList_taylor n G.A h c.order cq
  have hT : realOfList n (taylor n G.A h c.order cq).1 = ∑ j ∈ Finset.range c.order,
      ((h : ℝ) ^ j / j.factorial) • (G.toSystem.A ^ j *ᵥ realOfList n cq) := hT
  have hQ : realOfList n (taylor n G.A h c.order cq).2 =
      ((h : ℝ) ^ c.order / c.order.factorial) • (G.toSystem.A ^ c.order *ᵥ realOfList n cq) :=
    hQ
  set E := exp ((h : ℝ) • G.toSystem.A)
  set T := realOfList n (taylor n G.A h c.order cq).1
  set Q := realOfList n (taylor n G.A h c.order cq).2
  set d := realOfList n (vecLin n 1 (-1) (taylor n G.A h c.order cq).1 cq')
  have hd : d = T - realOfList n cq' := by
    simp only [d, realOfList_vecLin, Rat.cast_one, one_smul, Rat.cast_neg, neg_smul, T]
    abel
  have hsplit : zc c G (t + h) - realOfList n cq' =
      E *ᵥ (zc c G t - realOfList n cq) + ((E *ᵥ realOfList n cq - T) + d) := by
    rw [zc_add, hd, mulVec_sub]
    abel
  -- the Taylor remainder
  have hR : nrm F (E *ᵥ realOfList n cq - T) ≤ nrm F Q := by
    have h := dotProduct_mulVec_exp_smul_sub_sum_le (posSemidef_P hI)
      (posSemidef_lyap hI) (realOfList n cq) c.order (s := (h : ℝ)) (by positivity)
    rw [← hQ, hF, hF] at h
    rw [hT]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h
  -- rounding and remainder together
  have hsum : nrm F Q + nrm F d ≤ δ := by
    have hc : (2 * ((d ⬝ᵥ realOfRows n n c.decay.P *ᵥ d) +
        (Q ⬝ᵥ realOfRows n n c.decay.P *ᵥ Q)) : ℝ) ≤ (δ : ℝ) ^ 2 := by
      rw [← cast_quadForm, ← cast_quadForm]
      exact_mod_cast hchk
    rw [hF, hF] at hc
    refine (pow_le_pow_iff_left₀ (by positivity) (by exact_mod_cast hδ) two_ne_zero).1 ?_
    nlinarith [sq_nonneg (nrm F Q - nrm F d)]
  calc nrm F (zc c G (t + h) - realOfList n cq')
      ≤ nrm F (E *ᵥ (zc c G t - realOfList n cq)) + (nrm F (E *ᵥ realOfList n cq - T) +
          nrm F d) := by
        have h1 := nrm_add_le F (E *ᵥ (zc c G t - realOfList n cq))
          ((E *ᵥ realOfList n cq - T) + d)
        have h2 := nrm_add_le F (E *ᵥ realOfList n cq - T) d
        rw [hsplit]
        linarith
    _ ≤ r + δ := by
        linarith [nrm_exp_le hF hI (zc c G t - realOfList n cq) (t := (h : ℝ)) (by positivity)]

omit hF hI in
include hX in
/-- The derivative of the response, `C A z = C exp (t A) (B v)`. -/
private theorem hasDerivWithinAt_Yc {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (Yc c G o) ((G.toSystem.C *ᵥ (exp (t • G.toSystem.A) *ᵥ
      (G.toSystem.B *ᵥ realOfList m v))) o) (Ici 0) t := by
  have hz := hasDerivWithinAt_exp_smul_mulVec G.toSystem.A (-realOfList n c.xinf) t ht
  set L : (Fin n → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj o).comp (Matrix.toLin' G.toSystem.C).toContinuousLinearMap
  have hL := (L.hasFDerivAt.comp_hasDerivWithinAt t hz).const_add (c.yinf G o : ℝ)
  have hcomm : G.toSystem.A * exp (t • G.toSystem.A) = exp (t • G.toSystem.A) * G.toSystem.A :=
    ((Commute.refl _).smul_right t).exp_right.eq
  convert hL using 1
  · funext x; rfl
  change _ = (G.toSystem.C *ᵥ (G.toSystem.A *ᵥ (exp (t • G.toSystem.A) *ᵥ
    -realOfList n c.xinf))) o
  rw [mulVec_mulVec (M := G.toSystem.A), hcomm, ← mulVec_mulVec, mulVec_neg,
    eq_neg_of_add_eq_zero_left hX, neg_neg]

omit hF in
/-- The slope bound on `[t, ∞)`. -/
private theorem abs_slope_le {t s : ℝ} {tq sq : ℚ} (htq : (tq : ℝ) = t) (ht : 0 ≤ t)
    (hs : 0 ≤ sq) (hchk : c.slopeEnergy G v ≤ sq ^ 2 * expLower c.expTerms (2 * c.decay.α * tq))
    (hst : (sq : ℝ) = s) {σ : ℝ} (hσ : t ≤ σ) :
    |(G.toSystem.C *ᵥ (exp (σ • G.toSystem.A) *ᵥ (G.toSystem.B *ᵥ realOfList m v))) o| ≤ s := by
  subst htq hst
  set w := G.toSystem.B *ᵥ realOfList m v
  set W := w ⬝ᵥ realOfRows n n c.decay.P *ᵥ w
  have hW : 0 ≤ W := by
    simpa [W] using (posSemidef_P hI).dotProduct_mulVec_nonneg w
  have hσ0 : 0 ≤ σ := ht.trans hσ
  have hdec : exp (σ • G.toSystem.A) *ᵥ w ⬝ᵥ realOfRows n n c.decay.P *ᵥ
      (exp (σ • G.toSystem.A) *ᵥ w) ≤ Real.exp (-(2 * c.decay.α) * σ) * W := by
    simpa using dotProduct_mulVec_le_exp_neg_mul (hasDerivWithinAt_exp_smul_mulVec
      G.toSystem.A w) hI.decay hσ0
  have hE : (c.slopeEnergy G v : ℝ) = c.decay.γ * W := by
    simp only [slopeEnergy, Rat.cast_mul, cast_quadForm, realOfList_rowsMulVec, W, w]
    rfl
  have hγ0 : (0 : ℝ) ≤ c.decay.γ := by exact_mod_cast hI.γ_nonneg
  have hα : (0 : ℝ) < c.decay.α := by exact_mod_cast hI.α_pos
  have hx : (0 : ℚ) ≤ 2 * c.decay.α * tq := by
    have : (0 : ℚ) ≤ tq := by exact_mod_cast ht
    have := hI.α_pos
    positivity
  have key := exp_neg_le_of_expLower hx (b := (sq : ℝ) ^ 2) (by positivity)
    (a := c.decay.γ * W) (by rw [← hE]; exact_mod_cast hchk)
  have hmono : Real.exp (-(2 * c.decay.α) * σ) ≤ Real.exp (-((2 * c.decay.α * tq : ℚ) : ℝ)) := by
    apply Real.exp_le_exp.2
    push_cast
    nlinarith
  have hsq := (out_sq_le hI (o := o) (exp (σ • G.toSystem.A) *ᵥ w)).trans
    ((mul_le_mul_of_nonneg_left hdec hγ0).trans (by
      calc (c.decay.γ : ℝ) * (Real.exp (-(2 * c.decay.α) * σ) * W)
          ≤ c.decay.γ * W * Real.exp (-((2 * c.decay.α * tq : ℚ) : ℝ)) := by
            rw [mul_comm (Real.exp _) W, ← mul_assoc]
            exact mul_le_mul_of_nonneg_left hmono (by positivity)
        _ ≤ (sq : ℝ) ^ 2 := key))
  rw [← sq_abs] at hsq
  exact (pow_le_pow_iff_left₀ (abs_nonneg _) (by exact_mod_cast hs) two_ne_zero).1 hsq

include hγ hg in
/-- The enclosure of the output at a grid time. -/
private theorem abs_Yc_sub_le {t : ℝ} {cq : List ℚ} {r : ℚ}
    (hz : nrm F (zc c G t - realOfList n cq) ≤ r) :
    |Yc c G o t - ((c.yinf G o + outDev G o cq : ℚ) : ℝ)| ≤ c.g * r := by
  have h := abs_out_le hF hI (o := o) hγ hg (zc c G t - realOfList n cq)
  rw [Rat.cast_add, outDev, cast_getD_rowsMulVec]
  simp only [Yc, mulVec_sub, Pi.sub_apply] at h ⊢
  have : (G.toSystem.C *ᵥ zc c G t) o - (realOfRows p n G.C *ᵥ realOfList n cq) o =
      (G.toSystem.C *ᵥ zc c G t) o - (G.toSystem.C *ᵥ realOfList n cq) o := rfl
  rw [show ∀ a b e : ℝ, a + b - (a + e) = b - e from fun _ _ _ => by ring]
  exact h.trans (mul_le_mul_of_nonneg_left hz (by exact_mod_cast hg))

end Sound2

section Sound3

variable {τ : ℚ} {F : Matrix (Fin n) (Fin n) ℝ}
  (hF : ∀ w, w ⬝ᵥ realOfRows n n c.decay.P *ᵥ w = ‖WithLp.toLp 2 (F *ᵥ w)‖ ^ 2)
  (hI : DecayInequalities G.toSystem (realOfRows n n c.decay.P) c.decay.toDecayConstants τ)
  (hX : G.toSystem.A *ᵥ realOfList n c.xinf + G.toSystem.B *ᵥ realOfList m v = 0)
  (hγ : c.decay.γ ≤ c.g ^ 2) (hg : 0 ≤ c.g)
include hF hI hX hγ hg

/-- One accepted step gives the row's bounds and the enclosure at the next grid time. -/
private theorem row_encl {b b' : BandRow} {q q' : GridPoint} (hb : 0 ≤ (b.t : ℝ))
    (hstep : c.stepOk G v o b b' q q' = true)
    (hz : nrm F (zc c G b.t - realOfList n q.c) ≤ q.r) :
    (b.t : ℝ) ≤ b'.t ∧ (∀ t ∈ Icc (b.t : ℝ) b'.t, (b.lo : ℝ) ≤ Yc c G o t ∧ Yc c G o t ≤ b.hi) ∧
      nrm F (zc c G b'.t - realOfList n q'.c) ≤ q'.r := by
  simp only [stepOk, Bool.and_eq_true, decide_eq_true_eq] at hstep
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hh, hδ⟩, hchk⟩, hs⟩, hsl⟩, hl₁⟩, hl₂⟩, hu₁⟩, hu₂⟩ := hstep
  have htt : (b.t : ℝ) + ((b'.t - b.t : ℚ) : ℝ) = b'.t := by push_cast; ring
  have hz' : nrm F (zc c G b'.t - realOfList n q'.c) ≤ q'.r := by
    have := step_nrm hF hI hh hz hδ hchk
    rw [htt] at this
    push_cast at this
    linarith
  have hlt : (b.t : ℝ) ≤ b'.t := by exact_mod_cast (show b.t ≤ b'.t by linarith)
  refine ⟨hlt, fun t ht => ?_, hz'⟩
  have e₁ := abs_Yc_sub_le hF hI hγ hg (o := o) hz
  have e₂ := abs_Yc_sub_le hF hI hγ hg (o := o) hz'
  have hder : ∀ x ∈ Icc (b.t : ℝ) b'.t, HasDerivWithinAt (Yc c G o)
      ((G.toSystem.C *ᵥ (exp (x • G.toSystem.A) *ᵥ (G.toSystem.B *ᵥ realOfList m v))) o)
      (Icc (b.t : ℝ) b'.t) x := fun x hx =>
    (hasDerivWithinAt_Yc hX (hb.trans hx.1)).mono fun y hy => hb.trans hy.1
  have hbd : ∀ x ∈ Icc (b.t : ℝ) b'.t,
      ‖(G.toSystem.C *ᵥ (exp (x • G.toSystem.A) *ᵥ (G.toSystem.B *ᵥ realOfList m v))) o‖ ≤
        (q.s : ℝ) := fun x hx => by
    rw [Real.norm_eq_abs]
    exact abs_slope_le hI rfl hb hs hsl rfl hx.1
  have m₁ := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le hder hbd
    ⟨le_rfl, hlt⟩ ht
  have m₂ := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le hder hbd ht
    ⟨hlt, le_rfl⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.2 ht.1 : (0 : ℝ) ≤ t - b.t)] at m₁
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.2 ht.2 : (0 : ℝ) ≤ b'.t - t)] at m₂
  have hl₁ : ((b.lo + q.s * (b'.t - b.t) / 2 : ℚ) : ℝ) ≤
      ((c.yinf G o + outDev G o q.c - c.g * q.r : ℚ) : ℝ) := by exact_mod_cast hl₁
  have hl₂ : ((b.lo + q.s * (b'.t - b.t) / 2 : ℚ) : ℝ) ≤
      ((c.yinf G o + outDev G o q'.c - c.g * q'.r : ℚ) : ℝ) := by exact_mod_cast hl₂
  have hu₁ : ((c.yinf G o + outDev G o q.c + c.g * q.r : ℚ) : ℝ) ≤
      ((b.hi - q.s * (b'.t - b.t) / 2 : ℚ) : ℝ) := by exact_mod_cast hu₁
  have hu₂ : ((c.yinf G o + outDev G o q'.c + c.g * q'.r : ℚ) : ℝ) ≤
      ((b.hi - q.s * (b'.t - b.t) / 2 : ℚ) : ℝ) := by exact_mod_cast hu₂
  push_cast at hl₁ hl₂ hu₁ hu₂ e₁ e₂
  rw [abs_le] at e₁ e₂ m₁ m₂
  have hs' : (0 : ℝ) ≤ q.s := by exact_mod_cast hs
  rcases le_total (t - b.t) ((b'.t - b.t) / 2) with hc | hc
  · have : (q.s : ℝ) * (t - b.t) ≤ q.s * (b'.t - b.t) / 2 := by nlinarith
    constructor <;> linarith [e₁.1, e₁.2, m₁.1, m₁.2]
  · have : (q.s : ℝ) * (b'.t - t) ≤ q.s * (b'.t - b.t) / 2 := by nlinarith
    constructor <;> linarith [e₂.1, e₂.2, m₂.1, m₂.2]

omit hX in
/-- An accepted last row bounds the response from its time on. -/
private theorem tail_encl {b : BandRow} {q : GridPoint}
    (htail : c.tailOk G o b q = true) (hz : nrm F (zc c G b.t - realOfList n q.c) ≤ q.r) :
    ∀ t : ℝ, (b.t : ℝ) ≤ t → (b.lo : ℝ) ≤ Yc c G o t ∧ Yc c G o t ≤ b.hi := by
  intro t ht
  simp only [tailOk, Bool.and_eq_true, decide_eq_true_eq] at htail
  obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := htail
  set C₁ := realOfList n q.c
  have hQ : ((quadForm n c.decay.P q.c : ℚ) : ℝ) = nrm F C₁ ^ 2 := by
    rw [cast_quadForm, hF]
  have hg' : (0 : ℝ) ≤ c.g := by exact_mod_cast hg
  have hgc : ∀ e : ℚ, 0 ≤ e → c.g ^ 2 * quadForm n c.decay.P q.c ≤ e ^ 2 →
      (c.g : ℝ) * nrm F C₁ ≤ e := fun e he h => by
    have h : ((c.g ^ 2 * quadForm n c.decay.P q.c : ℚ) : ℝ) ≤ ((e ^ 2 : ℚ) : ℝ) := by
      exact_mod_cast h
    push_cast at h
    rw [hQ, ← mul_pow] at h
    exact (pow_le_pow_iff_left₀ (by positivity) (by exact_mod_cast he) two_ne_zero).1 h
  have hzt : zc c G t = exp ((t - b.t) • G.toSystem.A) *ᵥ zc c G b.t := by
    rw [← zc_add]; congr 1; ring
  have hn : nrm F (zc c G t) ≤ q.r + nrm F C₁ := by
    rw [hzt]
    refine (nrm_exp_le hF hI _ (by linarith)).trans ?_
    calc nrm F (zc c G b.t) = nrm F ((zc c G b.t - C₁) + C₁) := by rw [sub_add_cancel]
      _ ≤ _ := (nrm_add_le F _ _).trans (by linarith)
  have hout := (abs_out_le hF hI (o := o) hγ hg (zc c G t)).trans
    (mul_le_mul_of_nonneg_left hn hg')
  have e₁ := hgc _ h₁ h₃
  have e₂ := hgc _ h₂ h₄
  push_cast at e₁ e₂
  rw [abs_le] at hout
  simp only [Yc]
  constructor <;> nlinarith [hout.1, hout.2]

/-- The induction along the rows. -/
private theorem rows_encl : ∀ {rows : List BandRow} {pts : List GridPoint} {b : BandRow}
    {q : GridPoint}, rows.head? = some b → pts.head? = some q → c.rowsOk G v o rows pts = true →
    0 ≤ (b.t : ℝ) → nrm F (zc c G b.t - realOfList n q.c) ≤ q.r →
    StepBand.EnclosesRows (Yc c G o) rows := by
  intro rows
  induction rows with
  | nil => intro _ _ _ hb; simp at hb
  | cons b₀ rest ih =>
    intro pts b q hb hq h h0 hz
    simp only [List.head?_cons, Option.some.injEq] at hb
    subst hb
    cases pts with
    | nil => simp at hq
    | cons q₀ ps =>
      simp only [List.head?_cons, Option.some.injEq] at hq
      subst hq
      cases rest with
      | nil =>
        cases ps with
        | nil => exact tail_encl hF hI hγ hg h hz
        | cons _ _ => simp [rowsOk] at h
      | cons b' bs =>
        cases ps with
        | nil => simp [rowsOk] at h
        | cons q' qs =>
          rw [rowsOk, Bool.and_eq_true] at h
          obtain ⟨hle, hrow, hz'⟩ := row_encl hF hI hX hγ hg h0 h.1 hz
          exact ⟨hle, hrow, ih (pts := q' :: qs) rfl rfl h.2 (h0.trans hle) hz'⟩

end Sound3

/-- The real final state from an accepted check. -/
private theorem equilibrium_of_sumIsZero
    (h : sumIsZero n (rowsMulVec n n G.A c.xinf) (rowsMulVec n m G.B v) = true) :
    G.toSystem.A *ᵥ realOfList n c.xinf + G.toSystem.B *ᵥ realOfList m v = 0 := by
  have := eq_neg_of_sumIsZero h
  rw [realOfList_rowsMulVec, realOfList_rowsMulVec] at this
  change realOfRows n n G.A *ᵥ _ + realOfRows n m G.B *ᵥ _ = 0
  rw [this, neg_add_cancel]

/-- The step response at output `o` is the curve of the proof, for `t ≥ 0`. -/
private theorem stepResponse_eq_Yc (hG : G.check = true)
    (hX : G.toSystem.A *ᵥ realOfList n c.xinf + G.toSystem.B *ᵥ realOfList m v = 0) {t : ℝ}
    (ht : 0 ≤ t) : G.toSystem.stepResponse (realOfList m v) t o = Yc c G o t := by
  rw [LTISystem.stepResponse_eq hX ht, RatLTI.toSystem_D G hG, zero_mulVec, add_zero, Yc, zc,
    mulVec_neg, mulVec_neg, yinf, cast_getD_rowsMulVec]
  simp only [Pi.sub_apply, Pi.neg_apply]
  rfl

/-- **Soundness of the step-band checker.** If the kernel accepts `c` for the band `band`, the
model `G`, the step input `v` and the output `o`, then `band` encloses the step response
`t ↦ (LTISystem.stepResponse G.toSystem v t) o` of the real system of `G`: on each row's
interval, and after the last row's time. -/
theorem encloses {band : StepBand} (h : c.check G v o band = true) :
    band.Encloses fun t => G.toSystem.stepResponse (realOfList m v) t o := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hd, hX⟩, hg⟩, hγ⟩, hhead⟩, hrows⟩ := h
  have hI := DecayCert.decayInequalities hd
  have hG : G.check = true := by
    simp only [DecayCert.check, Bool.and_eq_true] at hd
    exact hd.1.1.1.1.1.1.1.1.1.1.1
  have hX := equilibrium_of_sumIsZero hX
  obtain ⟨F, hF⟩ := (posSemidef_P hI).exists_dotProduct_mulVec_eq_norm_sq
  cases hb : band.rows with
  | nil => rw [hb] at hhead; simp [headOk] at hhead
  | cons b rest =>
    cases hp : c.points with
    | nil => rw [hb, hp] at hhead; simp [headOk] at hhead
    | cons q ps =>
      rw [hb, hp] at hhead hrows
      simp only [headOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hhead
      obtain ⟨⟨hb0, hc⟩, hr⟩ := hhead
      have hc := eq_neg_of_sumIsZero hc
      have h0 : nrm F (zc c G b.t - realOfList n q.c) ≤ q.r := by
        simp [zc, hb0, hc, nrm, hr]
      refine ⟨by simp [hb, hb0], ?_⟩
      rw [hb]
      refine StepBand.enclosesRows_congr (t₀ := 0) (fun t ht => ?_) rfl (by simp [hb0])
        (rows_encl hF hI hX hγ hg rfl rfl hrows (by simp [hb0]) h0)
      exact (stepResponse_eq_Yc hG hX ht).symm

/-- **The certified band as functions.** If the kernel accepts `c`, then
`lo band t ≤ y t ≤ hi band t` for every `t ≥ 0`, where `y` is the step response of the real
system of `G` to `v` at output `o`. -/
theorem lo_le_and_le_hi {band : StepBand} (h : c.check G v o band = true) {t : ℝ} (ht : 0 ≤ t) :
    band.lo t ≤ G.toSystem.stepResponse (realOfList m v) t o ∧
      G.toSystem.stepResponse (realOfList m v) t o ≤ band.hi t :=
  (encloses h).lo_le_and_le_hi ht

/-- **The certified final value.** If the kernel accepts `c`, the step response at output `o`
tends to the rational final value `c.yinf G o = (C x∞)_o`. -/
theorem tendsto_stepResponse {band : StepBand} (h : c.check G v o band = true) :
    Tendsto (fun t => G.toSystem.stepResponse (realOfList m v) t o) atTop
      (𝓝 (c.yinf G o : ℝ)) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hd, hX⟩, -⟩, -⟩, -⟩, -⟩ := h
  have hG : G.check = true := by
    simp only [DecayCert.check, Bool.and_eq_true] at hd
    exact hd.1.1.1.1.1.1.1.1.1.1.1
  have hX := equilibrium_of_sumIsZero hX
  have := ((continuous_apply o).tendsto _).comp (LTISystem.tendsto_stepResponse
    (DecayCert.decayInequalities hd).isExponentiallyStable hX)
  rw [RatLTI.toSystem_D G hG, zero_mulVec, add_zero] at this
  rw [yinf, cast_getD_rowsMulVec]
  exact this

end StepBandCert

end Cslib.LinearAlgebra
