/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ColumnGateDigits

/-!
# Capped ports of narrow rows

The machine realises the ports of a narrow row backwards: from a target `y` it counts the
exposed ports reaching `y` and drops the whole column if there are more than `K` of them. A
port is exposed when its source lies in the source mask and the finite approximations of the
clamped first signal and padded rank pass the correction test, as in
`SourceTour.retainedExposure`. The capped view keeps exactly these ports of a port system.

Dropping the other ports loses nothing: a port that fails the correction test carries a zero
entry, and a column with more than `K ≥ colCap - 1` exposed ports has a closed incoming gate,
since every exposed port has auxiliary score one.

## Main definitions

* `RowKind.isCorrection`: the correction kinds, those of the narrow rows.
* `PortSystem.Exposed`: the source and correction test of a port, on finite approximations.
* `PortSystem.inCount`: the number of exposed ports reaching a target.
* `PortSystem.capPos`: the exposed ports into columns with at most `K` exposed ports.
* `PortSystem.capAt`: a port system with the correction rows of one budget capped.

## Main results

* `PortSystem.inCount_eq_card`: each source has at most one port reaching a target.
* `PortSystem.rowEst_eq_zero_of_capPos_eq_none`: a dropped port of a narrow row is zero.
* `PortSystem.exists_capPos_eq_some`: a nonzero entry of a narrow row keeps its port.
* `PortSystem.sparse_row_capPos`: a narrow row is the sum of its capped ports.
* `PortSystem.coversRowsAt_capAt`: capping the correction rows preserves coverage.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Finset Cslib Cslib.RowCompression

/-- The correction kinds `pilotCorr` and `corr`, whose tasks have narrow multipliers. They are
the kinds of the left factors of products. -/
@[expose] def RowKind.isCorrection {S : Type} : RowKind S → Bool
  | .pilotCorr _ | .corr _ => true
  | _ => false

/-- The left factor of a product has a correction kind. -/
theorem RowKind.isCorrection_of_leftFactor {S : Type} {T : ℕ} {kind κ : RowKind S}
    (h : kind.leftFactor T = some κ) : κ.isCorrection = true := by
  rcases kind with _ | j | (_ | i) | (_ | i) | (_ | i) <;>
    simp only [RowKind.leftFactor, Option.some.injEq, reduceCtorEq] at h <;> subst h <;> rfl

variable {HP : FourthRootHierarchyParams 16 1 16 32 8} {P : ℕ} [Fact P.Prime]
  {B : HierarchyBase HP} {E : ℕ → Estimates P HP} {N : ℕ}

omit [Fact P.Prime] in
/-- The tasks with detectors are those of correction kind. -/
theorem RowTask.detectors_isSome (τ : RowTask P HP) :
    τ.detectors.isSome = τ.kind.isCorrection := by
  unfold RowTask.detectors
  cases τ.kind <;> rfl

namespace PortSystem

variable (Q : PortSystem B E N) (τ : RowTask P HP) (m : ℕ) (σ : Environment P 3)
  (entry : ZMod P → ZMod P → ℝ) (rank : ZMod P → ℝ)

/-- A port from `x` to `y` is exposed when `x` is in the source mask and the approximations
`entry x y` of the clamped first signal and `rank x` of the padded rank pass the correction
test. These are the two values that `SourceTour.retainedExposure` reads. -/
@[expose] def Exposed (x y : ZMod P) : Prop :=
  τ.frame.X (copyBase P HP) σ x ∧ RowAccessClass.correction.Admits HP.θ (entry x y) (rank x)

open Classical in
/-- The number of exposed ports `(x, p)` reaching `y`. -/
@[expose] noncomputable def inCount (y : ZMod P) : ℕ :=
  #{c : ZMod P × Fin N | Q.pos τ m σ c.1 c.2 = some y ∧ Exposed τ σ entry rank c.1 y}

open Classical in
/-- The exposed ports into columns with at most `K` exposed ports. -/
@[expose] noncomputable def capPos (K : ℕ) (x : ZMod P) (p : Fin N) : Option (ZMod P) :=
  (Q.pos τ m σ x p).filter fun y =>
    decide (Exposed τ σ entry rank x y ∧ Q.inCount τ m σ entry rank y ≤ K)

variable {Q τ m σ entry rank}

theorem capPos_eq_some_iff {K : ℕ} {x : ZMod P} {p : Fin N} {y : ZMod P} :
    Q.capPos τ m σ entry rank K x p = some y ↔
      Q.pos τ m σ x p = some y ∧ Exposed τ σ entry rank x y ∧
        Q.inCount τ m σ entry rank y ≤ K := by
  classical
  simp [capPos, Option.filter_eq_some_iff]

/-- Different capped ports of a source have different positions. -/
theorem capPos_inj {K : ℕ} {x : ZMod P} {p p' : Fin N} {y : ZMod P}
    (h : Q.capPos τ m σ entry rank K x p = some y)
    (h' : Q.capPos τ m σ entry rank K x p' = some y) : p = p' :=
  Q.pos_inj τ m σ x p p' y (capPos_eq_some_iff.mp h).1 (capPos_eq_some_iff.mp h').1

open Classical in
/-- Each source has at most one port reaching `y`, so `inCount` counts exposed sources. -/
theorem inCount_eq_card (y : ZMod P) :
    Q.inCount τ m σ entry rank y =
      #{x | (∃ p, Q.pos τ m σ x p = some y) ∧ Exposed τ σ entry rank x y} := by
  unfold inCount
  rw [← card_image_of_injOn (f := Prod.fst)]
  · congr 1
    ext x
    simp only [mem_image, mem_filter, mem_univ, true_and, Prod.exists, exists_and_right,
      exists_eq_right]
  · rintro ⟨x, p⟩ hc ⟨x', p'⟩ hc' (rfl : x = x')
    have h := (mem_filter.mp (mem_coe.mp hc)).2.1
    have h' := (mem_filter.mp (mem_coe.mp hc')).2.1
    rw [Q.pos_inj τ m σ x p p' y h h']

open Classical in
/-- **A dropped port of a narrow row is zero.** The approximations are those the machine reads:
of the first signal and padded rank of the clamped state, within `θ / 10000` at every source.
A port failing the source or correction test has a zero entry. A column with more than
`K ≥ colCap - 1` exposed ports has a closed incoming gate, because exposed ports have auxiliary
score one. -/
theorem rowEst_eq_zero_of_capPos_eq_none (p : EstimatorParams) (b : ℕ)
    (hτ : τ.detectors.isSome = true)
    (hb : HP.θ + 64 * (scaleCount HP + 1) * lineCap HP ≤ (2 : ℝ) ^ b)
    (hζ : 0 < p.ζ) (hζ1 : p.ζ ≤ 1) (hE : ∀ m, (E m).Shaped)
    (htable : ∀ x y, taskTable p B E m τ (taskFn p τ) σ x y =
      taskClamped p B E m b τ (taskFn p τ) σ x y)
    (he : ∀ x, τ.frame.X (copyBase P HP) σ x → ∀ y,
      |(taskClampedState p B E m b τ σ x).row y 0 - entry x y| ≤ HP.θ / 10000)
    (hr : ∀ x, τ.frame.X (copyBase P HP) σ x →
      |firstRank {z | τ.frame.Y (copyBase P HP) τ.frame.a σ z} HP.K
          (taskClampedState p B E m b τ σ x).defaultValue
          (taskClampedState p B E m b τ σ x).row - rank x| ≤ HP.θ / 10000)
    {K : ℕ} (hK : colCap HP ≤ K + 1) {x : ZMod P} {q : Fin N} {y : ZMod P}
    (hpos : Q.pos τ m σ x q = some y) (hcap : Q.capPos τ m σ entry rank K x q = none) :
    rowEst p B E m τ σ x y = 0 := by
  have hdrop : ¬(Exposed τ σ entry rank x y ∧ Q.inCount τ m σ entry rank y ≤ K) := fun h =>
    absurd (capPos_eq_some_iff.mpr ⟨hpos, h⟩) (by simp [hcap])
  by_cases hexp : Exposed τ σ entry rank x y
  · -- More than `K` exposed sources close the incoming gate.
    have hover : K < Q.inCount τ m σ entry rank y := lt_of_not_ge fun h => hdrop ⟨hexp, h⟩
    have hcard : colCap HP ≤ (({z | τ.frame.X (copyBase P HP) σ z} : Finset (ZMod P)).filter
        fun z => RowAccessClass.correction.Admits HP.θ (entry z y) (rank z)).card := by
      refine hK.trans (hover.trans_le ?_)
      rw [inCount_eq_card]
      refine card_le_card fun z hz => ?_
      obtain ⟨-, -, hzX, hzA⟩ := mem_filter.mp hz
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨hzX, hzA⟩
    exact rowEst_zero_of_correction_overfull p m b τ hτ hb hζ.le hζ1 hE σ y
      (fun z => entry z y) rank (fun z hz => he z (mem_filter.mp (mem_filter.mp hz).1).2 y)
      (fun z hz => hr z (mem_filter.mp (mem_filter.mp hz).1).2) hcard x
  · by_cases hx : τ.frame.X (copyBase P HP) σ x
    · -- A nonzero narrow entry passes the correction test.
      by_contra hne
      have hpre : preTable p B E m τ σ x y ≠ 0 := fun h0 => hne (by simp [rowEst, h0])
      have htab : taskTable p B E m τ (taskFn p τ) σ x y ≠ 0 := fun h0 =>
        hpre (by simp [preTable, h0])
      rw [htable] at htab
      exact hexp ⟨hx, RowAccessClass.correction_of_taskFn_ne_zero p hτ htab (he x hx y) (hr x hx)⟩
    · exact rowEst_zero_off_source hζ τ σ x y hx

open Classical in
/-- **A nonzero entry of a narrow row keeps its port** in the capped view, under the hypotheses
of `rowEst_eq_zero_of_capPos_eq_none` and if the port system covers the row's budget. -/
theorem exists_capPos_eq_some (p : EstimatorParams) {e₀ : ZMod P → ℝ}
    {Q : PortSystem B (estimates p B e₀) N} (b : ℕ) (hτ : τ.detectors.isSome = true)
    (hb : HP.θ + 64 * (scaleCount HP + 1) * lineCap HP ≤ (2 : ℝ) ^ b)
    (hζ : 0 < p.ζ) (hζ1 : p.ζ ≤ 1) (hE : ∀ m, (estimates p B e₀ m).Shaped)
    (htable : ∀ x y, taskTable p B (estimates p B e₀) m τ (taskFn p τ) σ x y =
      taskClamped p B (estimates p B e₀) m b τ (taskFn p τ) σ x y)
    (he : ∀ x, τ.frame.X (copyBase P HP) σ x → ∀ y,
      |(taskClampedState p B (estimates p B e₀) m b τ σ x).row y 0 - entry x y| ≤
        HP.θ / 10000)
    (hr : ∀ x, τ.frame.X (copyBase P HP) σ x →
      |firstRank {z | τ.frame.Y (copyBase P HP) τ.frame.a σ z} HP.K
          (taskClampedState p B (estimates p B e₀) m b τ σ x).defaultValue
          (taskClampedState p B (estimates p B e₀) m b τ σ x).row - rank x| ≤ HP.θ / 10000)
    {K : ℕ} (hK : colCap HP ≤ K + 1) (hcover : Q.CoversRowsAt m) {x y : ZMod P}
    (hy : (estimates p B e₀ m).row τ σ x y ≠ 0) :
    ∃ q, Q.capPos τ m σ entry rank K x q = some y := by
  obtain ⟨q, hq⟩ := hcover τ σ x y hy
  refine ⟨q, ?_⟩
  cases hcap : Q.capPos τ m σ entry rank K x q with
  | none =>
    rw [estimates_row_eq] at hy
    exact absurd (rowEst_eq_zero_of_capPos_eq_none p b hτ hb hζ hζ1 hE htable he hr hK hq hcap)
      hy
  | some y' => rw [← Option.some.inj ((capPos_eq_some_iff.mp hcap).1.symm.trans hq)]

open Classical in
/-- **A narrow row of the estimates is the sum of its capped ports**, under the hypotheses of
`rowEst_eq_zero_of_capPos_eq_none` and if the port system covers the row's budget. -/
theorem sparse_row_capPos (p : EstimatorParams) {e₀ : ZMod P → ℝ}
    {Q : PortSystem B (estimates p B e₀) N} (b : ℕ) (hτ : τ.detectors.isSome = true)
    (hb : HP.θ + 64 * (scaleCount HP + 1) * lineCap HP ≤ (2 : ℝ) ^ b)
    (hζ : 0 < p.ζ) (hζ1 : p.ζ ≤ 1) (hE : ∀ m, (estimates p B e₀ m).Shaped)
    (htable : ∀ x y, taskTable p B (estimates p B e₀) m τ (taskFn p τ) σ x y =
      taskClamped p B (estimates p B e₀) m b τ (taskFn p τ) σ x y)
    (he : ∀ x, τ.frame.X (copyBase P HP) σ x → ∀ y,
      |(taskClampedState p B (estimates p B e₀) m b τ σ x).row y 0 - entry x y| ≤
        HP.θ / 10000)
    (hr : ∀ x, τ.frame.X (copyBase P HP) σ x →
      |firstRank {z | τ.frame.Y (copyBase P HP) τ.frame.a σ z} HP.K
          (taskClampedState p B (estimates p B e₀) m b τ σ x).defaultValue
          (taskClampedState p B (estimates p B e₀) m b τ σ x).row - rank x| ≤ HP.θ / 10000)
    {K : ℕ} (hK : colCap HP ≤ K + 1) (hcover : Q.CoversRowsAt m) (x : ZMod P) :
    SparseSum (Q.capPos τ m σ entry rank K x) (Q.val τ m σ x)
      ((estimates p B e₀ m).row τ σ x) := by
  have hzero {q : Fin N} {y : ZMod P} (hpos : Q.pos τ m σ x q = some y)
      (hcap : Q.capPos τ m σ entry rank K x q = none) : (estimates p B e₀ m).row τ σ x y = 0 := by
    rw [estimates_row_eq]
    exact rowEst_eq_zero_of_capPos_eq_none p b hτ hb hζ hζ1 hE htable he hr hK hpos hcap
  have hval : (fun q => (Q.capPos τ m σ entry rank K x q).elim 0
      ((estimates p B e₀ m).row τ σ x)) = Q.val τ m σ x := by
    funext q
    unfold val
    cases hcap : Q.capPos τ m σ entry rank K x q with
    | some y => rw [(capPos_eq_some_iff.mp hcap).1]
    | none =>
      cases hpos : Q.pos τ m σ x q with
      | none => rfl
      | some y => exact (hzero hpos hcap).symm
  rw [← hval]
  exact SparseSum.of_ports (fun q q' y h h' => capPos_inj h h')
    fun y hy => exists_capPos_eq_some p b hτ hb hζ hζ1 hE htable he hr hK hcover hy

open Classical in
/-- The port system `Q` with the rows of correction kind at budget `M` replaced by their capped
ports, with column cap `K` and the approximations `entry τ σ` and `rank τ σ` of each row. -/
@[expose] noncomputable def capAt (Q : PortSystem B E N) (M K : ℕ)
    (entry : RowTask P HP → Environment P 3 → ZMod P → ZMod P → ℝ)
    (rank : RowTask P HP → Environment P 3 → ZMod P → ℝ) : PortSystem B E N :=
  { Q with
    pos := fun τ m σ =>
      if m = M ∧ τ.kind.isCorrection = true then Q.capPos τ M σ (entry τ σ) (rank τ σ) K
      else Q.pos τ m σ
    pos_inj := by
      intro τ m σ x q q' y h h'
      split_ifs at h h' with hc
      · exact capPos_inj h h'
      · exact Q.pos_inj τ m σ x q q' y h h' }

open Classical in
/-- **Capping the correction rows of a budget preserves coverage**, under the hypotheses of
`rowEst_eq_zero_of_capPos_eq_none` at every correction row of that budget. -/
theorem coversRowsAt_capAt (p : EstimatorParams) {e₀ : ZMod P → ℝ}
    {Q : PortSystem B (estimates p B e₀) N} {M K : ℕ}
    {entry : RowTask P HP → Environment P 3 → ZMod P → ZMod P → ℝ}
    {rank : RowTask P HP → Environment P 3 → ZMod P → ℝ} (b : ℕ)
    (hb : HP.θ + 64 * (scaleCount HP + 1) * lineCap HP ≤ (2 : ℝ) ^ b)
    (hζ : 0 < p.ζ) (hζ1 : p.ζ ≤ 1) (hE : ∀ m, (estimates p B e₀ m).Shaped)
    (htable : ∀ τ σ, τ.kind.isCorrection = true → ∀ x y,
      taskTable p B (estimates p B e₀) M τ (taskFn p τ) σ x y =
        taskClamped p B (estimates p B e₀) M b τ (taskFn p τ) σ x y)
    (he : ∀ τ σ, τ.kind.isCorrection = true → ∀ x, τ.frame.X (copyBase P HP) σ x → ∀ y,
      |(taskClampedState p B (estimates p B e₀) M b τ σ x).row y 0 - entry τ σ x y| ≤
        HP.θ / 10000)
    (hr : ∀ τ σ, τ.kind.isCorrection = true → ∀ x, τ.frame.X (copyBase P HP) σ x →
      |firstRank {z | τ.frame.Y (copyBase P HP) τ.frame.a σ z} HP.K
          (taskClampedState p B (estimates p B e₀) M b τ σ x).defaultValue
          (taskClampedState p B (estimates p B e₀) M b τ σ x).row - rank τ σ x| ≤
        HP.θ / 10000)
    (hK : colCap HP ≤ K + 1) {m : ℕ} (hcover : Q.CoversRowsAt m) :
    (Q.capAt M K entry rank).CoversRowsAt m := by
  intro τ σ x y hy
  by_cases hc : m = M ∧ τ.kind.isCorrection = true
  · obtain ⟨rfl, hc⟩ := hc
    have hτ : τ.detectors.isSome = true := (RowTask.detectors_isSome τ).trans hc
    obtain ⟨q, hq⟩ := exists_capPos_eq_some p b hτ hb hζ hζ1 hE (htable τ σ hc) (he τ σ hc)
      (hr τ σ hc) hK hcover hy
    exact ⟨q, by simp only [capAt, hc, and_self, ↓reduceIte, hq]⟩
  · obtain ⟨q, hq⟩ := hcover τ σ x y hy
    exact ⟨q, by simp only [capAt, hc, ↓reduceIte, hq]⟩

end PortSystem

end Matrix.HierarchyParams.H4RankEnvironment
