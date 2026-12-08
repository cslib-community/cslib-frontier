/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.CommonSuppliers
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Foundations.Geometry.LampGraph
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The pointwise certificate from the lamp sources

A conditional step towards the pointwise sparse-support certificate
[Anonymous, Theorem 17][Anonymous2026MonotoneCNF]; it is not Theorem 17 itself. Theorem 17 is
stated for a characteristic without ports. Here the spaces of that characteristic are replaced by a
class of spaces bundled with the results of [OpenAI2026HamiltonianPermanent] that the proof uses
(`Cslib.Placement.LampSources`): a class of complete CAT(0) spaces, closed under finite `ℓ²`
powers, with the lamp placement lemma (Lemma 7.3, `Cslib.Placement.LampPlacement`) and tangent
cones in the class (Section 7.4) as hypotheses. The coordinate exchange (Equation (7.1)) holds in
every complete CAT(0) space (`Cslib.CAT0.expect_dist_sq_le_sum_expect_update`). From these the file
proves the certificate (`Cslib.Placement.exists_certificate_eventually_of_lampSources`), with
constants depending on the lamp placement constant `c₀` of the class. Proving the two hypotheses for
the spaces of a characteristic without ports, which connects the class to the ports predicates, is
open and tracked by #8623.

The proof follows the manuscript. With `m = log₂ d`, `Q = log₂ (2 d² |D|)`, `r = ⌈2 Q / m⌉` and
`S = r m`, the arrays have `J = B r` digits in `Fin d`, `B` lamps of `r` digits each, so each lamp
takes `d ^ r = 2 ^ S` values. The labels are the translates `S_f + h` and a reference label
(`Cslib.Placement.Lamp.Adj`); a label change costs `S` and a digit move
`b = 3 + log₂ J + log₂ (2 t)`, where `t` bounds the list sizes (`t = ⌊d ^ α⌋` for large `d`). The
lamp placement lemma gives a placement with mean squared distance at least `c₀ B S` between
independent uniform reference arrays; common suppliers (`Cslib.Placement.exists_commonSuppliers`)
and symmetrization (`Cslib.CAT0.EuclideanCone.le_pairing_symmetrize`) give the certificate with
pairing at least `√(c₀ m) / 8` and `|Z_f|² ≤ 4 S` once `B ≥ 16 / c₀` and `b ≤ c₀ m / 16`
(`Cslib.Placement.exists_certificate_of_lampSources`). For large `d` this holds when
`α + η < min(1, c₀) / 32`, since `3 log₂ d ≤ d ^ η` eventually.

The budgets `Q` and `b` are real numbers here, where the manuscript rounds them up. Lemma 7.3 asks
that the entropy rate of the padded walk be at most a constant times the mean budget; the manuscript
checks this with a prefix code in which a hold costs one bit, and the hypothesis here is stated with
that prefix code, through its Kraft inequality.

## Main definitions

* `Cslib.Placement.LampPlacement`: the lamp placement lemma, as a proposition about a class.
* `Cslib.Placement.LampSources`: a class of spaces with the results it is used through.

## Main results

* `Cslib.Placement.exists_certificate_of_lampSources`: the certificate for given parameters.
* `Cslib.Placement.exists_certificate_eventually_of_lampSources`: the certificate for large `d`,
  with natural logarithms, from the lamp sources.

## References

* [Anonymous, *A Monotone 2-CNF with an Exponential Lower Bound for Syntactically Multilinear
  Circuits*, Section 8][Anonymous2026MonotoneCNF]
* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Lemma 7.3,
  Equation (7.1) and Section 7.4][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset Real Cslib.CAT0

namespace Cslib.Placement

/-- The lamp of a digit: the `B r` digits form `B` lamps of `r` digits each. -/
@[expose] def lampOf {B r : ℕ} (j : Fin (B * r)) : Fin B :=
  (finProdFinEquiv.symm j).1

/-- **Lamp placement** [OpenAI2026HamiltonianPermanent, Lemma 7.3], as a proposition about a class
of spaces with constants `c₀` and `B₀`. For `B ≥ B₀` lamps of `r` digits in `Fin d`, each taking
`2 ^ S` values with `S = r log₂ d`, and a connected graph on the arrays with list labels and a
reference label, whose moves change the label or one lamp, with symmetric budgets in `[1, S]` and a
prefix code with one-bit holds (the Kraft inequality), some placement in a member respects the
budgets and has mean squared distance at least `c₀ B S` between independent uniform arrays with the
reference label. Taken as a hypothesis; its proof for the spaces of the manuscript is open (#8623).
-/
@[expose] def LampPlacement (Mem : (Y : Type) → [MetricSpace Y] → Prop) (c₀ : ℝ) (B₀ : ℕ) : Prop :=
  ∀ (B r d : ℕ) (L : Type) [Fintype L]
    (Adj : (Fin (B * r) → Fin d) × Option L → (Fin (B * r) → Fin d) × Option L → Prop)
    [DecidableRel Adj]
    (c : (Fin (B * r) → Fin d) × Option L → (Fin (B * r) → Fin d) × Option L → ℝ),
    B₀ ≤ B → 1 ≤ r → 2 ≤ d →
    (∀ u v, Adj u v → Adj v u) → (∀ u v, c u v = c v u) →
    (∀ u v, Relation.ReflTransGen Adj u v) →
    (∀ u v, Adj u v → 1 ≤ c u v ∧ c u v ≤ r * logb 2 d) →
    (∀ u v, Adj u v → u.1 = v.1 ∨ (u.2 = v.2 ∧ ∃ b : Fin B, ∀ j, lampOf j ≠ b → u.1 j = v.1 j)) →
    (∀ u, 1 / 2 + ∑ v, (if Adj u v then (2 : ℝ) ^ (-c u v) else 0) ≤ 1) →
    ∃ (Y : Type) (_ : MetricSpace Y) (z : (Fin (B * r) → Fin d) × Option L → Y), Mem Y ∧
      (∀ u v, Adj u v → dist (z u) (z v) ^ 2 ≤ c u v) ∧
      c₀ * B * (r * logb 2 d) * (Fintype.card (Fin (B * r) → Fin d) : ℝ) ^ 2 ≤
        ∑ g, ∑ g', dist (z (g, none)) (z (g', none)) ^ 2

/-- **The lamp sources**: a class of spaces with the properties and the results of
[OpenAI2026HamiltonianPermanent] that the pointwise certificate uses: its members are complete
CAT(0) spaces, it is closed under finite `ℓ²` powers, it has the lamp placement lemma with constants
`c₀ > 0` and `B₀`, and its members have tangent cones in the class. The manuscript uses these
results for the spaces of a characteristic without ports; their proofs there are open (#8623). -/
structure LampSources where
  /-- Membership in the class. -/
  Mem : (Y : Type) → [MetricSpace Y] → Prop
  cat0 : ∀ (Y : Type) [MetricSpace Y], Mem Y → CompleteCAT0Space Y
  pow : ∀ (Y : Type) [MetricSpace Y] (G : Type) [Fintype G], Mem Y →
    Mem (PiLp 2 fun _ : G => Y)
  /-- The constant of the lamp placement lemma. -/
  c₀ : ℝ
  c₀_pos : 0 < c₀
  /-- The number of lamps from which the lamp placement lemma holds. -/
  B₀ : ℕ
  lampPlacement : LampPlacement Mem c₀ B₀
  tangent : ∀ (Y : Type) [MetricSpace Y], Mem Y → ∀ o : Y, ∃ T : Cslib.CAT0.TangentCone Y o, Mem T.C

/-- The translate `S + h` of a set of sites. -/
private def translate {d : ℕ} (S : Finset (Fin d)) (h : Fin d) : Finset (Fin d) :=
  S.image (· + h)

private theorem mem_translate {d : ℕ} [NeZero d] {S : Finset (Fin d)} {h i : Fin d} :
    i ∈ translate S h ↔ i - h ∈ S := by
  simp only [translate, mem_image]
  constructor
  · rintro ⟨j, hj, rfl⟩
    simpa using hj
  · intro hi
    exact ⟨i - h, hi, by simp⟩

/-- **The pointwise certificate for given parameters, from the lamp sources.** With `B ≥ B₀`
lamps, `16 ≤ c₀ B`, `r ≥ 1` digits per lamp, `S = r log₂ d`, a digit budget `b ∈ [1, S]` with
`b ≤ c₀ log₂ d / 16`, and the Kraft conditions, some cone in the class has unit centered sites `u_i`
and suppliers `Z_f` with `|Z_f|² ≤ 4 S` and `⟨u_i, Z_f⟩ ≥ √(c₀ log₂ d) / 8` for every `i ∈ S_f`. -/
theorem exists_certificate_of_lampSources (M : LampSources) {d : ℕ} (hd : 2 ≤ d) {D : Type*}
    [Fintype D] (S : D → Finset (Fin d)) (hS0 : ∃ f, (S f).Nonempty) {t : ℕ}
    (hS : ∀ f, (S f).card ≤ t) {B r : ℕ} (hB₀ : M.B₀ ≤ B) (hBc : 16 ≤ M.c₀ * B) (hr : 1 ≤ r)
    {b : ℝ} (hb1 : 1 ≤ b) (hbS : b ≤ r * logb 2 d)
    (hk1 : ((Fintype.card (D × Fin d) : ℝ) + 1) * (2 : ℝ) ^ (-(r * logb 2 d)) ≤ 1 / 4)
    (hk2 : (2 * ((B * r : ℕ) : ℝ) * t) * (2 : ℝ) ^ (-b) ≤ 1 / 4)
    (hgap : b ≤ M.c₀ * logb 2 d / 16) :
    ∃ (C : Type) (_ : MetricSpace C) (K : EuclideanCone C) (u : Fin d → C) (Z : D → C),
      M.Mem C ∧ (∀ i, dist K.tip (u i) = 1) ∧ K.Centered u ∧
      (∀ f, dist K.tip (Z f) ^ 2 ≤ 4 * (r * logb 2 d)) ∧
      ∀ f, ∀ i ∈ S f, √(M.c₀ * logb 2 d) / 8 ≤ pairing K.tip (u i) (Z f) := by
  classical
  let eD : D ≃ Fin (Fintype.card D) := Fintype.equivFin D
  set m := logb 2 (d : ℝ) with hm
  set Sb := (r : ℝ) * m with hSb
  have hc₀ := M.c₀_pos
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hm1 : 1 ≤ m := by
    rw [hm, Real.le_logb_iff_rpow_le one_lt_two (by linarith)]; simpa using hdR
  have : NeZero d := ⟨by omega⟩
  have hS1 : 1 ≤ Sb := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hr) hm1
  have hB1 : 1 ≤ B := Nat.one_le_iff_ne_zero.2 (by rintro rfl; norm_num at hBc)
  have : NeZero (B * r) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  -- The translates as labels (reindexed onto `Fin (Fintype.card D) : Type`).
  set S' : Fin (Fintype.card D) × Fin d → Finset (Fin d) :=
    fun q => translate (S (eD.symm q.1)) q.2 with hS'def
  have hS't : ∀ q, (S' q).card ≤ t := fun q => (Finset.card_image_le).trans (hS (eD.symm q.1))
  obtain ⟨f₀, a₀, ha₀⟩ := hS0
  have hall : ∀ δ : Fin d, ∃ q, δ ∈ S' q := fun δ =>
    ⟨(eD f₀, δ - a₀), by simpa [hS'def, mem_translate] using ha₀⟩
  -- The lamp placement.
  have hlamp : ∀ u v, Lamp.Adj (J := B * r) S' u v → u.1 = v.1 ∨
      (u.2 = v.2 ∧ ∃ l : Fin B, ∀ j, lampOf j ≠ l → u.1 j = v.1 j) := by
    intro u v h
    rcases Lamp.adj_lamp S' h with h | ⟨h2, j, hj⟩
    · exact Or.inl h
    · exact Or.inr ⟨h2, lampOf j, fun j' hj' => hj j' fun e => hj' (e ▸ rfl)⟩
  have hk1' : ((Fintype.card (Fin (Fintype.card D) × Fin d) : ℝ) + 1) *
      (2 : ℝ) ^ (-(r * logb 2 d)) ≤ 1 / 4 := by
    simpa [Fintype.card_prod] using hk1
  obtain ⟨Y, _, z, hY, hz, hspread⟩ := M.lampPlacement B r d (Fin (Fintype.card D) × Fin d)
    (Lamp.Adj S') (Lamp.budget Sb b) hB₀ hr hd (fun u v h => Lamp.adj_symm S' h)
    (Lamp.budget_symm Sb b) (Lamp.reflTransGen_adj S' hall)
    (fun u v _ => Lamp.budget_mem hS1 hb1 le_rfl hbS u v)
    hlamp (Lamp.kraft_hold S' Sb b hS't hk1' (by exact_mod_cast hk2))
  have := M.cat0 Y hY
  -- Common suppliers.
  set nG : ℝ := (Fintype.card (Fin (B * r) → Fin d) : ℝ) with hnG
  have hnG0 : 0 < nG := by rw [hnG]; exact_mod_cast Fintype.card_pos
  have hzrep : ∀ g q, dist (z (g, some q)) (z (g, none)) ^ 2 ≤ Sb := fun g q => by
    have hadj : Lamp.Adj S' ((g, some q) : Lamp.State d (B * r) (Fin (Fintype.card D) × Fin d))
        (g, none) :=
      ⟨fun h => Option.some_ne_none q (congrArg Prod.snd h), .inl none, trivial, rfl⟩
    refine (hz (g, some q) (g, none) hadj).trans (le_of_eq ?_)
    simp [Lamp.budget]
  have hzchp : ∀ q, ∀ i ∈ S' q, ∀ (g : (Fin (B * r) → Fin d)) (j : Fin (B * r)),
      dist (z (g, some q)) (z (g + Pi.single j i, some q)) ^ 2 ≤ b := by
    intro q i hi g j
    by_cases heq : g + Pi.single j i = g
    · rw [heq, dist_self]; simp; linarith
    · refine (hz (g, some q) (g + Pi.single j i, some q) ⟨fun h => heq (congrArg Prod.fst h).symm,
        .inr (j, i, true), hi,
        Prod.ext (by
          simp only [Lamp.applyMove, ↓reduceIte]
          rw [Pi.update_eq_sub_add_single, Pi.single_add]; abel) rfl⟩).trans ?_
      simp [Lamp.budget]
  set κ := √(M.c₀ * B * Sb) - 2 * √Sb with hκ
  have hBS : 4 * √Sb ≤ √(M.c₀ * B * Sb) :=
    Real.le_sqrt_of_sq_le (by rw [mul_pow, Real.sq_sqrt (by linarith)]; nlinarith)
  have hspread' : nG * (κ + 2 * √Sb) ≤
      √(∑ g : (Fin (B * r) → Fin d), ∑ g' : (Fin (B * r) → Fin d),
        dist (z (g, none)) (z (g', none)) ^ 2) := by
    rw [hκ, sub_add_cancel]
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith
  have hJ : ((B * r : ℕ) : ℝ) = B * r := by push_cast; ring
  have hsJ : 0 < √((B * r : ℕ) : ℝ) := Real.sqrt_pos.2 (by rw [hJ]; positivity)
  have hcm : 0 < √(M.c₀ * m) := Real.sqrt_pos.2 (by positivity)
  have hκJ : √(M.c₀ * m) / 2 ≤ κ / √((B * r : ℕ) : ℝ) := by
    rw [le_div_iff₀ hsJ]
    have e : √(M.c₀ * m) * √((B * r : ℕ) : ℝ) = √(M.c₀ * B * Sb) := by
      rw [← Real.sqrt_mul (by positivity), hJ, hSb]; ring_nf
    rw [hκ]
    nlinarith
  have hb4 : √b ≤ √(M.c₀ * m) / 4 := Real.sqrt_le_iff.2
    ⟨by positivity, by rw [div_pow, Real.sq_sqrt (by positivity)]; linarith⟩
  have hmemPow := M.pow Y (Fin (B * r) → Fin d) hY
  set tc : ∀ o : PiLp 2 (fun _ : (Fin (B * r) → Fin d) => Y), TangentCone _ o :=
    fun o => (M.tangent _ hmemPow o).choose with htc
  obtain ⟨o, U, Z', β, hU, hUn, hZ', hβ, hβsum⟩ := exists_commonSuppliers S' (fun i => hall i)
    z hzrep hzchp tc hspread' (by linarith)
  -- Symmetrization.
  set K := (tc o).cone with hK
  have hCmem : M.Mem (tc o).C := (M.tangent _ hmemPow o).choose_spec
  refine ⟨PiLp 2 (fun _ : Fin d => (tc o).C), inferInstance, K.pi (Fin d),
    fun i => K.symmetrize fun h => U (i + h), fun f => K.symmetrize fun h => Z' (eD f, h),
    M.pow _ (Fin d) hCmem, fun i => K.symmetrize_unit U hUn i, K.centered_symmetrize U hU,
    fun f => K.symmetrize_norm_sq_le _ fun h => hZ' (eD f, h), fun f i hi => ?_⟩
  refine K.le_pairing_symmetrize S U (fun f h => Z' (eD f, h)) β
    (fun f h j hj => hβ (eD f, h) j (by simpa [hS'def, mem_translate] using hj)) ?_ f hi
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have : √(M.c₀ * m) / 8 ≤ (κ / √((B * r : ℕ) : ℝ) - √b) / 2 := by linarith
  have := mul_le_mul_of_nonneg_right this hd0
  linarith

/-! ### The parameters for large `d` -/

/-- The Kraft weight of the label changes is at most `1/4` when `S ≥ 2 log₂ (2 d² N)`. -/
private theorem kraft_labels {d N : ℕ} {S : ℝ} (hdR : (2 : ℝ) ≤ d) (hN1 : (1 : ℝ) ≤ N)
    (hS : 2 * logb 2 (2 * (d : ℝ) ^ 2 * N) ≤ S) :
    ((N : ℝ) * d + 1) * (2 : ℝ) ^ (-S) ≤ 1 / 4 := by
  set X := 2 * (d : ℝ) ^ 2 * N with hXdef
  have hd4 : (4 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
  have hdd : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
  have hX : 0 < X := by positivity
  have h8 : 8 ≤ X := by
    have := mul_le_mul hd4 hN1 (by norm_num) (by linarith)
    rw [hXdef]; linarith
  have hcard : (N : ℝ) * d + 1 ≤ X := by
    have hNd2 : (1 : ℝ) ≤ N * (d : ℝ) ^ 2 := one_le_mul_of_one_le_of_one_le hN1 (by linarith)
    have hNd : (N : ℝ) * d ≤ N * (d : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hdd (by linarith)
    rw [hXdef]; linarith
  have h1 : (2 : ℝ) ^ (-S) ≤ (2 : ℝ) ^ (-(2 * logb 2 X)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hS)
  have h2 : (2 : ℝ) ^ (-(2 * logb 2 X)) = (X ^ 2)⁻¹ := by
    rw [Real.rpow_neg (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
      Real.rpow_logb two_pos (by norm_num) hX]
    norm_cast
  calc ((N : ℝ) * d + 1) * (2 : ℝ) ^ (-S) ≤ X * (X ^ 2)⁻¹ := by
        rw [← h2]; gcongr
    _ = X⁻¹ := by field_simp
    _ ≤ 1 / 4 := by rw [inv_eq_one_div]; gcongr; linarith

/-- `4 S ≤ 48 log (2 d N)` when `S ≤ 3 log₂ (2 d² N)`. -/
private theorem four_mul_le_log {d N : ℕ} {S : ℝ} (hdR : (2 : ℝ) ≤ d) (hN1 : (1 : ℝ) ≤ N)
    (hS : S ≤ 3 * logb 2 (2 * (d : ℝ) ^ 2 * N)) : 4 * S ≤ 48 * log (2 * d * N) := by
  have hlog2 : 1 / 2 ≤ log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (two_pos (α := ℝ)); norm_num at this; linarith
  have h1 : (1 : ℝ) ≤ 2 * d * N := by nlinarith
  have hQ2 : logb 2 (2 * (d : ℝ) ^ 2 * N) ≤ 2 * logb 2 (2 * d * N) := by
    have := Real.logb_le_logb_of_le one_lt_two (by positivity)
      (show 2 * (d : ℝ) ^ 2 * N ≤ (2 * d * N) ^ 2 by nlinarith)
    rw [Real.logb_pow] at this
    push_cast at this
    linarith
  have hlb : logb 2 (2 * d * N) ≤ 2 * log (2 * d * N) := by
    rw [logb, div_le_iff₀ (by linarith)]
    have := Real.log_nonneg h1
    nlinarith
  linarith

/-- `√c₀ / 16 · √(log (2 d)) ≤ √(c₀ log₂ d) / 8` for `d ≥ 2`. -/
private theorem sqrt_log_le {d : ℝ} {c₀ : ℝ} (hc₀ : 0 < c₀) (hdR : 2 ≤ d) :
    √c₀ / 16 * √(log (2 * d)) ≤ √(c₀ * logb 2 d) / 8 := by
  have hl : log (2 * d) ≤ 2 * logb 2 d := by
    have hlog2 : log 2 ≤ log d := Real.log_le_log (by norm_num) hdR
    have hlog2' : log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (two_pos (α := ℝ)); linarith
    have hld : 0 ≤ log d := Real.log_nonneg (by linarith)
    have hdm : log d ≤ logb 2 d := by
      rw [logb, le_div_iff₀ (Real.log_pos one_lt_two)]
      exact mul_le_of_le_one_right hld hlog2'
    rw [Real.log_mul (by norm_num) (by positivity)]
    linarith
  have hs : √(log (2 * d)) ≤ √2 * √(logb 2 d) := by
    rw [← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_sqrt hl
  have h2 : √(2 : ℝ) ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hm0 : 0 ≤ √(logb 2 d) := Real.sqrt_nonneg _
  calc √c₀ / 16 * √(log (2 * d)) ≤ √c₀ / 16 * (√2 * √(logb 2 d)) := by gcongr
    _ ≤ √c₀ / 16 * (2 * √(logb 2 d)) := by gcongr
    _ = √(c₀ * logb 2 d) / 8 := by rw [Real.sqrt_mul hc₀.le]; ring

/-- `3 log₂ x ≤ x ^ η` for every large `x`. -/
private theorem eventually_three_mul_logb_le {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x : ℝ in Filter.atTop, 3 * logb 2 x ≤ x ^ η := by
  filter_upwards [(isLittleO_log_rpow_atTop hη).bound (show 0 < log 2 / 3 by positivity),
    Filter.eventually_ge_atTop 1] with x hx hx1
  rw [Real.norm_of_nonneg (log_nonneg hx1), Real.norm_of_nonneg (by positivity)] at hx
  rw [logb, ← mul_div_assoc, div_le_iff₀ (log_pos one_lt_two)]
  linarith

/-- The digits per lamp: for `0 < m ≤ Q`, some `r ≥ 1` has `2 Q ≤ r m ≤ 3 Q`. -/
private theorem exists_digits {m Q : ℝ} (hm : 0 < m) (hQ : m ≤ Q) :
    ∃ r : ℕ, 1 ≤ r ∧ 2 * Q ≤ r * m ∧ (r : ℝ) * m ≤ 3 * Q := by
  set r := ⌈2 * Q / m⌉₊
  have hlo : 2 * Q / m ≤ r := Nat.le_ceil _
  have hhi : (r : ℝ) < 2 * Q / m + 1 := Nat.ceil_lt_add_one (div_nonneg (by linarith) hm.le)
  rw [div_le_iff₀ hm] at hlo
  have hhi' := mul_lt_mul_of_pos_right hhi hm
  rw [add_mul, div_mul_cancel₀ _ hm.ne', one_mul] at hhi'
  refine ⟨r, ?_, hlo, by linarith⟩
  exact_mod_cast (show (1 : ℝ) ≤ r by nlinarith)

/-- **The pointwise certificate from the lamp sources**, with natural logarithms. This is not
[Anonymous, Theorem 17][Anonymous2026MonotoneCNF], which is stated for a characteristic without
ports and uses the results of [OpenAI2026HamiltonianPermanent] themselves; the lamp placement lemma
and the tangent cones are hypotheses here, and their proofs are open (#8623). For a class with the
lamp sources there are constants `c_* , c, C > 0` such that for all `α, η > 0` with `α + η < c_*`
and every `C_η`, for every large `d`, every family of sets `S_f` of at most `d ^ α` sites, not all
empty, with `log₂ |D| ≤ C_η d ^ η`, has a cone in the class with unit centered sites `u_i` and
suppliers `Z_f` with `⟨u_i, Z_f⟩ ≥ c √(log (2 d))` for every `i ∈ S_f` and
`|Z_f|² ≤ C log (2 d |D|)`. Here `c_* = min(1, c₀) / 32` and `c` depend on the constant `c₀` of the
lamp placement lemma of the class. -/
theorem exists_certificate_eventually_of_lampSources (M : LampSources) :
    ∃ cstar > 0, ∃ c > 0, ∃ C > 0, ∀ α η Cη : ℝ, 0 < α → 0 < η → α + η < cstar →
      ∀ᶠ d : ℕ in Filter.atTop, ∀ (D : Type) [Fintype D] (S : D → Finset (Fin d)),
        (∃ f, (S f).Nonempty) → (∀ f, ((S f).card : ℝ) ≤ (d : ℝ) ^ α) →
        logb 2 (Fintype.card D) ≤ Cη * (d : ℝ) ^ η →
        ∃ (Cn : Type) (_ : MetricSpace Cn) (K : EuclideanCone Cn) (u : Fin d → Cn) (Z : D → Cn),
          M.Mem Cn ∧ (∀ i, dist K.tip (u i) = 1) ∧ K.Centered u ∧
          (∀ f, dist K.tip (Z f) ^ 2 ≤ C * log (2 * d * Fintype.card D)) ∧
          ∀ f, ∀ i ∈ S f, c * √(log (2 * d)) ≤ pairing K.tip (u i) (Z f) := by
  have hc₀ := M.c₀_pos
  set c' := min 1 M.c₀ / 16 with hc'
  have hc'0 : 0 < c' := by positivity
  have hc'c : c' ≤ M.c₀ / 16 := by rw [hc']; gcongr; exact min_le_right _ _
  have hc'1 : c' ≤ 1 / 16 := by rw [hc']; gcongr; exact min_le_left _ _
  refine ⟨c' / 2, by positivity, √M.c₀ / 16, by positivity, 48, by norm_num,
    fun α η Cη hα hη hαη => ?_⟩
  -- The number of lamps.
  obtain ⟨B, hB₀, hB16, hB1⟩ : ∃ B : ℕ, M.B₀ ≤ B ∧ 16 / M.c₀ ≤ B ∧ 1 ≤ B :=
    ⟨max (max M.B₀ ⌈16 / M.c₀⌉₊) 1, by omega, (Nat.le_ceil _).trans (by exact_mod_cast by omega),
      by omega⟩
  rw [div_le_iff₀ hc₀, mul_comm] at hB16
  replace hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB1
  -- The thresholds for `d`: `3 log₂ d ≤ d ^ η` and `K ≤ (c' - (α + η)) log₂ d`.
  have hδ : 0 < c' - (α + η) := by linarith
  set K := 4 + logb 2 (3 * (B : ℝ)) + logb 2 (1 + max Cη 1) with hK
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_three_mul_logb_le hη),
    tendsto_natCast_atTop_atTop.eventually
      ((Real.tendsto_logb_atTop one_lt_two).eventually_ge_atTop (K / (c' - (α + η)))),
    Filter.eventually_ge_atTop 2] with d hdη hdK hd2 D _ S hS0 hSα hD
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd2
  obtain ⟨m, hm⟩ : ∃ m, m = logb 2 (d : ℝ) := ⟨_, rfl⟩
  rw [← hm] at hdη hdK
  have hm1 : 1 ≤ m := by
    rw [hm, Real.le_logb_iff_rpow_le one_lt_two (by linarith)]; simpa using hdR
  have hm0 : 0 < m := by linarith
  -- The sizes.
  have : Nonempty D := ⟨hS0.choose⟩
  obtain ⟨N, hN⟩ : ∃ N, N = Fintype.card D := ⟨_, rfl⟩
  have hN1 : (1 : ℝ) ≤ N := by rw [hN]; exact_mod_cast Fintype.card_pos
  -- The bound `t = ⌊d ^ α⌋` on the list sizes.
  set t := ⌊(d : ℝ) ^ α⌋₊
  have hS (f : D) : (S f).card ≤ t := Nat.le_floor (hSα f)
  have ht : (t : ℝ) ≤ (d : ℝ) ^ α := Nat.floor_le (by positivity)
  have ht1 : (1 : ℝ) ≤ t := by
    exact_mod_cast Nat.one_le_floor_iff _ |>.2 (Real.one_le_rpow (by linarith) hα.le)
  -- The parameters.
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = logb 2 (2 * (d : ℝ) ^ 2 * N) := ⟨_, rfl⟩
  have hQm : m ≤ Q := by
    rw [hm, hQ]
    exact Real.logb_le_logb_of_le one_lt_two (by linarith) (by nlinarith)
  obtain ⟨r, hr1, hSlo, hShi⟩ := exists_digits hm0 hQm
  have hr1' : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hJR : ((B * r : ℕ) : ℝ) = B * r := by push_cast; ring
  have hJ1 : (1 : ℝ) ≤ ((B * r : ℕ) : ℝ) := by rw [hJR]; nlinarith
  obtain ⟨b, hb⟩ : ∃ b, b = logb 2 (2 * ((B * r : ℕ) : ℝ) * t) + 3 := ⟨_, rfl⟩
  have hJt : (1 : ℝ) ≤ 2 * ((B * r : ℕ) : ℝ) * t := by nlinarith
  have hb1 : 1 ≤ b := by rw [hb]; linarith [Real.logb_nonneg one_lt_two hJt]
  -- `b ≤ c' m`.
  have hbm : b ≤ c' * m := by
    have hlogt : logb 2 (t : ℝ) ≤ α * m := by
      have := Real.logb_le_logb_of_le one_lt_two (by linarith) ht
      rwa [Real.logb_rpow_eq_mul_logb_of_pos (by linarith), ← hm] at this
    have hlogQ : logb 2 Q ≤ logb 2 (1 + max Cη 1) + η * m := by
      have hQle : Q ≤ (1 + max Cη 1) * (d : ℝ) ^ η := by
        rw [hQ, Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by norm_num)
          (by positivity), Real.logb_self_eq_one one_lt_two, Real.logb_pow, ← hm]
        push_cast
        nlinarith [hN ▸ hD,
          mul_le_mul_of_nonneg_right (le_max_left Cη 1) (by positivity : 0 ≤ (d : ℝ) ^ η)]
      have := Real.logb_le_logb_of_le one_lt_two (by linarith) hQle
      rwa [Real.logb_mul (by positivity) (by positivity),
        Real.logb_rpow_eq_mul_logb_of_pos (by linarith), ← hm] at this
    have hlogJ : logb 2 ((B * r : ℕ) : ℝ) ≤ logb 2 (3 * (B : ℝ)) + logb 2 Q := by
      rw [← Real.logb_mul (by positivity) (by linarith)]
      refine Real.logb_le_logb_of_le one_lt_two (by linarith) ?_
      rw [hJR]
      nlinarith [mul_le_mul_of_nonneg_left hShi (by linarith : (0 : ℝ) ≤ B),
        mul_le_mul_of_nonneg_left hm1 (by positivity : (0 : ℝ) ≤ B * r)]
    have hKm : K ≤ c' * m - α * m - η * m := by
      have := (div_le_iff₀ hδ).1 hdK
      linarith [show m * (c' - (α + η)) = c' * m - α * m - η * m by ring]
    rw [hb, Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by norm_num)
      (by positivity), Real.logb_self_eq_one one_lt_two]
    linarith
  -- The certificate.
  have hbS : b ≤ r * m := by nlinarith [mul_le_mul_of_nonneg_right hr1' hm0.le]
  have hgap : b ≤ M.c₀ * m / 16 := by linarith [mul_le_mul_of_nonneg_right hc'c hm0.le]
  have hk1 : ((Fintype.card (D × Fin d) : ℝ) + 1) * (2 : ℝ) ^ (-((r : ℝ) * m)) ≤ 1 / 4 := by
    rw [Fintype.card_prod, Fintype.card_fin, ← hN, Nat.cast_mul]
    exact kraft_labels hdR hN1 (by rw [← hQ]; exact hSlo)
  have hk2 : (2 * ((B * r : ℕ) : ℝ) * t) * (2 : ℝ) ^ (-b) ≤ 1 / 4 := by
    rw [hb, Real.rpow_neg (by norm_num), Real.rpow_add two_pos,
      Real.rpow_logb two_pos (by norm_num) (by positivity)]
    norm_num
    field_simp
    norm_num
  rw [hm] at hbS hgap hk1
  obtain ⟨Cn, _, K, u, Z, hmem, hu, hcent, hZ, hpair⟩ := exists_certificate_of_lampSources M hd2 S
    hS0 hS (B := B) (r := r) (b := b) hB₀ hB16 hr1 hb1 hbS hk1 hk2 hgap
  refine ⟨Cn, inferInstance, K, u, Z, hmem, hu, hcent, fun f => ?_, fun f i hi => ?_⟩
  · refine (hZ f).trans ?_
    rw [← hN, ← hm]
    exact four_mul_le_log hdR hN1 (by rw [← hQ]; exact hShi)
  · exact (sqrt_log_le hc₀ hdR).trans (hpair f i hi)

end Cslib.Placement
