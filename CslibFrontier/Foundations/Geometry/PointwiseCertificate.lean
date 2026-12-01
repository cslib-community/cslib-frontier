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

/-!
# The pointwise certificate from the lamp sources

A conditional step towards the pointwise sparse-support certificate
[Anonymous, Theorem 17][Anonymous2026MonotoneCNF]; it is not Theorem 17 itself. Theorem 17 is
stated for a characteristic without ports. Here the spaces of that characteristic are replaced by a
class of spaces bundled with the results of [OpenAI2026HamiltonianPermanent] that the proof uses
(`Cslib.Placement.LampSources`): a class of complete CAT(0) spaces, closed under finite `ℓ²`
powers, with the lamp placement lemma (Lemma 7.3, `Cslib.Placement.LampPlacement`), the coordinate
exchange (Equation (7.1)) and tangent cones in the class (Section 7.4) as hypotheses. From these the
file proves the certificate (`Cslib.Placement.exists_certificate_eventually_of_lampSources`), with
constants depending on the lamp placement constant `c₀` of the class. Proving the three results for
the spaces of a characteristic without ports, which connects the class to the ports predicates, is
open and tracked by #8623.

The proof follows the manuscript. With `m = log₂ d`, `Q = log₂ (2 d² |D|)`, `r = ⌈2 Q / m⌉` and
`S = r m`, the arrays have `J = B r` digits in `Fin d`, `B` lamps of `r` digits each, so each lamp
takes `d ^ r = 2 ^ S` values. The labels are the translates `S_f + h` and a reference label
(`Cslib.Placement.Lamp.Adj`); a label change costs `S` and a digit move
`b = 3 + log₂ J + log₂ (2 t)`. The lamp placement lemma gives a placement with mean squared distance
at least `c₀ B S` between independent uniform reference arrays; common suppliers
(`Cslib.Placement.exists_commonSuppliers`) and symmetrization
(`Cslib.CAT0.EuclideanCone.le_pairing_symmetrize`) give the certificate with pairing at least
`√(c₀ m) / 8` and `|Z_f|² ≤ 4 S` once `B ≥ 16 / c₀` and `b ≤ c₀ m / 16`
(`Cslib.Placement.exists_certificate_of_lampSources`). For large `d` this holds when
`α + η < min(1, c₀) / 32`.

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
`c₀ > 0` and `B₀`, the coordinate exchange holds in its members, and its members have tangent cones
in the class. The manuscript uses these results for the spaces of a characteristic without ports;
their proofs there are open (#8623). -/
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
  exchange : ∀ (Y : Type) [MetricSpace Y], Mem Y → ∀ J d, CoordinateExchange Y J d
  tangent : ∀ (Y : Type) [MetricSpace Y], Mem Y → ∀ o : Y, ∃ T : TangentCone Y o, Mem T.C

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
theorem exists_certificate_of_lampSources (M : LampSources) {d : ℕ} (hd : 2 ≤ d) {D : Type}
    [Fintype D] (S : D → Finset (Fin d)) (hcover : ∀ i, ∃ f, i ∈ S f) {t : ℕ}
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
  set m := logb 2 (d : ℝ) with hm
  set Sb := (r : ℝ) * m with hSb
  have hc₀ := M.c₀_pos
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hm1 : 1 ≤ m := by
    rw [hm, Real.le_logb_iff_rpow_le one_lt_two (by linarith)]; simpa using hdR
  have : NeZero d := ⟨by omega⟩
  have hS1 : 1 ≤ Sb := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hr) hm1
  have hB1 : 1 ≤ B := by
    by_contra h
    have : B = 0 := by omega
    rw [this] at hBc; simp at hBc; linarith
  have : NeZero (B * r) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  -- The translates as labels.
  set S' : D × Fin d → Finset (Fin d) := fun q => translate (S q.1) q.2 with hS'def
  have hS't : ∀ q, (S' q).card ≤ t := fun q => (Finset.card_image_le).trans (hS q.1)
  obtain ⟨f₀, a₀, ha₀⟩ : ∃ f, ∃ a, a ∈ S f := by
    obtain ⟨f, hf⟩ := hcover ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
    exact ⟨f, _, hf⟩
  have hall : ∀ δ : Fin d, ∃ q, δ ∈ S' q := fun δ =>
    ⟨(f₀, δ - a₀), by simpa [hS'def, mem_translate] using ha₀⟩
  -- The lamp placement.
  have hlamp : ∀ u v, Lamp.Adj (J := B * r) S' u v → u.1 = v.1 ∨
      (u.2 = v.2 ∧ ∃ l : Fin B, ∀ j, lampOf j ≠ l → u.1 j = v.1 j) := by
    intro u v h
    rcases Lamp.adj_lamp S' h with h | ⟨h2, j, hj⟩
    · exact Or.inl h
    · exact Or.inr ⟨h2, lampOf j, fun j' hj' => hj j' fun e => hj' (e ▸ rfl)⟩
  obtain ⟨Y, _, z, hY, hz, hspread⟩ := M.lampPlacement B r d (D × Fin d) (Lamp.Adj S')
    (Lamp.budget Sb b) hB₀ hr hd (fun u v h => Lamp.adj_symm S' h) (Lamp.budget_symm Sb b)
    (Lamp.reflTransGen_adj S' hall)
    (fun u v _ => Lamp.budget_mem hS1 hb1 le_rfl hbS u v)
    hlamp (Lamp.kraft_hold S' Sb b hS't hk1 (by exact_mod_cast hk2))
  have := M.cat0 Y hY
  -- Common suppliers.
  set nG : ℝ := (Fintype.card (Fin (B * r) → Fin d) : ℝ) with hnG
  have hnG0 : 0 < nG := by rw [hnG]; exact_mod_cast Fintype.card_pos
  have hzrep : ∀ g q, dist (z (g, some q)) (z (g, none)) ^ 2 ≤ Sb := fun g q => by
    have hadj : Lamp.Adj S' ((g, some q) : Lamp.State d (B * r) (D × Fin d)) (g, none) :=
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
  have hBS : 4 * √Sb ≤ √(M.c₀ * B * Sb) := by
    rw [show (4 : ℝ) * √Sb = √(16 * Sb) by
      rw [Real.sqrt_mul (show (0 : ℝ) ≤ 16 by norm_num) Sb, show (16 : ℝ) = 4 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hspread' : nG * (κ + 2 * √Sb) ≤
      √(∑ g : (Fin (B * r) → Fin d), ∑ g' : (Fin (B * r) → Fin d),
        dist (z (g, none)) (z (g', none)) ^ 2) := by
    rw [hκ, sub_add_cancel]
    calc nG * √(M.c₀ * B * Sb) = √(M.c₀ * B * Sb * nG ^ 2) := by
          rw [Real.sqrt_mul (show 0 ≤ M.c₀ * B * Sb by positivity) (nG ^ 2),
            Real.sqrt_sq hnG0.le, mul_comm]
      _ ≤ _ := Real.sqrt_le_sqrt hspread
  have hJ : ((B * r : ℕ) : ℝ) = B * r := by push_cast; ring
  have hsJ : 0 < √((B * r : ℕ) : ℝ) := Real.sqrt_pos.2 (by rw [hJ]; positivity)
  have hcm : 0 < √(M.c₀ * m) := Real.sqrt_pos.2 (by positivity)
  have hκJ : √(M.c₀ * m) / 2 ≤ κ / √((B * r : ℕ) : ℝ) := by
    rw [le_div_iff₀ hsJ]
    have e : √(M.c₀ * m) * √((B * r : ℕ) : ℝ) = √(M.c₀ * B * Sb) := by
      rw [← Real.sqrt_mul (by positivity), hJ, hSb]; ring_nf
    rw [hκ]
    nlinarith
  have hb4 : √b ≤ √(M.c₀ * m) / 4 := by
    rw [show √(M.c₀ * m) / 4 = √(M.c₀ * m / 16) by
      rw [Real.sqrt_div' _ (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hgap
  have hmemPow := M.pow Y (Fin (B * r) → Fin d) hY
  set tc : ∀ o : PiLp 2 (fun _ : (Fin (B * r) → Fin d) => Y), TangentCone _ o :=
    fun o => (M.tangent _ hmemPow o).choose with htc
  obtain ⟨o, U, Z', β, hU, hUn, hZ', hβ, hβsum⟩ := exists_commonSuppliers S' (fun i => hall i)
    z hzrep hzchp (M.exchange Y hY (B * r) d) tc hspread' (by linarith)
  -- Symmetrization.
  set K := (tc o).cone with hK
  have hCmem : M.Mem (tc o).C := (M.tangent _ hmemPow o).choose_spec
  refine ⟨PiLp 2 (fun _ : Fin d => (tc o).C), inferInstance, K.pi (Fin d),
    fun i => K.symmetrize fun h => U (i + h), fun f => K.symmetrize fun h => Z' (f, h),
    M.pow _ (Fin d) hCmem, fun i => K.symmetrize_unit U hUn i, K.centered_symmetrize U hU,
    fun f => K.symmetrize_norm_sq_le _ fun h => hZ' (f, h), fun f i hi => ?_⟩
  refine K.le_pairing_symmetrize S U (fun f h => Z' (f, h)) β
    (fun f h j hj => hβ (f, h) j (by simpa [hS'def, mem_translate] using hj)) ?_ f hi
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have : √(M.c₀ * m) / 8 ≤ (κ / √((B * r : ℕ) : ℝ) - √b) / 2 := by linarith
  have := mul_le_mul_of_nonneg_right this hd0
  linarith

/-! ### The parameters for large `d` -/

/-- `log₂ x ≤ 4 √x` for `x ≥ 1`. -/
private theorem logb_le_four_sqrt {x : ℝ} (hx : 1 ≤ x) : logb 2 x ≤ 4 * √x := by
  have h1 : log x ≤ x ^ (1 / 2 : ℝ) / (1 / 2) := log_le_rpow_div (by linarith) (by norm_num)
  rw [← Real.sqrt_eq_rpow] at h1
  have h2 : 1 / 2 ≤ log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (two_pos (α := ℝ)); norm_num at this; linarith
  have h3 : 0 ≤ log x := log_nonneg hx
  rw [logb, div_le_iff₀ (by linarith)]
  nlinarith [Real.sqrt_nonneg x]

/-- The Kraft weight of a budget `log₂ x + 3` is `1/8`. -/
private theorem mul_two_rpow_neg {x : ℝ} (hx : 0 < x) :
    x * (2 : ℝ) ^ (-(logb 2 x + 3)) = 1 / 8 := by
  rw [Real.rpow_neg (by norm_num), Real.rpow_add two_pos, Real.rpow_logb two_pos (by norm_num) hx]
  norm_num
  field_simp

/-- `log₂ Q ≤ 4 √(2 m + 1 + C) + η m` for `Q = log₂ (2 d² N)` when `log₂ N ≤ C d ^ η`. -/
private theorem logb_Q_le {d N : ℕ} {η Cη Cη' : ℝ} (hdR : (2 : ℝ) ≤ d) (hN1 : (1 : ℝ) ≤ N)
    (hη : 0 < η) (hCη' : Cη ≤ Cη') (hCη'1 : 1 ≤ Cη') (hD : logb 2 (N : ℝ) ≤ Cη * (d : ℝ) ^ η) :
    logb 2 (logb 2 (2 * (d : ℝ) ^ 2 * N)) ≤
      4 * √(2 * logb 2 (d : ℝ) + 1 + Cη') + η * logb 2 (d : ℝ) := by
  set m := logb 2 (d : ℝ) with hm
  have hm1 : 1 ≤ m := by
    rw [hm, Real.le_logb_iff_rpow_le one_lt_two (by linarith)]; simpa using hdR
  have hdη : (d : ℝ) ^ η = (2 : ℝ) ^ (η * m) := by
    rw [mul_comm η m, Real.rpow_mul (by norm_num), hm,
      Real.rpow_logb two_pos (by norm_num) (by linarith)]
  have h2pow : (1 : ℝ) ≤ (2 : ℝ) ^ (η * m) := Real.one_le_rpow (by norm_num) (by positivity)
  have hNle : logb 2 (N : ℝ) ≤ Cη' * (2 : ℝ) ^ (η * m) :=
    hD.trans (by rw [hdη]; exact mul_le_mul_of_nonneg_right hCη' (by positivity))
  have hQe : logb 2 (2 * (d : ℝ) ^ 2 * N) = 1 + 2 * m + logb 2 (N : ℝ) := by
    rw [Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by norm_num)
      (by positivity), Real.logb_self_eq_one one_lt_two, Real.logb_pow, hm]
    push_cast; ring
  have hQle : logb 2 (2 * (d : ℝ) ^ 2 * N) ≤ (2 * m + 1 + Cη') * (2 : ℝ) ^ (η * m) := by
    have h3 := mul_le_mul_of_nonneg_left h2pow (show (0 : ℝ) ≤ 2 * m + 1 by linarith)
    have e : (2 * m + 1 + Cη') * (2 : ℝ) ^ (η * m) =
        (2 * m + 1) * (2 : ℝ) ^ (η * m) + Cη' * (2 : ℝ) ^ (η * m) := by ring
    rw [hQe, e]
    linarith
  have hQpos : 0 < logb 2 (2 * (d : ℝ) ^ 2 * N) := by
    rw [hQe]; linarith [Real.logb_nonneg one_lt_two hN1]
  have h1 := Real.logb_le_logb_of_le one_lt_two hQpos hQle
  rw [Real.logb_mul (by linarith : (0 : ℝ) < 2 * m + 1 + Cη').ne' (by positivity),
    Real.logb_rpow two_pos (by norm_num)] at h1
  have h2 := logb_le_four_sqrt (show (1 : ℝ) ≤ 2 * m + 1 + Cη' by linarith)
  linarith

/-- **The digit budget is small**: `log₂ (2 J t) + 3 ≤ c' m` when `J ≤ 3 B Q`, `log₂ t ≤ α m`,
`log₂ Q ≤ 4 √(2 m + 1 + C) + η m` and `m` is large compared to `δ = c' - (α + η) > 0`. -/
private theorem digit_budget_le {α η c' Cη' m Q B t J : ℝ} (hm1 : 1 ≤ m) (hB1 : 1 ≤ B)
    (hJ1 : 1 ≤ J) (ht1 : 1 ≤ t) (hQ1 : 1 ≤ Q) (hJQ : J ≤ 3 * B * Q) (hlogt : logb 2 t ≤ α * m)
    (hlogQ : logb 2 Q ≤ 4 * √(2 * m + 1 + Cη') + η * m) (hδ : 0 < c' - (α + η))
    (hM1 : 2 * (4 + logb 2 (3 * B)) / (c' - (α + η)) ≤ m) (hM2 : 1 + Cη' ≤ m)
    (hM3 : 192 / (c' - (α + η)) ^ 2 ≤ m) :
    logb 2 (2 * J * t) + 3 ≤ c' * m := by
  set δ := c' - (α + η) with hδdef
  set L := logb 2 (3 * B) with hL
  have hlogJ : logb 2 J ≤ L + logb 2 Q := by
    rw [hL, ← Real.logb_mul (by positivity) (by linarith)]
    exact Real.logb_le_logb_of_le one_lt_two (by linarith) (by linarith)
  have hb2 : logb 2 (2 * J * t) + 3 ≤ 4 + L + 4 * √(2 * m + 1 + Cη') + (α + η) * m := by
    rw [Real.logb_mul (by positivity) (by linarith : (0 : ℝ) < t).ne',
      Real.logb_mul (by norm_num) (by linarith : (0 : ℝ) < J).ne',
      Real.logb_self_eq_one one_lt_two]
    linarith
  have hs1 : 4 * √(2 * m + 1 + Cη') ≤ δ * m / 2 := by
    have hsq : √(2 * m + 1 + Cη') ≤ √(3 * m) := Real.sqrt_le_sqrt (by linarith)
    have h2 : 4 * √(3 * m) ≤ δ * m / 2 := by
      have hl : 0 ≤ 4 * √(3 * m) := by positivity
      have hr' : 0 ≤ δ * m / 2 := div_nonneg (mul_nonneg hδ.le (by linarith)) (by norm_num)
      refine (pow_le_pow_iff_left₀ hl hr' two_ne_zero).1 ?_
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      have h192 : 192 ≤ m * δ ^ 2 := (div_le_iff₀ (pow_pos hδ 2)).1 hM3
      have := mul_le_mul_of_nonneg_right h192 (show (0 : ℝ) ≤ m by linarith)
      have e : (δ * m / 2) ^ 2 = m * δ ^ 2 * m / 4 := by ring
      rw [e]
      linarith
    linarith
  have hs2 : 4 + L ≤ δ * m / 2 := by
    rw [div_le_iff₀ hδ] at hM1; linarith
  have : (α + η) * m + δ * m = c' * m := by rw [hδdef]; ring
  linarith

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

/-- **The pointwise certificate from the lamp sources**, with natural logarithms. This is not
[Anonymous, Theorem 17][Anonymous2026MonotoneCNF], which is stated for a characteristic without
ports and uses the results of [OpenAI2026HamiltonianPermanent] themselves; their proofs are open
(#8623). For a class with the lamp sources there are constants `c_* , c, C > 0` such that for all
`α, η > 0` with `α + η < c_*` and every `C_η`, for every large `d`, every family of sets `S_f` of at
most `d ^ α` sites covering `Fin d`, with `log₂ |D| ≤ C_η d ^ η`, has a cone in the class with unit
centered sites `u_i` and suppliers `Z_f` with `⟨u_i, Z_f⟩ ≥ c √(log (2 d))` for every `i ∈ S_f` and
`|Z_f|² ≤ C log (2 d |D|)`. Here `c_* = min(1, c₀) / 32` and `c` depend on the constant `c₀` of the
lamp placement lemma of the class. -/
theorem exists_certificate_eventually_of_lampSources (M : LampSources) :
    ∃ cstar > 0, ∃ c > 0, ∃ C > 0, ∀ α η Cη : ℝ, 0 < α → 0 < η → α + η < cstar →
      ∀ᶠ d : ℕ in Filter.atTop, ∀ (D : Type) [Fintype D] (S : D → Finset (Fin d)),
        (∀ i, ∃ f, i ∈ S f) → (∀ f, ((S f).card : ℝ) ≤ (d : ℝ) ^ α) →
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
  -- The number of lamps and the threshold for `log₂ d`.
  obtain ⟨B, hB₀, hB16, hB1⟩ : ∃ B : ℕ, M.B₀ ≤ B ∧ 16 ≤ M.c₀ * B ∧ (1 : ℝ) ≤ B := by
    refine ⟨max (max M.B₀ ⌈16 / M.c₀⌉₊) 1, (le_max_left _ _).trans (le_max_left _ _), ?_,
      by exact_mod_cast le_max_right _ _⟩
    have : 16 / M.c₀ ≤ ((max (max M.B₀ ⌈16 / M.c₀⌉₊) 1 : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans (le_max_left _ _))
    rwa [div_le_iff₀ hc₀, mul_comm] at this
  have hδ : 0 < c' - (α + η) := by linarith
  obtain ⟨Mth, hMth1, hMth2, hMth3, hMth4⟩ : ∃ Mth : ℝ,
      2 * (4 + logb 2 (3 * (B : ℝ))) / (c' - (α + η)) ≤ Mth ∧ 1 + max Cη 1 ≤ Mth ∧
      192 / (c' - (α + η)) ^ 2 ≤ Mth ∧ 3 ≤ Mth :=
    ⟨max (max (2 * (4 + logb 2 (3 * (B : ℝ))) / (c' - (α + η))) (1 + max Cη 1))
      (max (192 / (c' - (α + η)) ^ 2) 3), (le_max_left _ _).trans (le_max_left _ _),
      (le_max_right _ _).trans (le_max_left _ _), (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  filter_upwards [Filter.eventually_ge_atTop (max 2 ⌈(2 : ℝ) ^ Mth⌉₊)] with d hd D _ S hcover
    hSα hD
  have hd2 : 2 ≤ d := le_of_max_le_left hd
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd2
  have : NeZero d := ⟨by omega⟩
  obtain ⟨m, hm⟩ : ∃ m, m = logb 2 (d : ℝ) := ⟨_, rfl⟩
  have hmM : Mth ≤ m := by
    have h1 : (2 : ℝ) ^ Mth ≤ d := (Nat.le_ceil _).trans (by exact_mod_cast le_of_max_le_right hd)
    rw [hm, Real.le_logb_iff_rpow_le one_lt_two (by linarith)]
    exact h1
  have hm3 : 3 ≤ m := hMth4.trans hmM
  have hm0 : 0 < m := by linarith
  -- The sizes.
  obtain ⟨f₀, hf₀⟩ := hcover ⟨0, by omega⟩
  have : Nonempty D := ⟨f₀⟩
  -- The largest list.
  set t := univ.sup fun f => (S f).card with ht_def
  have hS (f : D) : (S f).card ≤ t := le_sup (f := fun f => (S f).card) (mem_univ f)
  have ht : (t : ℝ) ≤ (d : ℝ) ^ α := by
    obtain ⟨f, -, hf⟩ := exists_mem_eq_sup univ univ_nonempty fun f => (S f).card
    rw [ht_def, hf]; exact hSα f
  obtain ⟨N, hN⟩ : ∃ N, N = Fintype.card D := ⟨_, rfl⟩
  have hN1 : (1 : ℝ) ≤ N := by rw [hN]; exact_mod_cast Fintype.card_pos
  have ht1 : (1 : ℝ) ≤ t := by
    have := hS f₀
    have : 1 ≤ (S f₀).card := Finset.card_pos.2 ⟨_, hf₀⟩
    exact_mod_cast (show 1 ≤ t by omega)
  -- The parameters.
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = logb 2 (2 * (d : ℝ) ^ 2 * N) := ⟨_, rfl⟩
  have hQm : m ≤ Q := by
    rw [hm, hQ]
    exact Real.logb_le_logb_of_le one_lt_two (by linarith) (by nlinarith)
  obtain ⟨r, hr⟩ : ∃ r : ℕ, r = ⌈2 * Q / m⌉₊ := ⟨_, rfl⟩
  have hr_lo : 2 * Q / m ≤ r := hr ▸ Nat.le_ceil _
  have hr_hi : (r : ℝ) < 2 * Q / m + 1 := hr ▸ Nat.ceil_lt_add_one (div_nonneg (by linarith) hm0.le)
  have hr1' : (1 : ℝ) ≤ r := le_trans (by rw [le_div_iff₀ hm0]; linarith) hr_lo
  have hr1 : 1 ≤ r := by exact_mod_cast hr1'
  have hSlo : 2 * Q ≤ r * m := by rwa [div_le_iff₀ hm0] at hr_lo
  have hShi : (r : ℝ) * m ≤ 3 * Q := by
    have := mul_lt_mul_of_pos_right hr_hi hm0
    rw [add_mul, div_mul_cancel₀ _ hm0.ne'] at this
    linarith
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
    have hlogQ := logb_Q_le (N := N) hdR hN1 hη (le_max_left Cη 1) (le_max_right Cη 1)
      (by rw [hN]; exact hD)
    rw [← hm, ← hQ] at hlogQ
    have hJQ : ((B * r : ℕ) : ℝ) ≤ 3 * B * Q := by
      rw [hJR]
      have hr3 : (r : ℝ) ≤ 3 * Q := by
        have : (r : ℝ) * 1 ≤ r * m := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg r)
        linarith
      have := mul_le_mul_of_nonneg_left hr3 (show (0 : ℝ) ≤ B by linarith)
      linarith
    rw [hb]
    exact digit_budget_le (by linarith) hB1 hJ1 ht1 (by linarith) hJQ hlogt hlogQ hδ
      (hMth1.trans hmM) (hMth2.trans hmM) (hMth3.trans hmM)
  -- The certificate.
  have hmr : m ≤ (r : ℝ) * m := le_mul_of_one_le_left hm0.le hr1'
  have hbS : b ≤ r * m := hbm.trans ((mul_le_of_le_one_left hm0.le (by linarith)).trans hmr)
  have hgap : b ≤ M.c₀ * m / 16 :=
    hbm.trans ((mul_le_mul_of_nonneg_right hc'c hm0.le).trans (le_of_eq (by ring)))
  have hk1 : ((Fintype.card (D × Fin d) : ℝ) + 1) * (2 : ℝ) ^ (-((r : ℝ) * m)) ≤ 1 / 4 := by
    have e : (Fintype.card (D × Fin d) : ℝ) = N * d := by
      rw [Fintype.card_prod, Fintype.card_fin, hN]; push_cast; ring
    rw [e]
    exact kraft_labels hdR hN1 (by rw [← hQ]; exact hSlo)
  have hk2 : (2 * ((B * r : ℕ) : ℝ) * t) * (2 : ℝ) ^ (-b) ≤ 1 / 4 := by
    rw [hb, mul_two_rpow_neg (by positivity)]
    norm_num
  rw [hm] at hbS hgap hk1
  obtain ⟨Cn, _, K, u, Z, hmem, hu, hcent, hZ, hpair⟩ := exists_certificate_of_lampSources M hd2 S
    hcover hS (B := B) (r := r) (b := b) hB₀ hB16 hr1 hb1 hbS hk1 hk2 hgap
  refine ⟨Cn, inferInstance, K, u, Z, hmem, hu, hcent, fun f => ?_, fun f i hi => ?_⟩
  · refine (hZ f).trans ?_
    rw [← hN, ← hm]
    exact four_mul_le_log hdR hN1 (by rw [← hQ]; exact hShi)
  · exact (sqrt_log_le hc₀ hdR).trans (hpair f i hi)

end Cslib.Placement
