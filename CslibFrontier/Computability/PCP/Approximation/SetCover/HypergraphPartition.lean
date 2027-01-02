/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.Approximation.SetCover.HypergraphPartition.Core
public import CslibFrontier.Computability.PCP.Approximation.SetCover.HypergraphPartition.PolyTime
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit hypergraph partition systems: asymptotic bounds and entry point

This module publicly re-exports
`CslibFrontier.Computability.PCP.Approximation.SetCover.HypergraphPartition.Core` and
`CslibFrontier.Computability.PCP.Approximation.SetCover.HypergraphPartition.PolyTime` and
establishes the asymptotic parameter selector (`explicitParams`, `explicitThreshold`) and tight
logarithmic universe bounds (`explicitPartitionSystem_asymptotic`) for the **selected-size explicit
variant** of the hypergraph partition system `B(u, L, D, ℓ)` ([Feige1998]; [Moshkovitz2015],
Lemma 4.9; [DinurSteurer2014], Definition 6.5) together with executable Stage 3 materialization
bounds.

Once `ℓ ≥ explicitThreshold L D s`, `1 ≤ s`, and `8 * s ≤ D`, the explicit three-stage
construction over `[0, T₁) × [0, P^{2m}) × [0, u₁^b)` at the selected universe size
`u = explicitSize (explicitParams L D s ℓ)` simultaneously satisfies:

* `(explicitPartitionSystem p hD).Separates ℓ`,
* `(ℓ : ℝ) / D ≤ Real.log u`,
* `(1 - 1 / s) * D * Real.log u ≤ ℓ`, and
* both Stage 3 materialization dominance bounds `(r * D) ^ min r t ≤ u` and `stage3Size r D t ≤ u`
  (discharging the fuel hypotheses of `explicitPartitionSetSystemCapped_eq` and
  `computableInPolyTime_explicitPartitionSetSystemCapped`).

Unlike [Moshkovitz2015], Lemma 4.9, which quantifies over every sufficiently large prescribed
universe size `u`, `explicitPartitionSystem_asymptotic` constructs the partition system only at the
single selected size `u = explicitSize (explicitParams L D s ℓ)`. The arbitrary prescribed
universe-size extension of [Moshkovitz2015], Lemma 4.9 remains open, as do downstream
`(1 - α) ln N` Set Cover inapproximability reductions.

## Main definitions

* `Cslib.PCP.explicitParams`: explicit parameter selector `(L, D, s, ℓ) ↦ PartitionParams`.
* `Cslib.PCP.explicitThreshold`: separation threshold `ℓ₀(L, D, s)`.

## Main results

* `Cslib.PCP.explicitPartitionSystem_log_lower`, `Cslib.PCP.explicitPartitionSystem_log_upper`:
  general upper and lower bounds on `Real.log (explicitSize p)`.
* `Cslib.PCP.stage3_tuples_le_explicitSize`, `Cslib.PCP.stage3Size_le_explicitSize`:
  Stage 3 size dominance bounds relative to `explicitSize p`.
* `Cslib.PCP.explicitParams_separates`: Stage 2 Bellare–Rompel separation for `explicitParams`.
* `Cslib.PCP.explicitPartitionSystem_asymptotic`: selected-size explicit variant of
  [Moshkovitz2015], Lemma 4.9 combining separation, tight logarithmic universe bounds, and
  executable Stage 3 materialization bounds.

## References

Reuses `CslibFrontier.Computability.PCP.Approximation.SetCover.HypergraphPartition.Core`,
`CslibFrontier.Computability.PCP.Approximation.SetCover.HypergraphPartition.PolyTime`, and
`CslibFrontier.Tactic.LinarithCast` (Samuel Schlesinger), which build on in-repo
libraries by Christian Reitwiessner, Samuel Schlesinger, Erik Demaine, Renfei Zhou, Uladzislau
Artsemyeu, Karn Seth, Phillipp Schoppmann, Rasoul, Vincent Liew, Anton Kovsharov, Anthropic, PBC,
and OpenAI.

* [U. Feige, *A threshold of ln n for approximating set cover*][Feige1998]
* [I. Dinur, D. Steurer, *Analytical approach to parallel repetition*][DinurSteurer2014]
  (arXiv:1305.1979v3, Definition 6.5)
* [D. Moshkovitz, *The projection games conjecture and the NP-hardness of ln n-approximating
  set-cover*][Moshkovitz2015] (ToC 11(7):221–235, Lemma 4.9)
-/

public section

namespace Cslib.PCP

/-! ### Asymptotic parameter selection and logarithmic bounds -/

/-- Explicit parameter selector for `L` partitions, `D` blocks, inverse accuracy `s` (`α = 1 / s`),
and separation target `ℓ`. -/
@[expose] def explicitParams (L D s ℓ : ℕ) : PartitionParams where
  numPartitions := L
  numParts := D
  buckets := Nat.sqrt ℓ
  bucketCap := ((8 * s + 1) * ℓ) / (8 * s * Nat.sqrt ℓ) + 2
  halfIndep := Nat.clog 2 (2 * Nat.sqrt ℓ + 1) + 2
  target := ℓ

private theorem stage3Size_ge_exp {r D t : ℕ} (hD : 2 ≤ D) (ht : t ≤ r) :
    Real.exp ((t : ℝ) / (D : ℝ)) ≤ (stage3Size r D t : ℝ) := by
  rw [stage3Size_eq, Nat.min_eq_right ht]
  have h1 : 0 < (D - 1) ^ t := Nat.pow_pos (by omega)
  have hD1 : (0 : ℝ) < ((D - 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have hq : ((D : ℝ) / ((D - 1 : ℕ) : ℝ)) ^ t ≤
      ((D ^ t + (D - 1) ^ t - 1) / (D - 1) ^ t : ℕ) := by
    rw [div_pow, div_le_iff₀ (pow_pos hD1 t)]
    have hmul : D ^ t ≤ (D - 1) ^ t * ((D ^ t + (D - 1) ^ t - 1) / (D - 1) ^ t) := by
      have := Nat.div_add_mod (D ^ t + (D - 1) ^ t - 1) ((D - 1) ^ t)
      have := Nat.mod_lt (D ^ t + (D - 1) ^ t - 1) h1
      omega
    exact_mod_cast hmul.trans_eq (mul_comm _ _)
  have hexp1 : Real.exp (1 / (D : ℝ)) ≤ (D : ℝ) / ((D - 1 : ℕ) : ℝ) := by
    have hpos : (0 : ℝ) < 1 - 1 / (D : ℝ) := by
      rw [sub_pos, div_lt_one (by positivity)]
      cast_linarith
    have hinv : 1 - 1 / (D : ℝ) ≤ (Real.exp (1 / (D : ℝ)))⁻¹ := by
      rw [← Real.exp_neg]
      linarith [Real.add_one_le_exp (-(1 / (D : ℝ)))]
    have hle := one_div_le_one_div_of_le hpos hinv
    rw [one_div, inv_inv] at hle
    rw [Nat.cast_sub (by omega : 1 ≤ D), Nat.cast_one]
    refine hle.trans_eq ?_
    have : (D : ℝ) ≠ 0 := by positivity
    field_simp
  calc Real.exp ((t : ℝ) / (D : ℝ))
      = (Real.exp (1 / (D : ℝ))) ^ t := by
        rw [← Real.exp_natCast_mul]
        congr 1
        ring
    _ ≤ ((D : ℝ) / ((D - 1 : ℕ) : ℝ)) ^ t := pow_le_pow_left₀ (by positivity) hexp1 t
    _ ≤ ((D ^ t + (D - 1) ^ t - 1) / (D - 1) ^ t : ℕ) := hq
    _ ≤ (((D ^ t + (D - 1) ^ t - 1) / (D - 1) ^ t : ℕ) : ℝ) *
          ((Nat.clog 2 ((r * D) ^ t + 1) + 1 : ℕ) : ℝ) :=
        le_mul_of_one_le_right (by positivity) (by exact_mod_cast Nat.succ_pos _)
    _ = _ := by
        push_cast
        rfl

private theorem stage3Size_le_exp_cube {r D t : ℕ} (hr : 8 ≤ r) (hD : 2 ≤ D) :
    (stage3Size r D t : ℝ) ≤
      Real.exp ((t : ℝ) / ((D - 1 : ℕ) : ℝ)) * ((r * D : ℕ) : ℝ) ^ 3 := by
  rw [stage3Size_eq]
  set t' := min r t
  have h1 : 0 < (D - 1) ^ t' := Nat.pow_pos (by omega)
  have hq_le : (((D ^ t' + (D - 1) ^ t' - 1) / (D - 1) ^ t' : ℕ) : ℝ) ≤
      2 * ((D : ℝ) / ((D - 1 : ℕ) : ℝ)) ^ t' := by
    have hdiv : (D ^ t' + (D - 1) ^ t' - 1) / (D - 1) ^ t' ≤ D ^ t' / (D - 1) ^ t' + 1 :=
      (Nat.div_le_div_right (Nat.sub_le _ _)).trans_eq (Nat.add_div_right _ h1)
    have hle1 : (1 : ℝ) ≤ ((D : ℝ) / ((D - 1 : ℕ) : ℝ)) ^ t' :=
      one_le_pow₀ ((one_le_div (by exact_mod_cast (by omega : 0 < D - 1))).2
        (by exact_mod_cast Nat.sub_le D 1))
    have hdiv_r : ((D ^ t' / (D - 1) ^ t' : ℕ) : ℝ) ≤ ((D : ℝ) / ((D - 1 : ℕ) : ℝ)) ^ t' := by
      rw [div_pow]
      exact_mod_cast (Nat.cast_div_le (m := D ^ t') (n := (D - 1) ^ t') (α := ℝ))
    cast_linarith
  have hexp_ge : (D : ℝ) / ((D - 1 : ℕ) : ℝ) ≤ Real.exp (1 / ((D - 1 : ℕ) : ℝ)) := by
    have hD1 : ((D - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : D - 1 ≠ 0)
    have hsub : (D : ℝ) = ((D - 1 : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ D), Nat.cast_one]
      ring
    rw [hsub, add_div, div_self hD1]
    linarith [Real.add_one_le_exp (1 / ((D - 1 : ℕ) : ℝ))]
  have hpow_exp : ((D : ℝ) / ((D - 1 : ℕ) : ℝ)) ^ t' ≤
      Real.exp ((t : ℝ) / ((D - 1 : ℕ) : ℝ)) :=
    (pow_le_pow_left₀ (by positivity) hexp_ge t').trans <|
      (by rw [← Real.exp_natCast_mul]; congr 1; ring :
        (Real.exp (1 / ((D - 1 : ℕ) : ℝ))) ^ t' = Real.exp ((t' : ℝ) / ((D - 1 : ℕ) : ℝ))) ▸
      Real.exp_le_exp.2 (div_le_div_of_nonneg_right (Nat.cast_le.2 (Nat.min_le_right r t))
        (by positivity))
  have h2cl : 2 * (Nat.clog 2 ((r * D) ^ t' + 1) + 1) ≤ (r * D) ^ 3 := by
    have hW_pow : (r * D) ^ t' ≤ 2 ^ (r * D * r) :=
      (Nat.pow_le_pow_right (by nlinarith) (Nat.min_le_left r t)).trans <|
        (Nat.pow_le_pow_left Nat.lt_two_pow_self.le r).trans_eq (pow_mul 2 _ r).symm
    have hclW : Nat.clog 2 ((r * D) ^ t' + 1) ≤ r * D * r + 1 :=
      Nat.clog_le_of_le_pow (by
        have := Nat.one_le_two_pow (n := r * D * r)
        rw [pow_succ]
        omega)
    have hsq : r * D ≤ (r * D) * (r * D) := Nat.le_mul_self _
    have h2r : 2 * r ≤ r * D := by nlinarith
    have hrD : 16 ≤ r * D := by nlinarith
    have hcube : 2 * (Nat.clog 2 ((r * D) ^ t' + 1) + 1) ≤ (r * D) * (r * D) * (r * D) := by
      nlinarith
    exact hcube.trans_eq (by ring)
  have h2cl_r : 2 * ((Nat.clog 2 ((r * D) ^ t' + 1) + 1 : ℕ) : ℝ) ≤ ((r * D : ℕ) : ℝ) ^ 3 := by
    exact_mod_cast h2cl
  have h1' := mul_le_mul (hq_le.trans (mul_le_mul_of_nonneg_left hpow_exp (by norm_num)))
    (le_refl ((Nat.clog 2 ((r * D) ^ t' + 1) + 1 : ℕ) : ℝ)) (by positivity) (by positivity)
  have h2' : 2 * Real.exp ((t : ℝ) / ((D - 1 : ℕ) : ℝ)) *
      ((Nat.clog 2 ((r * D) ^ t' + 1) + 1 : ℕ) : ℝ) ≤
      Real.exp ((t : ℝ) / ((D - 1 : ℕ) : ℝ)) * ((r * D : ℕ) : ℝ) ^ 3 :=
    (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left h2cl_r (Real.exp_pos _).le)
  rw [Nat.cast_mul]
  exact h1'.trans h2'

/-- Lower bound `(b * t) / D ≤ Real.log (explicitSize p)` whenever `2 ≤ D` and `t ≤ r`. -/
theorem explicitPartitionSystem_log_lower {p : PartitionParams} (hD : 2 ≤ p.numParts)
    (htr : p.bucketCap ≤ stage1Bound p.numPartitions p.target) :
    ((p.buckets * p.bucketCap : ℕ) : ℝ) / (p.numParts : ℝ) ≤ Real.log (explicitSize p) := by
  have hT1 : (1 : ℝ) ≤ stage1Count p.numPartitions p.target :=
    Nat.one_le_cast.2 (stage1Count_pos _ _)
  have hP1 : (1 : ℝ) ≤ stage2Prime (stage1Bound p.numPartitions p.target) p.buckets ^
      (2 * p.halfIndep) :=
    one_le_pow₀ (Nat.one_le_cast.2 (stage2Prime_spec _ _).1.pos)
  have hu1 := stage3Size_ge_exp (r := stage1Bound p.numPartitions p.target) hD htr
  have hpow : Real.exp (((p.buckets * p.bucketCap : ℕ) : ℝ) / (p.numParts : ℝ)) ≤
      (explicitSize p : ℝ) := by
    rw [explicitSize_eq]
    push_cast
    calc Real.exp (((p.buckets : ℝ) * (p.bucketCap : ℝ)) / (p.numParts : ℝ))
        = (Real.exp ((p.bucketCap : ℝ) / (p.numParts : ℝ))) ^ p.buckets := by
          rw [← Real.exp_natCast_mul]
          congr 1
          ring
      _ ≤ (stage3Size (stage1Bound p.numPartitions p.target) p.numParts p.bucketCap : ℝ) ^
            p.buckets := pow_le_pow_left₀ (by positivity) hu1 p.buckets
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le hT1 hP1)
  rw [← Real.log_exp (((p.buckets * p.bucketCap : ℕ) : ℝ) / (p.numParts : ℝ))]
  exact Real.log_le_log (Real.exp_pos _) hpow

private theorem stage1Count_le_bound (L ℓ : ℕ) :
    ℓ ≤ stage1Count L ℓ ∧ stage1Count L ℓ ≤ stage1Bound L ℓ :=
  ⟨by rw [stage1Count_eq]; nlinarith [Nat.le_mul_self ℓ],
   by rw [stage1Bound_eq]; nlinarith⟩

/-- Upper bound on `Real.log (explicitSize p)` separating the main `(b * t) / (D - 1)` term from
the Stage 1–3 logarithmic overhead `(1 + 4m + 3b) * Real.log (r * D)`. -/
theorem explicitPartitionSystem_log_upper {p : PartitionParams} (hD : 2 ≤ p.numParts)
    (hbb : p.buckets * p.buckets ≤ stage1Bound p.numPartitions p.target) :
    Real.log (explicitSize p) ≤
      ((p.buckets * p.bucketCap : ℕ) : ℝ) / ((p.numParts - 1 : ℕ) : ℝ) +
        (1 + 4 * (p.halfIndep : ℝ) + 3 * (p.buckets : ℝ)) *
          Real.log ((stage1Bound p.numPartitions p.target * p.numParts : ℕ) : ℝ) := by
  set T₁ := stage1Count p.numPartitions p.target
  set r := stage1Bound p.numPartitions p.target
  set P := stage2Prime r p.buckets
  have hr8 : 8 ≤ r := eight_le_stage1Bound _ _
  have hT1_pos : (0 : ℝ) < T₁ := Nat.cast_pos.2 (stage1Count_pos _ _)
  have hP_pos : (0 : ℝ) < P := Nat.cast_pos.2 (stage2Prime_spec _ _).1.pos
  have hu1_pos : (0 : ℝ) < stage3Size r p.numParts p.bucketCap :=
    Nat.cast_pos.2 (stage3Size_pos hD _)
  have hlogT1 : Real.log (T₁ : ℝ) ≤ Real.log ((r * p.numParts : ℕ) : ℝ) :=
    Real.log_le_log hT1_pos (by
      exact_mod_cast (stage1Count_le_bound _ _).2.trans (Nat.le_mul_of_pos_right r (by omega)))
  have hlogP : Real.log (P : ℝ) ≤ 2 * Real.log ((r * p.numParts : ℕ) : ℝ) := by
    have hP2 : P ≤ (r * p.numParts) ^ 2 := by
      have hspec := (stage2Prime_spec r p.buckets).2.2
      rw [max_eq_left hbb] at hspec
      have hrD : 16 ≤ r * p.numParts := by nlinarith
      rw [sq]
      nlinarith
    simpa [Real.log_pow] using Real.log_le_log hP_pos
      (by exact_mod_cast hP2 : (P : ℝ) ≤ ((r * p.numParts : ℕ) : ℝ) ^ 2)
  have hlog_u1 : Real.log (stage3Size r p.numParts p.bucketCap : ℝ) ≤
      (p.bucketCap : ℝ) / ((p.numParts - 1 : ℕ) : ℝ) +
        3 * Real.log ((r * p.numParts : ℕ) : ℝ) := by
    have h1 := Real.log_le_log hu1_pos (stage3Size_le_exp_cube (t := p.bucketCap) hr8 hD)
    rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_pow] at h1
    simpa using h1
  have hex_eq : (explicitSize p : ℝ) =
      (T₁ : ℝ) * (P : ℝ) ^ (2 * p.halfIndep) *
        (stage3Size r p.numParts p.bucketCap : ℝ) ^ p.buckets := by
    rw [explicitSize_eq]
    push_cast
    rfl
  rw [hex_eq, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  have hmul_b := mul_le_mul_of_nonneg_left hlog_u1 (Nat.cast_nonneg p.buckets)
  have hmul_m := mul_le_mul_of_nonneg_left hlogP (by positivity : (0 : ℝ) ≤ 2 * (p.halfIndep : ℝ))
  have hcast : ((p.buckets * p.bucketCap : ℕ) : ℝ) / ((p.numParts - 1 : ℕ) : ℝ) =
      (p.buckets : ℝ) * ((p.bucketCap : ℝ) / ((p.numParts - 1 : ℕ) : ℝ)) := by
    rw [Nat.cast_mul, mul_div_assoc]
  rw [hcast, Nat.cast_mul, Nat.cast_ofNat]
  linarith

/-- Stage 3 tuple count bound: whenever `2 ≤ D` and `D * Real.log (r * D) ≤ b`,
`(r * D) ^ min r t ≤ explicitSize p`. -/
theorem stage3_tuples_le_explicitSize {p : PartitionParams} (hD : 2 ≤ p.numParts)
    (hlog : (p.numParts : ℝ) *
      Real.log ((stage1Bound p.numPartitions p.target * p.numParts : ℕ) : ℝ) ≤ (p.buckets : ℝ)) :
    (stage1Bound p.numPartitions p.target * p.numParts) ^
        min (stage1Bound p.numPartitions p.target) p.bucketCap ≤ explicitSize p := by
  set r := stage1Bound p.numPartitions p.target
  let p' : PartitionParams := { p with bucketCap := min r p.bucketCap }
  have hex : explicitSize p' = explicitSize p := by
    rw [explicitSize_eq, explicitSize_eq]
    dsimp only [p']
    rw [stage3Size_eq, stage3Size_eq, Nat.min_eq_right (Nat.min_le_left r p.bucketCap)]
  have hr8 : 8 ≤ r := eight_le_stage1Bound _ _
  have hlog_pow : Real.log (((r * p.numParts) ^ min r p.bucketCap : ℕ) : ℝ) ≤
      Real.log (explicitSize p : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]
    have h1 : Real.log ((r * p.numParts : ℕ) : ℝ) ≤ (p.buckets : ℝ) / (p.numParts : ℝ) :=
      (le_div_iff₀ (by positivity : (0 : ℝ) < p.numParts)).2 (by linarith)
    calc ((min r p.bucketCap : ℕ) : ℝ) * Real.log ((r * p.numParts : ℕ) : ℝ)
        ≤ ((min r p.bucketCap : ℕ) : ℝ) * ((p.buckets : ℝ) / (p.numParts : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      _ = ((p.buckets * min r p.bucketCap : ℕ) : ℝ) / (p.numParts : ℝ) := by
          rw [Nat.cast_mul]
          ring
      _ ≤ Real.log (explicitSize p' : ℝ) :=
          explicitPartitionSystem_log_lower (p := p') hD (Nat.min_le_left r p.bucketCap)
      _ = Real.log (explicitSize p : ℝ) := by rw [hex]
  exact Nat.cast_le.1 ((Real.log_le_log_iff (by positivity)
    (Nat.cast_pos.2 (explicitSize_pos hD))).1 hlog_pow)

/-- Stage 3 row count `stage3Size` is at most `explicitSize p` whenever `1 ≤ p.buckets`. -/
theorem stage3Size_le_explicitSize {p : PartitionParams} (hb : 1 ≤ p.buckets) :
    stage3Size (stage1Bound p.numPartitions p.target) p.numParts p.bucketCap ≤ explicitSize p := by
  rw [explicitSize_eq]
  have h1 : 1 ≤ stage1Count p.numPartitions p.target *
      stage2Prime (stage1Bound p.numPartitions p.target) p.buckets ^ (2 * p.halfIndep) :=
    Nat.mul_pos (stage1Count_pos _ _) (Nat.pow_pos (stage2Prime_spec _ _).1.pos)
  exact (Nat.le_self_pow (by omega) _).trans (Nat.le_mul_of_pos_left _ h1)

/-- Explicit separation threshold `ℓ₀(L, D, s)` above which `explicitParams L D s ℓ` satisfies all
Bellare–Rompel, logarithmic, and Stage 3 polynomial-time size guarantees simultaneously. -/
def explicitThreshold (L D s : ℕ) : ℕ :=
  let c₁ := 40000 * s * s
  let c₂ := 2048 * s * D * (Nat.clog 2 (Nat.clog 2 L + 2) + 4)
  max (c₁ * c₁ * c₁ * c₁) (c₂ * c₂ * c₂ * c₂)

/-- Defining equation for `explicitThreshold`. -/
theorem explicitThreshold_eq (L D s : ℕ) :
    explicitThreshold L D s =
      let c₁ := 40000 * s * s
      let c₂ := 2048 * s * D * (Nat.clog 2 (Nat.clog 2 L + 2) + 4)
      max (c₁ * c₁ * c₁ * c₁) (c₂ * c₂ * c₂ * c₂) := by rfl

private theorem real_log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hx)
  have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [← Real.sq_sqrt hx.le, Real.log_pow]
    norm_num
  linarith

private theorem nat_clog_two_le_real_log {n : ℕ} (hn : 1 ≤ n) :
    (Nat.clog 2 n : ℝ) ≤ 2 * Real.log (n : ℝ) + 1 := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · simp
  · have hc1 : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by decide) hgt
    have hlt_nat : 2 ^ (Nat.clog 2 n - 1) < n := by
      by_contra hle
      push Not at hle
      have := Nat.clog_le_of_le_pow hle
      omega
    have hlog : ((Nat.clog 2 n - 1 : ℕ) : ℝ) * Real.log 2 < Real.log (n : ℝ) := by
      simpa [Real.log_pow] using Real.log_lt_log (by positivity)
        (by exact_mod_cast hlt_nat : (2 : ℝ) ^ (Nat.clog 2 n - 1) < n)
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have hinv : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2))⁻¹ := by
        rw [← Real.exp_neg]
        linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
      have hle : Real.exp (1 / 2) ≤ 2 := by
        simpa [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2) hinv
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hle
    rw [Nat.cast_sub hc1, Nat.cast_one] at hlog
    nlinarith [Real.log_nonneg (by exact_mod_cast hn : (1 : ℝ) ≤ n)]

private theorem explicitParams_m_bound {b : ℕ} (hb : 1 ≤ b) :
    ((Nat.clog 2 (2 * b + 1) + 2 : ℕ) : ℝ) ≤ 11 * Real.sqrt (b : ℝ) := by
  have hcl := nat_clog_two_le_real_log (by omega : 1 ≤ 2 * b + 1)
  have hrt := real_log_le_two_sqrt (by positivity : (0 : ℝ) < (2 * b + 1 : ℕ))
  have hsq1 : (1 : ℝ) ≤ Real.sqrt (b : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hb)
  have hsq2 : Real.sqrt (2 * (b : ℝ) + 1) ≤ 2 * Real.sqrt (b : ℝ) := by
    have : Real.sqrt (2 * (b : ℝ) + 1) ≤ Real.sqrt ((2 : ℝ) ^ 2 * (b : ℝ)) :=
      Real.sqrt_le_sqrt (by cast_nlinarith)
    rwa [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)] at this
  cast_linarith

private theorem explicitParams_sqrt_ge_c1 {L D s ℓ : ℕ} (hℓ : explicitThreshold L D s ≤ ℓ) :
    (40000 * s * s) ^ 2 ≤ Nat.sqrt ℓ := by
  rw [explicitThreshold_eq] at hℓ
  rw [Nat.le_sqrt]
  calc (40000 * s * s) ^ 2 * (40000 * s * s) ^ 2
      = 40000 * s * s * (40000 * s * s) * (40000 * s * s) * (40000 * s * s) := by ring
    _ ≤ ℓ := (le_max_left _ _).trans hℓ

private theorem explicitParams_margin_ge {L D s ℓ : ℕ} (hs : 1 ≤ s)
    (hℓ : explicitThreshold L D s ≤ ℓ) :
    let b := Nat.sqrt ℓ
    let μ : ℝ := (ℓ : ℝ) * (1 / (b : ℝ) + 1 / (stage2Prime (stage1Bound L ℓ) b : ℝ))
    μ ≤ (ℓ : ℝ) / b * (1 + 1 / b) ∧
    ((ℓ : ℝ) / b) / (16 * (s : ℝ)) ≤ ((explicitParams L D s ℓ).bucketCap : ℝ) + 1 - μ := by
  dsimp only
  set b := Nat.sqrt ℓ
  set P := stage2Prime (stage1Bound L ℓ) b
  set μ : ℝ := (ℓ : ℝ) * (1 / (b : ℝ) + 1 / (P : ℝ))
  have hb_lin : 40000 * s * s ≤ b :=
    (Nat.le_mul_self _).trans (by simpa [sq] using explicitParams_sqrt_ge_c1 hℓ)
  have hb_pos : 1 ≤ b := le_trans (by nlinarith [Nat.mul_le_mul hs hs]) hb_lin
  have hb_16s : 16 * s ≤ b := le_trans (by nlinarith [Nat.mul_le_mul hs hs]) hb_lin
  have hP_gt : b * b < P := lt_of_le_of_lt ((le_max_right _ _).trans (Nat.le_succ _))
    (stage2Prime_spec _ b).2.1
  have hμ_le : μ ≤ (ℓ : ℝ) / b * (1 + 1 / b) := by
    have hinv : 1 / (P : ℝ) ≤ 1 / ((b : ℝ) * b) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hP_gt.le)
    have h1 : μ ≤ (ℓ : ℝ) * (1 / (b : ℝ) + 1 / ((b : ℝ) * b)) := by
      dsimp only [μ]
      gcongr
    exact h1.trans_eq (by field_simp)
  have hdiv_nat : (8 * s + 1) * ℓ ≤ ((explicitParams L D s ℓ).bucketCap - 1) * (8 * s * b) := by
    have := (Nat.lt_div_mul_add (a := (8 * s + 1) * ℓ) (by positivity : 0 < 8 * s * b)).le
    change (8 * s + 1) * ℓ ≤ (((8 * s + 1) * ℓ) / (8 * s * b) + 1) * (8 * s * b)
    nlinarith
  have hdivR : (1 + 1 / (8 * (s : ℝ))) * ((ℓ : ℝ) / b) ≤
      ((explicitParams L D s ℓ).bucketCap : ℝ) - 1 := by
    have hsub : ((explicitParams L D s ℓ).bucketCap : ℝ) - 1 =
        (((explicitParams L D s ℓ).bucketCap - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by simp [explicitParams]), Nat.cast_one]
    rw [hsub]
    field_simp
    cast_nlinarith only [hdiv_nat]
  have h16 : (1 : ℝ) / b ≤ 1 / (16 * (s : ℝ)) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hb_16s)
  refine ⟨hμ_le, ?_⟩
  have hq_nn : (0 : ℝ) ≤ (ℓ : ℝ) / b := by positivity
  nlinarith [show (1 : ℝ) / (8 * (s : ℝ)) = 2 * (1 / (16 * (s : ℝ))) by ring,
    show ((ℓ : ℝ) / b) / (16 * (s : ℝ)) = (1 / (16 * (s : ℝ))) * ((ℓ : ℝ) / b) by ring]

/-- Verification of the Stage 2 Bellare–Rompel conditions for `explicitParams L D s ℓ`. -/
theorem explicitParams_separates {L D s ℓ : ℕ} (hs : 1 ≤ s) (hD : 2 ≤ D)
    (hℓ : explicitThreshold L D s ≤ ℓ) :
    (explicitPartitionSystem (explicitParams L D s ℓ) hD).Separates ℓ := by
  set p := explicitParams L D s ℓ
  set b := Nat.sqrt ℓ
  set m := Nat.clog 2 (2 * b + 1) + 2
  have hb_ge := explicitParams_sqrt_ge_c1 hℓ
  have hb_pos : 1 ≤ b := le_trans (by nlinarith [Nat.mul_le_mul hs hs])
    ((Nat.le_mul_self (40000 * s * s)).trans (by simpa [sq] using hb_ge))
  set μ : ℝ := (ℓ : ℝ) * (1 / (b : ℝ) + 1 / (stage2Prime (stage1Bound L ℓ) b : ℝ))
  set a : ℝ := (p.bucketCap : ℝ) + 1 - μ
  obtain ⟨hμ_le, ha_ge⟩ := explicitParams_margin_ge hs hℓ
  have hb0 : (0 : ℝ) < b := by positivity
  have hℓb_ge : (b : ℝ) ≤ (ℓ : ℝ) / b := (le_div_iff₀ hb0).2 (by exact_mod_cast Nat.sqrt_le ℓ)
  have hms_le : 3072 * (s : ℝ) ^ 2 * (m : ℝ) ≤ (b : ℝ) := by
    have hsqrt_le : 40000 * (s : ℝ) ^ 2 ≤ Real.sqrt (b : ℝ) :=
      Real.le_sqrt_of_sq_le (by cast_nlinarith)
    have hm_b : (m : ℝ) ≤ 11 * Real.sqrt (b : ℝ) := explicitParams_m_bound hb_pos
    nlinarith [Real.mul_self_sqrt hb0.le, sq_nonneg (s : ℝ), Real.sqrt_nonneg (b : ℝ),
      mul_le_mul_of_nonneg_left hm_b (by positivity : (0 : ℝ) ≤ 3072 * (s : ℝ) ^ 2),
      mul_le_mul_of_nonneg_right hsqrt_le (Real.sqrt_nonneg (b : ℝ))]
  have hμ_ge : (b : ℝ) ≤ μ := by
    nlinarith [div_nonneg (Nat.cast_nonneg (α := ℝ) ℓ)
        (Nat.cast_nonneg (α := ℝ) (stage2Prime (stage1Bound L ℓ) b)),
      show μ = (ℓ : ℝ) / b + (ℓ : ℝ) / (stage2Prime (stage1Bound L ℓ) b : ℝ) by ring]
  have ha_pos : 0 < a := lt_of_lt_of_le (div_pos (hb0.trans_le hℓb_ge) (by positivity)) ha_ge
  have hrat : 3 * (m : ℝ) * μ / a ^ 2 ≤ 1 / 2 := by
    have hμ_2 : μ ≤ 2 * ((ℓ : ℝ) / b) := by
      nlinarith [div_le_one_of_le₀ (by exact_mod_cast hb_pos : (1 : ℝ) ≤ b) hb0.le]
    have ha_sq : ((ℓ : ℝ) / b) ^ 2 / (256 * (s : ℝ) ^ 2) ≤ a ^ 2 :=
      le_trans (le_of_eq (by ring)) (pow_le_pow_left₀ (by positivity) ha_ge 2)
    rw [div_le_iff₀ (pow_pos ha_pos 2)]
    have hstep : 6 * (m : ℝ) * (2 * ((ℓ : ℝ) / b)) ≤ ((ℓ : ℝ) / b) ^ 2 / (256 * (s : ℝ) ^ 2) :=
      (le_div_iff₀ (by positivity)).2
        (by nlinarith [hms_le.trans hℓb_ge, show (0 : ℝ) ≤ (ℓ : ℝ) / b by positivity])
    nlinarith
  have htail : (b : ℝ) * (2 * (3 * (m : ℝ) * μ / a ^ 2) ^ m) < 1 := by
    have h2m : (4 : ℝ) * (2 * (b : ℝ) + 1) ≤ (2 : ℝ) ^ m :=
      (mul_le_mul_of_nonneg_left
        (by exact_mod_cast Nat.le_pow_clog (b := 2) (by decide) (2 * b + 1) :
          2 * (b : ℝ) + 1 ≤ (2 : ℝ) ^ Nat.clog 2 (2 * b + 1))
        (by norm_num)).trans_eq (by
          rw [show m = Nat.clog 2 (2 * b + 1) + 2 from rfl, pow_add]
          ring)
    have hinv : (3 * (m : ℝ) * μ / a ^ 2) ^ m ≤ 1 / (4 * (2 * (b : ℝ) + 1)) :=
      (pow_le_pow_left₀ (by positivity) hrat m).trans
        ((one_div_pow (2 : ℝ) m).symm ▸ one_div_le_one_div_of_le (by positivity) h2m)
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv (by norm_num))
      (by positivity)).trans_lt ?_
    rw [show (b : ℝ) * (2 * (1 / (4 * (2 * (b : ℝ) + 1)))) =
      2 * (b : ℝ) / (4 * (2 * (b : ℝ) + 1)) by ring, div_lt_one (by positivity)]
    linarith
  have hmμ : 2 * (m : ℝ) ≤ 3 * μ := by
    have : (1 : ℝ) ≤ 3072 * (s : ℝ) ^ 2 := by cast_nlinarith only [hs]
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  exact explicitPartitionSystem_separates p hD hb_pos le_rfl hmμ ha_pos
    (le_of_eq (add_sub_cancel _ _)) htail

private theorem explicitParams_log_rD_small {L D s ℓ : ℕ} (hs : 1 ≤ s) (hD : 1 ≤ D)
    (hℓ : explicitThreshold L D s ≤ ℓ) :
    (D : ℝ) * Real.log ((stage1Bound L ℓ * D : ℕ) : ℝ) ≤ (Nat.sqrt ℓ : ℝ) / (64 * (s : ℝ)) := by
  set b := Nat.sqrt ℓ
  set K := Nat.clog 2 (Nat.clog 2 L + 2) + 4
  have hb_ge : (2048 * s * D * K) ^ 2 ≤ b := by
    rw [explicitThreshold_eq] at hℓ
    exact Nat.le_sqrt.2 ((le_of_eq (by ring)).trans ((le_max_right _ _).trans hℓ))
  have hK4 : 4 ≤ K := Nat.le_add_left 4 _
  have hb_lin : 2048 * s * D * K ≤ b := (Nat.le_mul_self _).trans (by simpa [sq] using hb_ge)
  have hbD : 2048 * D ≤ b := le_trans (by nlinarith [Nat.mul_le_mul hs hK4]) hb_lin
  have hb_pos : 1 ≤ b := by omega
  have hrD_nat : stage1Bound L ℓ * D ≤ (b ^ 6 * 2 ^ K) ^ 2 := by
    have hKpow : Nat.clog 2 L + 2 ≤ 2 ^ K :=
      (Nat.le_pow_clog (by decide) _).trans
        (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ 4))
    have hT1 : stage1Count L ℓ + 1 ≤ b ^ 5 * 2 ^ K := by
      have hℓ2 : ℓ ≤ 2 * b ^ 2 := by nlinarith [Nat.lt_succ_sqrt ℓ]
      rw [stage1Count_eq]
      refine (by nlinarith : ℓ * ℓ * (Nat.clog 2 L + 1) + 1 + 1 ≤
        (ℓ * ℓ + 2) * (Nat.clog 2 L + 2)).trans (Nat.mul_le_mul ?_ hKpow)
      nlinarith [Nat.mul_le_mul hℓ2 hℓ2, show b ^ 4 = b ^ 2 * b ^ 2 by ring,
        show b ^ 5 = b * b ^ 4 by ring, Nat.le_mul_self (b ^ 2), show 5 ≤ b by omega]
    have hr : stage1Bound L ℓ ≤ 6 * (stage1Count L ℓ + 1) ^ 2 := by
      rw [stage1Bound_eq]
      nlinarith [Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := stage1Count L ℓ + 1)).le]
    exact ((Nat.mul_le_mul_right D hr).trans_eq (by ring)).trans
      ((Nat.mul_le_mul (by nlinarith : 6 * D ≤ b ^ 2) (Nat.pow_le_pow_left hT1 2)).trans_eq
        (by ring))
  have hsqrt_b : 2048 * (s : ℝ) * (D : ℝ) * (K : ℝ) ≤ Real.sqrt (b : ℝ) :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast hb_ge)
  have hstep := Real.log_le_log (by have := eight_le_stage1Bound L ℓ; positivity)
    (by exact_mod_cast hrD_nat :
      ((stage1Bound L ℓ * D : ℕ) : ℝ) ≤ ((b : ℝ) ^ 6 * (2 : ℝ) ^ K) ^ 2)
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_pow] at hstep
  have hK_le : (K : ℝ) ≤ Real.sqrt (b : ℝ) := by
    nlinarith only [show (1 : ℝ) ≤ 2048 * (s : ℝ) * (D : ℝ) by cast_nlinarith only [hs, hD],
      hsqrt_b, Nat.cast_nonneg (α := ℝ) K]
  have hlog_le : Real.log ((stage1Bound L ℓ * D : ℕ) : ℝ) ≤ 26 * Real.sqrt (b : ℝ) := by
    cast_nlinarith only [hstep, real_log_le_two_sqrt (by positivity : (0 : ℝ) < b),
      Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2), hK_le, Nat.cast_nonneg (α := ℝ) K]
  rw [le_div_iff₀ (by positivity)]
  have hsd : 8192 * (s : ℝ) * (D : ℝ) ≤ Real.sqrt (b : ℝ) := by
    cast_nlinarith only [hK4, hsqrt_b, show (0 : ℝ) ≤ (s : ℝ) * (D : ℝ) by positivity]
  nlinarith only [mul_le_mul_of_nonneg_left hlog_le (by positivity : (0 : ℝ) ≤ D),
    Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ b), hsd, Real.sqrt_nonneg (b : ℝ)]

/-- **Selected-size explicit variant of [Moshkovitz2015], Lemma 4.9, with executable Stage 3
materialization bounds**: for `1 ≤ s`, `8 * s ≤ D`, and `ℓ ≥ explicitThreshold L D s`, the
three-stage explicit partition system at the selected universe size
`u = explicitSize (explicitParams L D s ℓ)` separates `ℓ` partitions and satisfies
`(ℓ : ℝ) / D ≤ Real.log u`, `(1 - 1 / s) * D * Real.log u ≤ ℓ`, and the Stage 3 materialization
dominance bounds `(r * D) ^ min r t ≤ u` and `stage3Size r D t ≤ u`. The arbitrary prescribed
universe-size extension of [Moshkovitz2015], Lemma 4.9 remains open. -/
theorem explicitPartitionSystem_asymptotic {L D s ℓ : ℕ} (hs : 1 ≤ s) (hD : 8 * s ≤ D)
    (hℓ : explicitThreshold L D s ≤ ℓ) :
    let p := explicitParams L D s ℓ
    let r := stage1Bound L ℓ
    (explicitPartitionSystem p (show 2 ≤ D by omega)).Separates ℓ ∧
    (ℓ : ℝ) / (D : ℝ) ≤ Real.log (explicitSize p) ∧
    (1 - 1 / (s : ℝ)) * (D : ℝ) * Real.log (explicitSize p) ≤ (ℓ : ℝ) ∧
    (r * D) ^ min r p.bucketCap ≤ explicitSize p ∧
    stage3Size r D p.bucketCap ≤ explicitSize p := by
  set p := explicitParams L D s ℓ
  set b := Nat.sqrt ℓ
  have hD2 : 2 ≤ D := by omega
  have hb_lin : 40000 * s * s ≤ b :=
    (Nat.le_mul_self _).trans (by simpa [sq] using explicitParams_sqrt_ge_c1 hℓ)
  have hb16 : 16 * s ≤ b := le_trans (by nlinarith [Nat.mul_le_mul hs hs]) hb_lin
  have hb_pos : 1 ≤ b := by omega
  have hbb : b * b ≤ ℓ := Nat.sqrt_le ℓ
  have hbt_eq : 8 * s * (b * p.bucketCap) =
      ((8 * s + 1) * ℓ) / (8 * s * b) * (8 * s * b) + 16 * s * b := by
    dsimp only [p, explicitParams]
    ring
  have hbt_ge : ℓ ≤ b * p.bucketCap := Nat.le_of_mul_le_mul_left (c := 8 * s)
    (by nlinarith [Nat.lt_div_mul_add (a := (8 * s + 1) * ℓ) (by positivity : 0 < 8 * s * b)])
    (by omega)
  have hℓ_r := (stage1Count_le_bound L ℓ).1.trans (stage1Count_le_bound L ℓ).2
  have hbt_nat : 8 * s * (b * p.bucketCap) ≤ (8 * s + 2) * ℓ := by
    nlinarith [Nat.div_mul_le_self ((8 * s + 1) * ℓ) (8 * s * b), Nat.mul_le_mul_right b hb16]
  have htr : p.bucketCap ≤ stage1Bound L ℓ :=
    (by nlinarith [Nat.mul_le_mul_left (8 * s) hb16] : p.bucketCap ≤ ℓ).trans hℓ_r
  have hsmall := explicitParams_log_rD_small hs (by omega) hℓ
  have hmain : (D : ℝ) * (((b * p.bucketCap : ℕ) : ℝ) / ((D - 1 : ℕ) : ℝ)) ≤
      (1 + 1 / (2 * (s : ℝ))) * (ℓ : ℝ) := by
    have hnat : 8 * s * D * (b * p.bucketCap) ≤ (8 * s + 4) * (D - 1) * ℓ := by
      nlinarith [Nat.mul_le_mul_left D hbt_nat, Nat.mul_le_mul_right ℓ
        (by nlinarith [show D ≤ (D - 1) + 1 by omega] : (8 * s + 2) * D ≤ (8 * s + 4) * (D - 1))]
    rw [mul_div_assoc', div_le_iff₀ (Nat.cast_pos.2 (by omega : 0 < D - 1))]
    field_simp
    cast_nlinarith only [hnat]
  have hov : (D : ℝ) * ((1 + 4 * (p.halfIndep : ℝ) + 3 * (b : ℝ)) *
      Real.log ((stage1Bound L ℓ * D : ℕ) : ℝ)) ≤ (ℓ : ℝ) / (2 * (s : ℝ)) := by
    have hcoef : 1 + 4 * (p.halfIndep : ℝ) + 3 * (b : ℝ) ≤ 6 * (b : ℝ) := by
      cast_nlinarith only [hb_pos, Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ b),
        Real.le_sqrt_of_sq_le (by cast_nlinarith only [hs, hb_lin] : (100 : ℝ) ^ 2 ≤ b),
        show (p.halfIndep : ℝ) ≤ 11 * Real.sqrt (b : ℝ) from explicitParams_m_bound hb_pos]
    rw [← mul_assoc, mul_comm (D : ℝ), mul_assoc]
    refine ((mul_le_mul_of_nonneg_left hsmall (by positivity)).trans
      (mul_le_mul_of_nonneg_right hcoef (by positivity))).trans ?_
    field_simp
    cast_nlinarith only [hs, hbb]
  have hDlog : (D : ℝ) * Real.log (explicitSize p) ≤ (1 + 1 / (s : ℝ)) * (ℓ : ℝ) :=
    ((mul_le_mul_of_nonneg_left (explicitPartitionSystem_log_upper (p := p) hD2 (hbb.trans hℓ_r))
      (by positivity : (0 : ℝ) ≤ D)).trans_eq (mul_add ..)).trans
      ((add_le_add hmain hov).trans_eq (by ring))
  exact ⟨explicitParams_separates hs hD2 hℓ,
    (div_le_div_of_nonneg_right (by exact_mod_cast hbt_ge) (by positivity)).trans
      (explicitPartitionSystem_log_lower (p := p) hD2 htr),
    by nlinarith [mul_le_mul_of_nonneg_left hDlog
        (sub_nonneg.2 (div_le_one_of_le₀ (by exact_mod_cast hs : (1 : ℝ) ≤ s) (by positivity))),
      sq_nonneg (1 / (s : ℝ)), Nat.cast_nonneg (α := ℝ) ℓ],
    stage3_tuples_le_explicitSize (p := p) hD2
      (hsmall.trans (div_le_self (by positivity) (by cast_linarith))),
    stage3Size_le_explicitSize (p := p) hb_pos⟩

end Cslib.PCP

end

/-! ### Boundary and non-vacuity checks -/

namespace Cslib.PCP

-- Non-vacuity check: `explicitParams` preserves `numPartitions`, `numParts`, and `target`.
private example :
    let p := explicitParams 10 32 4 100
    p.numPartitions = 10 ∧ p.numParts = 32 ∧ p.target = 100 ∧ 0 < explicitSize p :=
  ⟨rfl, rfl, rfl, explicitSize_pos (by decide)⟩

-- Non-vacuity check: `explicitPartitionSystem_asymptotic` instantiates at `L = 10, D = 16, s = 2`
-- (where `1 - 1 / s = 1 / 2 > 0`) and chains directly into the `SetSystem` anti-cover bridge.
private example :
    let L := 10
    let D := 16
    let s := 2
    let ℓ := explicitThreshold L D s
    let p := explicitParams L D s ℓ
    let r := stage1Bound L ℓ
    let P := explicitPartitionSystem p (by decide)
    P.Separates ℓ ∧
      (ℓ : ℝ) / (D : ℝ) ≤ Real.log (explicitSize p) ∧
      (1 - 1 / (s : ℝ)) * (D : ℝ) * Real.log (explicitSize p) ≤ (ℓ : ℝ) ∧
      (r * D) ^ min r p.bucketCap ≤ explicitSize p ∧
      stage3Size r D p.bucketCap ≤ explicitSize p ∧
      ∀ C : Finset (Fin P.toSetSystem.sets.length), P.toSetSystem.IsCover C → C.card ≤ ℓ →
        ∃ k₁ ∈ C, ∃ k₂ ∈ C,
          (k₁ : ℕ) / D = (k₂ : ℕ) / D ∧ (k₁ : ℕ) % D ≠ (k₂ : ℕ) % D := by
  obtain ⟨hsep, hlow, hup, hW, hu1⟩ :=
    explicitPartitionSystem_asymptotic (L := 10) (D := 16) (s := 2)
      (ℓ := explicitThreshold 10 16 2) (by decide) (by decide) le_rfl
  exact ⟨hsep, hlow, hup, hW, hu1, fun _ hcov hcard => by
    have h := HypergraphPartitionSystem.exists_same_partition_of_isCover_toSetSystem hsep hcov hcard
    simpa [explicitParams] using h⟩

end Cslib.PCP
