/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
module
-- upstream: candidate

public import CslibFrontier.Probability.IngletonConeFour.IMeasure
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stage 2 Greedy Peeling for Four-Variable Ingleton Polymatroids

This module implements Stage 2 of the constructive proof of `IngletonCone 4 ⊆ SubspaceRankCone 4`.
Starting from an `IMeas4` vector satisfying `Stage2Valid` (all singletons, pairs, triples, and
pairwise mutual informations nonnegative, with `q ≤ 0`), we greedily peel each of the 20 rays in
`stage2Rays` as far as `Stage2Valid` permits. At the resulting remainder `m'`, every ray in
`stage2Rays` is blocked by a vanishing coordinate (`Stage2RaysTight`); an exhaustive case split on
the number of vanishing triple atoms (`0`, `4`, `3`, `2`, `1`) forces `m'.q = 0`, landing in the
all-nonnegative atom cone (`IMeas4.AllNonneg`).

## Main definitions

- `Cslib.Probability.PMF.IngletonConeFour.stage2Coords`: the 17 nonnegative Stage 2 coordinates
  (`-q`, the 6 pair atoms, the 4 triple atoms, and the 6 pairwise mutual informations).
- `Cslib.Probability.PMF.IngletonConeFour.Stage2Valid`: Stage 2 invariant on `IMeas4`.

## Main results

- `Cslib.Probability.PMF.IngletonConeFour.stage2_peel_complete`: every `Stage2Valid` vector lies
  in `SubspaceRankCone 4`.

## Implementation notes

Each ray in `stage2Rays` satisfies `Stage2RaySpec` (zero singleton atoms, strictly positive slope
on `-q`, and nonnegative slope on all 17 Stage 2 coordinates), certified in one `decide` call via
`IMeas4Int.isStage2Ray`. Peeling the maximum admissible multiple `c = inf' supp (coord / coeff)`
monotonically decreases all 17 coordinates while driving at least one positively weighted
coordinate to zero; because coordinates never increase again in subsequent steps, all 20 rays stay
simultaneously tight (`Stage2RaysTight`) at the end of the sweep.

## References

- [HammerRomashchenkoShenVereshchagin2000] D. Hammer, A. Romashchenko, A. Shen, and
  N. Vereshchagin, *Inequalities for Shannon entropy and Kolmogorov complexity*, J. Comput. System
  Sci. 60(2):442–464, 2000 (not inspected directly; consulted via [Kinser2011], §1.2, p. 2).
- [Kinser2011] R. Kinser, *New inequalities for subspace arrangements*, J. Combin. Theory Ser. A
  118(1):152–161, 2011 (`arXiv:0905.1519v3`).
-/

public section

namespace Cslib.Probability.PMF.IngletonConeFour

/-! ### Stage 2 Coordinates and Greedy Peeling Engine -/

/-- The 17 linear functionals tracked during Stage 2:
`0 ↦ -q`, `1..6 ↦ p01..p23`, `7..10 ↦ t0..t3`, and `11..16 ↦ I(i; j)`. -/
@[expose] def stage2Coords (m : IMeas4) (k : Fin 17) : ℝ :=
  match k.val with
  | 0 => -m.q
  | 1 => m.p01 | 2 => m.p02 | 3 => m.p03 | 4 => m.p12 | 5 => m.p13 | 6 => m.p23
  | 7 => m.t0  | 8 => m.t1  | 9 => m.t2  | 10 => m.t3
  | 11 => m.p01 + m.t2 + m.t3 + m.q
  | 12 => m.p02 + m.t1 + m.t3 + m.q
  | 13 => m.p03 + m.t1 + m.t2 + m.q
  | 14 => m.p12 + m.t0 + m.t3 + m.q
  | 15 => m.p13 + m.t0 + m.t2 + m.q
  | _ => m.p23 + m.t0 + m.t1 + m.q

private def stage2Coeffs (a : IMeas4Int) (k : Fin 17) : ℤ :=
  match k.val with
  | 0 => -a.q
  | 1 => a.p01 | 2 => a.p02 | 3 => a.p03 | 4 => a.p12 | 5 => a.p13 | 6 => a.p23
  | 7 => a.t0  | 8 => a.t1  | 9 => a.t2  | 10 => a.t3
  | 11 => a.p01 + a.t2 + a.t3 + a.q
  | 12 => a.p02 + a.t1 + a.t3 + a.q
  | 13 => a.p03 + a.t1 + a.t2 + a.q
  | 14 => a.p12 + a.t0 + a.t3 + a.q
  | 15 => a.p13 + a.t0 + a.t2 + a.q
  | _ => a.p23 + a.t0 + a.t1 + a.q

private lemma stage2Coords_peelStep (m : IMeas4) (a : IMeas4Int) (c : ℝ) (k : Fin 17) :
    stage2Coords (peelStep m a.toR c) k = stage2Coords m k - c * (stage2Coeffs a k : ℝ) := by
  fin_cases k <;> dsimp [stage2Coords, stage2Coeffs, peelStep, IMeas4Int.toR] <;> push_cast <;> ring

/-- Stage 2 invariant: all four singleton atoms and all 17 Stage 2 coordinates are nonnegative. -/
structure Stage2Valid (m : IMeas4) : Prop where
  /-- Nonnegativity of singleton atom `s0`. -/
  s0 : 0 ≤ m.s0
  /-- Nonnegativity of singleton atom `s1`. -/
  s1 : 0 ≤ m.s1
  /-- Nonnegativity of singleton atom `s2`. -/
  s2 : 0 ≤ m.s2
  /-- Nonnegativity of singleton atom `s3`. -/
  s3 : 0 ≤ m.s3
  /-- Nonnegativity of all 17 Stage 2 coordinates. -/
  coords : ∀ k : Fin 17, 0 ≤ stage2Coords m k

/-- Specification of an admissible Stage 2 peeling ray: vanishing singleton atoms, strictly
positive coefficient on `-q`, and nonnegative coefficients on all 17 Stage 2 coordinates. -/
private structure Stage2RaySpec (a : IMeas4Int) : Prop where
  s0_eq_zero : a.s0 = 0
  s1_eq_zero : a.s1 = 0
  s2_eq_zero : a.s2 = 0
  s3_eq_zero : a.s3 = 0
  coeff0_pos : 0 < stage2Coeffs a 0
  coeff_nonneg : ∀ k : Fin 17, 0 ≤ stage2Coeffs a k

private def IMeas4Int.isStage2Ray (a : IMeas4Int) : Bool :=
  a.s0 == 0 && a.s1 == 0 && a.s2 == 0 && a.s3 == 0 &&
  decide (0 < stage2Coeffs a 0) && (List.finRange 17).all (fun k => decide (0 ≤ stage2Coeffs a k))

private lemma IMeas4Int.isStage2Ray_spec {a : IMeas4Int} (h : a.isStage2Ray = true) :
    Stage2RaySpec a := by
  simp only [IMeas4Int.isStage2Ray, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true, List.mem_finRange, forall_true_left] at h
  obtain ⟨⟨⟨⟨⟨hs0, hs1⟩, hs2⟩, hs3⟩, h0⟩, hnn⟩ := h
  exact ⟨hs0, hs1, hs2, hs3, h0, hnn⟩

/-- Every ray in `rs` is blocked at `m` by some vanishing Stage 2 coordinate with strictly positive
ray coefficient. -/
private structure Stage2RaysTight (m : IMeas4) (rs : List IMeas4Int) : Prop where
  tight : ∀ a ∈ rs, ∃ k : Fin 17, 0 < stage2Coeffs a k ∧ stage2Coords m k = 0

/-- Output invariant of greedily peeling a list `rs` of Stage 2 rays from `m` to `m'`. -/
private structure Stage2PeelReduction (m m' : IMeas4) (rs : List IMeas4Int) : Prop where
  valid : Stage2Valid m'
  coord_le : ∀ k : Fin 17, stage2Coords m' k ≤ stage2Coords m k
  rays_tight : Stage2RaysTight m' rs
  mem_of_mem : m'.toVec ∈ SubspaceRankCone 4 → m.toVec ∈ SubspaceRankCone 4

private lemma stage2_greedy_step {m : IMeas4} (hm : Stage2Valid m) {a : IMeas4Int}
    (hr : a.toR.toVec ∈ SubspaceRankCone 4) (hspec : Stage2RaySpec a) :
    ∃ m' : IMeas4, Stage2PeelReduction m m' [a] := by
  -- Choose the maximum admissible peeling weight `c` over coordinates where `a` has positive slope.
  let supp : Finset (Fin 17) := Finset.univ.filter fun k => 0 < stage2Coeffs a k
  have hne : supp.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hspec.coeff0_pos⟩⟩
  let f : Fin 17 → ℝ := fun k => stage2Coords m k / (stage2Coeffs a k : ℝ)
  let c : ℝ := supp.inf' hne f
  have hc : 0 ≤ c := (Finset.le_inf'_iff _ _).mpr fun k hk =>
    div_nonneg (hm.coords k) (by exact_mod_cast (Finset.mem_filter.mp hk).2.le)
  -- Verify `Stage2Valid`, coordinate monotonicity, tightness on `a`, and cone closure.
  refine ⟨peelStep m a.toR c, ?_⟩
  refine
    { valid :=
        { s0 := by simp [peelStep, IMeas4Int.toR, hspec.s0_eq_zero, hm.s0]
          s1 := by simp [peelStep, IMeas4Int.toR, hspec.s1_eq_zero, hm.s1]
          s2 := by simp [peelStep, IMeas4Int.toR, hspec.s2_eq_zero, hm.s2]
          s3 := by simp [peelStep, IMeas4Int.toR, hspec.s3_eq_zero, hm.s3]
          coords := fun k => by
            rw [stage2Coords_peelStep]
            rcases eq_or_lt_of_le (hspec.coeff_nonneg k) with hk0 | hkpos
            · rw [← hk0]
              simp [hm.coords k]
            · have hle : c ≤ f k :=
                Finset.inf'_le f (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkpos⟩)
              exact sub_nonneg.mpr ((le_div_iff₀ (by exact_mod_cast hkpos)).mp hle) }
      coord_le := fun k => by
        rw [stage2Coords_peelStep]
        exact sub_le_self _ (mul_nonneg hc (by exact_mod_cast hspec.coeff_nonneg k))
      rays_tight := ⟨fun b hb => by
        rw [List.mem_singleton.mp hb]
        obtain ⟨k, hk, hck⟩ := Finset.exists_mem_eq_inf' hne f
        have hkpos : 0 < stage2Coeffs a k := (Finset.mem_filter.mp hk).2
        refine ⟨k, hkpos, ?_⟩
        rw [stage2Coords_peelStep]
        dsimp only [c]
        rw [hck, div_mul_cancel₀ _ (by exact_mod_cast hkpos.ne'), sub_self]⟩
      mem_of_mem := peelStep_mem hc hr }

private lemma stage2_peel_list (rs : List IMeas4Int)
    (hmem : ∀ a ∈ rs, a.toR.toVec ∈ SubspaceRankCone 4)
    (hspec : ∀ a ∈ rs, Stage2RaySpec a)
    {m : IMeas4} (hm : Stage2Valid m) :
    ∃ m' : IMeas4, Stage2PeelReduction m m' rs := by
  induction rs generalizing m with
  | nil =>
      exact ⟨m, hm, fun _ => le_rfl, ⟨fun _ h => (List.not_mem_nil h).elim⟩, id⟩
  | cons a rest ih =>
      obtain ⟨m1, hred1⟩ := stage2_greedy_step hm
        (hmem a (by simp)) (hspec a (by simp))
      obtain ⟨k0, hk0, hzk0⟩ := hred1.rays_tight.tight a (by simp)
      obtain ⟨m', hred'⟩ := ih
        (fun b hb => hmem b (by simp [hb])) (fun b hb => hspec b (by simp [hb])) hred1.valid
      refine ⟨m', hred'.valid, fun k => (hred'.coord_le k).trans (hred1.coord_le k),
        ⟨fun b hb => ?_⟩, fun h => hred1.mem_of_mem (hred'.mem_of_mem h)⟩
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact ⟨k0, hk0, le_antisymm ((hred'.coord_le k0).trans_eq hzk0) (hred'.valid.coords k0)⟩
      · exact hred'.rays_tight.tight b hb'

/-! ### Indexed Ray-Zero Consequences and Sign-Pattern Contradiction -/

private def triIdx : Fin 4 → Fin 17
  | 0 => 7 | 1 => 8 | 2 => 9 | 3 => 10

private def pairIdx (i j : Fin 4) : Fin 17 :=
  match fin4Mask {i, j} with
  | 3 => 1 | 5 => 2 | 9 => 3 | 6 => 4 | 10 => 5 | _ => 6

private def ingIdx (i j : Fin 4) : Fin 17 :=
  match fin4Mask {i, j} with
  | 3 => 11 | 5 => 12 | 9 => 13 | 6 => 14 | 10 => 15 | _ => 16

private def planeRay : Fin 4 → IMeas4Int
  | 0 => iuPlane0 | 1 => iuPlane1 | 2 => iuPlane2 | 3 => iuPlane3

private def starRay : Fin 4 → IMeas4Int
  | 0 => iuStar0 | 1 => iuStar1 | 2 => iuStar2 | 3 => iuStar3

private def spanRay : Fin 4 → IMeas4Int
  | 0 => iuSpan0 | 1 => iuSpan1 | 2 => iuSpan2 | 3 => iuSpan3

private def dupRay (i j : Fin 4) : IMeas4Int :=
  match fin4Mask {i, j} with
  | 3 => iuDup01 | 5 => iuDup02 | 9 => iuDup03
  | 6 => iuDup12 | 10 => iuDup13 | _ => iuDup23

private lemma stage2Coords_triIdx (m : IMeas4) (i : Fin 4) :
    stage2Coords m (triIdx i) = m.tAt i := by
  fin_cases i <;> rfl

private lemma stage2Coords_pairIdx (m : IMeas4) {i j : Fin 4} (hij : i ≠ j) :
    stage2Coords m (pairIdx i j) = m.pAt i j := by
  fin_cases i <;> fin_cases j <;>
    simp_all [pairIdx, stage2Coords, IMeas4.pAt, IMeas4.toAtom, fin4Mask]

private lemma stage2Coords_ingIdx (m : IMeas4) {a b c d : Fin 4} (h : Quad4 a b c d) :
    stage2Coords m (ingIdx a b) = m.pAt a b + m.tAt c + m.tAt d + m.q := by
  wlog hab : a < b generalizing a b
  · rw [ingIdx, Finset.pair_comm, m.pAt_symm]
    exact this h.swapAB (lt_of_le_of_ne (not_lt.mp hab) h.ab.symm)
  wlog hcd : c < d generalizing c d
  · rw [add_right_comm (m.pAt a b) (m.tAt c) (m.tAt d)]
    exact this h.swapCD (lt_of_le_of_ne (not_lt.mp hcd) h.cd.symm)
  fin_cases a <;> fin_cases b <;> (try exact absurd hab (by decide)) <;>
    fin_cases c <;> fin_cases d <;> (try exact absurd hcd (by decide)) <;>
    (try exact absurd h (by decide)) <;>
    simp [ingIdx, stage2Coords, IMeas4.pAt, IMeas4.tAt, IMeas4.toAtom, fin4Mask]

private lemma stage2_i_le {m : IMeas4} (hv : Stage2Valid m) {a b c d : Fin 4} (h : Quad4 a b c d) :
    -m.q ≤ m.pAt a b + m.tAt c + m.tAt d := by
  have h0 := hv.coords (ingIdx a b)
  rw [stage2Coords_ingIdx m h] at h0
  linarith

private lemma fin4_bool_cases (f : Fin 4 → Bool) :
    (∀ i, f i = false) ∨ (∀ i, f i = true) ∨
    (∃ a b c d : Fin 4, Quad4 a b c d ∧
      f a = false ∧ f b = true ∧ f c = true ∧ f d = true) ∨
    (∃ a b c d : Fin 4, Quad4 a b c d ∧
      f a = true ∧ f b = true ∧ f c = false ∧ f d = false) ∨
    (∃ a b c d : Fin 4, Quad4 a b c d ∧
      f a = true ∧ f b = false ∧ f c = false ∧ f d = false) := by
  revert f
  decide

private lemma stage2_plane_zero {m : IMeas4} (hD : 0 < -m.q) (hz : Stage2RaysTight m stage2Rays)
    (i : Fin 4) (ht : 0 < m.tAt i) : ∃ j : Fin 4, j ≠ i ∧ m.pAt i j = 0 := by
  obtain ⟨k, hk, hzk⟩ := hz.tight (planeRay i) (by fin_cases i <;> simp [planeRay, stage2Rays])
  have hcases := (by decide : ∀ x k, 0 < stage2Coeffs (planeRay x) k →
    k = 0 ∨ k = triIdx x ∨ ∃ j : Fin 4, j ≠ x ∧ k = pairIdx x j) i k hk
  rcases hcases with rfl | rfl | ⟨j, hji, rfl⟩
  · exact absurd hzk hD.ne'
  · exact absurd (by rwa [stage2Coords_triIdx] at hzk) ht.ne'
  · exact ⟨j, hji, by rwa [stage2Coords_pairIdx m hji.symm] at hzk⟩

private lemma stage2_star_zero {m : IMeas4} (hD : 0 < -m.q) (hz : Stage2RaysTight m stage2Rays)
    (i : Fin 4) (ht : ∀ j ≠ i, 0 < m.tAt j) :
    ∃ u v : Fin 4, u ≠ i ∧ v ≠ i ∧ u ≠ v ∧ m.pAt u v = 0 := by
  obtain ⟨k, hk, hzk⟩ := hz.tight (starRay i) (by fin_cases i <;> simp [starRay, stage2Rays])
  have hcases := (by decide : ∀ x k, 0 < stage2Coeffs (starRay x) k →
    k = 0 ∨ (∃ j : Fin 4, j ≠ x ∧ k = triIdx j) ∨
      ∃ u v : Fin 4, u ≠ x ∧ v ≠ x ∧ u ≠ v ∧ k = pairIdx u v) i k hk
  rcases hcases with rfl | ⟨j, hji, rfl⟩ | ⟨u, v, hui, hvi, huv, rfl⟩
  · exact absurd hzk hD.ne'
  · exact absurd (by rwa [stage2Coords_triIdx] at hzk) (ht j hji).ne'
  · exact ⟨u, v, hui, hvi, huv, by rwa [stage2Coords_pairIdx m huv] at hzk⟩

private lemma stage2_dup_zero {m : IMeas4} (hD : 0 < -m.q) (hz : Stage2RaysTight m stage2Rays)
    {a b c d : Fin 4} (h : Quad4 a b c d) (hc : 0 < m.tAt c) (hd : 0 < m.tAt d) :
    m.pAt c d = 0 ∨ m.pAt a b + m.tAt c + m.tAt d = -m.q := by
  have hmem : dupRay a b ∈ stage2Rays := by
    fin_cases a <;> fin_cases b <;> simp [dupRay, fin4Mask, stage2Rays]
  obtain ⟨k, hk, hzk⟩ := hz.tight (dupRay a b) hmem
  have hcases := (by decide : ∀ a b c d : Fin 4, Quad4 a b c d →
    ∀ k, 0 < stage2Coeffs (dupRay a b) k →
      k = 0 ∨ k = pairIdx c d ∨ k = triIdx c ∨ k = triIdx d ∨ k = ingIdx a b) a b c d h k hk
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · exact absurd hzk hD.ne'
  · exact Or.inl (by rwa [stage2Coords_pairIdx m h.cd] at hzk)
  · exact absurd (by rwa [stage2Coords_triIdx] at hzk) hc.ne'
  · exact absurd (by rwa [stage2Coords_triIdx] at hzk) hd.ne'
  · right
    rw [stage2Coords_ingIdx m h] at hzk
    linarith

private lemma stage2_span_zero {m : IMeas4} (hD : 0 < -m.q) (hz : Stage2RaysTight m stage2Rays)
    (a : Fin 4) (ht : ∀ j ≠ a, 0 < m.tAt j) :
    ∃ x y z : Fin 4, Quad4 a x y z ∧ m.pAt a x + m.tAt y + m.tAt z = -m.q := by
  obtain ⟨k, hk, hzk⟩ := hz.tight (spanRay a) (by fin_cases a <;> simp [spanRay, stage2Rays])
  have hcases := (by decide : ∀ x k, 0 < stage2Coeffs (spanRay x) k →
    k = 0 ∨ (∃ j : Fin 4, j ≠ x ∧ k = triIdx j) ∨
      ∃ u y z : Fin 4, Quad4 x u y z ∧ k = ingIdx x u) a k hk
  rcases hcases with rfl | ⟨j, hja, rfl⟩ | ⟨x, y, z, hq, rfl⟩
  · exact absurd hzk hD.ne'
  · exact absurd (by rwa [stage2Coords_triIdx] at hzk) (ht j hja).ne'
  · refine ⟨x, y, z, hq, ?_⟩
    rw [stage2Coords_ingIdx m hq] at hzk
    linarith

/-- Symmetric helper for the 1-zero triple case: when `t_a = 0`, all other triples are positive,
and `-m.q ≤ t_w`, tightness of `dupRay a u` forces `-m.q ≤ t_u`. -/
private lemma stage2_neg_q_le_tri_of_dup {m : IMeas4} (hv : Stage2Valid m) (hD : 0 < -m.q)
    (hz : Stage2RaysTight m stage2Rays) {a u v w : Fin 4} (hq : Quad4 a u v w)
    (ha : m.tAt a = 0) (hpos : ∀ x ≠ a, 0 < m.tAt x) (htw : -m.q ≤ m.tAt w) :
    -m.q ≤ m.tAt u := by
  have hpau : 0 ≤ m.pAt a u := stage2Coords_pairIdx m hq.ab ▸ hv.coords (pairIdx a u)
  rcases stage2_dup_zero hD hz hq (hpos v hq.ac.symm) (hpos w hq.ad.symm) with hpvw | hsum
  · linarith [stage2_i_le hv hq.swapPairs]
  · linarith [hpos v hq.ac.symm]

private lemma stage2_contradiction_of_rays {m : IMeas4} (hv : Stage2Valid m) (hD : 0 < -m.q)
    (hz : Stage2RaysTight m stage2Rays) : False := by
  have hp_nn {i j : Fin 4} (hij : i ≠ j) : 0 ≤ m.pAt i j :=
    stage2Coords_pairIdx m hij ▸ hv.coords (pairIdx i j)
  have ht_pos {i : Fin 4} (h : decide (m.tAt i = 0) = false) : 0 < m.tAt i :=
    lt_of_le_of_ne (stage2Coords_triIdx m i ▸ hv.coords (triIdx i)) (Ne.symm (of_decide_eq_false h))
  have ht_zero {i : Fin 4} (h : decide (m.tAt i = 0) = true) : m.tAt i = 0 := of_decide_eq_true h
  -- Split by the number of vanishing triple atoms (`0`, `4`, `3`, `2`, or `1`).
  rcases fin4_bool_cases (fun i => decide (m.tAt i = 0)) with h0 | h4 |
      ⟨a, b, c, d, hq, ha, hb, hc, hd⟩ | ⟨a, b, c, d, hq, ha, hb, hc, hd⟩ |
      ⟨a, b, c, d, hq, ha, hb, hc, hd⟩
  · -- Case 0 zeros: ruled out by `iuU24`.
    obtain ⟨k, hk, hzk⟩ := hz.tight iuU24 (by simp [stage2Rays])
    rcases (by decide : ∀ k, 0 < stage2Coeffs iuU24 k → k = 0 ∨ ∃ i, k = triIdx i) k hk with
      rfl | ⟨i, rfl⟩
    · exact hD.ne' hzk
    · exact (ht_pos (h0 i)).ne' (stage2Coords_triIdx m i ▸ hzk)
  · -- Case 4 zeros: ruled out by `iuQuad5`.
    obtain ⟨k, hk, hzk⟩ := hz.tight iuQuad5 (by simp [stage2Rays])
    rcases (by decide : ∀ k, 0 < stage2Coeffs iuQuad5 k →
        k = 0 ∨ ∃ i j, i ≠ j ∧ k = pairIdx i j) k hk with rfl | ⟨i, j, hij, rfl⟩
    · exact hD.ne' hzk
    · obtain ⟨u, v, hquv⟩ := Quad4.exists_of_ne hij
      linarith [stage2_i_le hv hquv, stage2Coords_pairIdx m hij ▸ hzk,
        ht_zero (h4 u), ht_zero (h4 v)]
  · -- Case 3 zeros (`t_a > 0`, others `0`): ruled out by `planeRay a`.
    obtain ⟨j, hja, hp⟩ := stage2_plane_zero hD hz a (ht_pos ha)
    obtain ⟨u, v, hquv⟩ := Quad4.exists_of_ne hja.symm
    have hzero_ne (x : Fin 4) (hx : x ≠ a) : m.tAt x = 0 := by
      rcases hq.mem_of_ne hx with rfl | rfl | rfl <;> exact ht_zero ‹_›
    linarith [stage2_i_le hv hquv, hzero_ne u hquv.ac.symm, hzero_ne v hquv.ad.symm]
  · -- Case 2 zeros (`t_a = t_b = 0`, `t_c, t_d > 0`): ruled out by `planeRay` and `dupRay`.
    have hbound {x y : Fin 4} (hxy : Quad4 a b x y) (htx : 0 < m.tAt x) : -m.q ≤ m.tAt y := by
      obtain ⟨j, hjx, hp⟩ := stage2_plane_zero hD hz x htx
      rcases hxy.swapPairs.mem_of_ne hjx with rfl | rfl | rfl
      · linarith [stage2_i_le hv hxy.swapPairs, ht_zero ha, ht_zero hb]
      · linarith [stage2_i_le hv hxy.swapPairs.swapBC, ht_zero hb]
      · linarith [stage2_i_le hv hxy.swapPairs.swapCD.swapBC, ht_zero ha]
    rcases stage2_dup_zero hD hz hq (ht_pos hc) (ht_pos hd) with hpcd | hsum
    · linarith [stage2_i_le hv hq.swapPairs, ht_zero ha, ht_zero hb]
    · linarith [hp_nn hq.ab, hbound hq (ht_pos hc), hbound hq.swapCD (ht_pos hd)]
  · -- Case 1 zero (`t_a = 0`, others `> 0`): ruled out by `starRay`, `dupRay`, and `spanRay`.
    have hpos (x : Fin 4) (hx : x ≠ a) : 0 < m.tAt x := by
      rcases hq.mem_of_ne hx with rfl | rfl | rfl <;> exact ht_pos ‹_›
    obtain ⟨u, v, hua, hva, huv, hpuv⟩ := stage2_star_zero hD hz a hpos
    obtain ⟨w, hqw⟩ := Quad4.exists_fourth hua.symm hva.symm huv
    have htw : -m.q ≤ m.tAt w := by
      linarith [stage2_i_le hv hqw.swapCD.swapBC.swapPairs, ht_zero ha]
    have htu := stage2_neg_q_le_tri_of_dup hv hD hz hqw (ht_zero ha) hpos htw
    have htv := stage2_neg_q_le_tri_of_dup hv hD hz hqw.swapBC (ht_zero ha) hpos htw
    have hge (t : Fin 4) (ht : t ≠ a) : -m.q ≤ m.tAt t := by
      rcases hqw.mem_of_ne ht with rfl | rfl | rfl <;> assumption
    obtain ⟨x, y, z, hqxyz, hsum⟩ := stage2_span_zero hD hz a hpos
    linarith [hp_nn hqxyz.ab, hge y hqxyz.ac.symm, hge z hqxyz.ad.symm]

/-- Every `Stage2Valid` four-variable $I$-measure vector belongs to `SubspaceRankCone 4`. -/
theorem stage2_peel_complete {m : IMeas4} (hv : Stage2Valid m) :
    m.toVec ∈ SubspaceRankCone 4 := by
  have hspec : ∀ a ∈ stage2Rays, Stage2RaySpec a := fun a ha =>
    IMeas4Int.isStage2Ray_spec (List.all_eq_true.mp (by decide) a ha)
  obtain ⟨m', hv', _, htight, hmem⟩ := stage2_peel_list stage2Rays stage2Rays_mem hspec hv
  -- Exhausting all 20 rays forces `m'.q = 0`, leaving an all-nonnegative atom vector.
  have hq0 : m'.q = 0 := by_contra fun hne =>
    stage2_contradiction_of_rays hv'
      (neg_pos.mpr (lt_of_le_of_ne (neg_nonneg.mp (hv'.coords 0)) hne)) htight
  exact hmem (IMeas4.toVec_mem_of_allNonneg ⟨hv'.s0, hv'.s1, hv'.s2, hv'.s3,
    hv'.coords 1, hv'.coords 2, hv'.coords 3, hv'.coords 4, hv'.coords 5, hv'.coords 6,
    hv'.coords 7, hv'.coords 8, hv'.coords 9, hv'.coords 10, hq0.ge⟩)

end Cslib.Probability.PMF.IngletonConeFour
