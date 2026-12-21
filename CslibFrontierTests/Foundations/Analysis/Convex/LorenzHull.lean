/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Analysis.Convex.LorenzHull

/-! # Concrete witnesses for probability Lorenz hulls, products, and score-regularity descent -/

namespace CslibFrontierTests.LorenzHull

open Cslib.Probability Cslib.Analysis.Convex.LorenzHull
open scoped BigOperators Pointwise Cslib.Analysis.Convex.LorenzHull

/-- Product distribution Lorenz hull identity `hull_distLorenzPolygon_prod` and central symmetry on
biased coins `P = (1/4, 3/4)` and `Q = (3/4, 1/4)`: the product coin achieves `(1/16, 9/16)` and
its reflection `(15/16, 7/16)` inside the binary Lorenz product hull. -/
example :
    let coinP : FinDist ℝ Bool :=
      { pmf := fun b => if b then 1 / 4 else 3 / 4
        nonneg := fun b => by cases b <;> norm_num
        sum_eq_one := by rw [Fintype.sum_bool]; norm_num }
    let coinQ : FinDist ℝ Bool :=
      { pmf := fun b => if b then 3 / 4 else 1 / 4
        nonneg := fun b => by cases b <;> norm_num
        sum_eq_one := by rw [Fintype.sum_bool]; norm_num }
    (distLorenzPolygon (coinP.prod coinP) (coinQ.prod coinQ)).hull =
      (lorenzProd (distLorenzPolygon coinP coinQ) (distLorenzPolygon coinP coinQ)).hull ∧
    ((1 / 16 : ℝ), (9 / 16 : ℝ)) ∈
      (lorenzProd (distLorenzPolygon coinP coinQ) (distLorenzPolygon coinP coinQ)).hull ∧
    ((15 / 16 : ℝ), (7 / 16 : ℝ)) ∈
      (lorenzProd (distLorenzPolygon coinP coinQ) (distLorenzPolygon coinP coinQ)).hull := by
  intro coinP coinQ
  have hprod := hull_distLorenzPolygon_prod coinP coinQ coinP coinQ
  have hmem : ((1 / 16 : ℝ), (9 / 16 : ℝ)) ∈
      (distLorenzPolygon (coinP.prod coinP) (coinQ.prod coinQ)).hull := by
    have hpair := probBool_pair_mem_distLorenzPolygon (coinP.prod coinP) (coinQ.prod coinQ)
      (fun ab : Bool × Bool => ab.1 && ab.2)
    have hP : (coinP.prod coinP).probBool (fun ab : Bool × Bool => ab.1 && ab.2) = 1 / 16 := by
      simp only [FinDist.probBool, FinDist.prod_pmf, Fintype.sum_prod_type, Fintype.sum_bool,
        coinP, Bool.true_and, Bool.false_and, ↓reduceIte, Bool.false_eq_true]
      norm_num
    have hQ : (coinQ.prod coinQ).probBool (fun ab : Bool × Bool => ab.1 && ab.2) = 9 / 16 := by
      simp only [FinDist.probBool, FinDist.prod_pmf, Fintype.sum_prod_type, Fintype.sum_bool,
        coinQ, Bool.true_and, Bool.false_and, ↓reduceIte, Bool.false_eq_true]
      norm_num
    rwa [hP, hQ] at hpair
  have hmem' : ((1 / 16 : ℝ), (9 / 16 : ℝ)) ∈
      (lorenzProd (distLorenzPolygon coinP coinQ) (distLorenzPolygon coinP coinQ)).hull :=
    hprod ▸ hmem
  have hsymm : ((15 / 16 : ℝ), (7 / 16 : ℝ)) ∈
      (lorenzProd (distLorenzPolygon coinP coinQ) (distLorenzPolygon coinP coinQ)).hull := by
    have h1 := (lorenzProd (distLorenzPolygon coinP coinQ)
      (distLorenzPolygon coinP coinQ)).mem_hull_symm_iff ((1 / 16 : ℝ), (9 / 16 : ℝ))
    have h2 := h1.mp hmem'
    have heq : (1 - (1 / 16 : ℝ), 1 - (9 / 16 : ℝ)) = ((15 / 16 : ℝ), (7 / 16 : ℝ)) := by
      ext <;> norm_num
    rwa [heq] at h2
  exact ⟨hprod, hmem', hsymm⟩

/-- Lemma 2 (`mem_lorenzProd_of_factorization`) non-vacuous witness: factoring through the symmetric
polygon `[(3/4, 1/4), (1/4, 3/4)]` on biased coins `P, Q` yields the asymmetric pair `(7/16, 15/16)`
inside the Lorenz product. -/
example :
    let coinP : FinDist ℝ Bool :=
      { pmf := fun b => if b then 1 / 4 else 3 / 4
        nonneg := fun b => by cases b <;> norm_num
        sum_eq_one := by rw [Fintype.sum_bool]; norm_num }
    let coinQ : FinDist ℝ Bool :=
      { pmf := fun b => if b then 3 / 4 else 1 / 4
        nonneg := fun b => by cases b <;> norm_num
        sum_eq_one := by rw [Fintype.sum_bool]; norm_num }
    let coinPoly : LorenzPolygon :=
      { gens := [(3 / 4, 1 / 4), (1 / 4, 3 / 4)]
        nonneg := fun v hv => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl <;> constructor <;> norm_num
        sum_eq := by
          ext <;> simp only [List.sum_cons, List.sum_nil, Prod.fst_add, Prod.snd_add,
            Prod.fst_zero, Prod.snd_zero] <;> norm_num }
    ((7 / 16 : ℝ), (15 / 16 : ℝ)) ∈
      (lorenzProd (distLorenzPolygon coinP coinQ) coinPoly).hull := by
  intro coinP coinQ coinPoly
  let lam : Fin coinPoly.gens.length → Bool → ℝ := fun j b =>
    if j.val = 0 then (if b then 1 else 0) else 1
  have hlam : ∀ j b, 0 ≤ lam j b ∧ lam j b ≤ 1 := fun j b => by
    dsimp only [lam]; split_ifs <;> constructor <;> norm_num
  have hmem : ∀ j : Fin coinPoly.gens.length,
      (coinP.expect (fun x => lam j x), coinQ.expect (fun x => lam j x)) ∈
        (distLorenzPolygon coinP coinQ).hull := fun j =>
    expect_pair_mem_distLorenzPolygon coinP coinQ (hlam j)
  have hfac := mem_lorenzProd_of_factorization (distLorenzPolygon coinP coinQ) coinPoly
    coinP coinQ id lam hmem
  simp only [id_eq] at hfac
  have hfst : coinP.expect (fun x => (∑ j : Fin coinPoly.gens.length,
      lam j x • coinPoly.gens[j]).1) = 7 / 16 := by
    rw [FinDist.expect, Fintype.sum_bool]
    change coinP.pmf true * (∑ j : Fin 2, lam j true • coinPoly.gens[j]).1 +
      coinP.pmf false * (∑ j : Fin 2, lam j false • coinPoly.gens[j]).1 = 7 / 16
    simp only [Fin.sum_univ_two, Prod.fst_add, Prod.smul_fst, smul_eq_mul, coinP, coinPoly, lam]
    norm_num
  have hsnd : coinQ.expect (fun x => (∑ j : Fin coinPoly.gens.length,
      lam j x • coinPoly.gens[j]).2) = 15 / 16 := by
    rw [FinDist.expect, Fintype.sum_bool]
    change coinQ.pmf true * (∑ j : Fin 2, lam j true • coinPoly.gens[j]).2 +
      coinQ.pmf false * (∑ j : Fin 2, lam j false • coinPoly.gens[j]).2 = 15 / 16
    simp only [Fin.sum_univ_two, Prod.snd_add, Prod.smul_snd, smul_eq_mul, coinQ, coinPoly, lam]
    norm_num
  rwa [hfst, hsnd] at hfac

/-- Lemma 3 (`exists_inscribed_lorenzPolygon`) non-vacuous compression witness at `δ = 1 / 2 < 1`:
a 6-generator polygon with distinct slopes admits an inscribed sub-polygon with at most `5 < 6`
generators whose Euclidean distance from every point of the polygon (including `(1/4, 0)`) is at
most `1 / 2`. -/
example :
    let sixGenPoly : LorenzPolygon :=
      { gens := [(1 / 4, 0), (1 / 4, 1 / 12), (1 / 6, 1 / 12), (1 / 6, 1 / 6), (1 / 6, 1 / 3),
          (0, 1 / 3)]
        nonneg := fun v hv => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> constructor <;> norm_num
        sum_eq := by
          ext <;> simp only [List.sum_cons, List.sum_nil, Prod.fst_add, Prod.snd_add,
            Prod.fst_zero, Prod.snd_zero] <;> norm_num }
    ∃ L' : LorenzPolygon,
      L'.hull ⊆ sixGenPoly.hull ∧
      L'.gens.length ≤ 5 ∧
      L'.gens.length < sixGenPoly.gens.length ∧
      (∀ r ∈ sixGenPoly.hull, ∃ r' ∈ L'.hull, euclidDist r r' ≤ 1 / 2) ∧
      ∃ r' ∈ L'.hull, euclidDist (1 / 4, 0) r' ≤ 1 / 2 := by
  intro sixGenPoly
  obtain ⟨L', hsub, hlen, hdist⟩ :=
    exists_inscribed_lorenzPolygon sixGenPoly (by norm_num : (0 : ℝ) < 1 / 2)
  have hceil : ⌈2 / (1 / 2 : ℝ)⌉₊ = 4 := by
    have h4 : (2 : ℝ) / (1 / 2 : ℝ) = (4 : ℕ) := by norm_num
    rw [h4, Nat.ceil_natCast]
  have hpt : ((1 / 4 : ℝ), (0 : ℝ)) ∈ sixGenPoly.hull := by
    refine ⟨fun i => if i.val = 0 then 1 else 0,
      fun i => by dsimp only; split_ifs <;> constructor <;> norm_num, ?_⟩
    change ((1 / 4 : ℝ), (0 : ℝ)) =
      ∑ i : Fin 6, (if i.val = 0 then (1 : ℝ) else 0) • sixGenPoly.gens[i]
    ext <;> simp only [Fin.sum_univ_six, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, sixGenPoly] <;> norm_num
  have hsix : sixGenPoly.gens.length = 6 := rfl
  exact ⟨L', hsub, by omega, by omega, hdist, hdist _ hpt⟩

/-- Lemma 4A (`exists_smallInt_halfplane_on_grid`) non-vacuous witness at `m = 4`:
a fractional affine half-plane on `{0, …, 4}²` is realized exactly by integers of magnitude at most
`96 = 6 * 4 ^ 2`, separating `(4, 0)` (positive) from `(0, 4)` (negative). -/
example :
    ∃ A B C : ℤ,
      |A| ≤ 96 ∧ |B| ≤ 96 ∧ |C| ≤ 96 ∧
      (∀ k ℓ : Fin 5,
        0 ≤ (3 / 7 : ℝ) * (k.val : ℝ) + (-5 / 11 : ℝ) * (ℓ.val : ℝ) + (2 / 13 : ℝ) ↔
          0 ≤ A * (k.val : ℤ) + B * (ℓ.val : ℤ) + C) ∧
      0 ≤ A * 4 + B * 0 + C ∧
      A * 0 + B * 4 + C < 0 := by
  obtain ⟨A, B, C, hA, hB, hC, hiff⟩ :=
    exists_smallInt_halfplane_on_grid (by omega : 1 ≤ 4) (3 / 7 : ℝ) (-5 / 11 : ℝ) (2 / 13 : ℝ)
  have hpos : 0 ≤ A * 4 + B * 0 + C := by
    have := (hiff ⟨4, by omega⟩ ⟨0, by omega⟩).mp (by norm_num)
    simpa only [Nat.cast_ofNat, Nat.cast_zero] using this
  have hneg : A * 0 + B * 4 + C < 0 := by
    by_contra hge
    have hge' : 0 ≤ A * ((0 : ℕ) : ℤ) + B * ((4 : ℕ) : ℤ) + C := by
      simpa only [Nat.cast_zero, Nat.cast_ofNat] using not_lt.mp hge
    have := (hiff ⟨0, by omega⟩ ⟨4, by omega⟩).mpr hge'
    norm_num at this
  exact ⟨A, B, C, by omega, by omega, by omega, hiff, hpos, hneg⟩

/-- Lemma 4B (`exists_piecewiseAffine_lorenzProj`) non-vacuous witness on both a non-degenerate
polygon (`[(1, 0), (0, 1)]`, `≤ 12` regions) and the degenerate diagonal segment
(`LorenzPolygon.one`, `≤ 6` regions). -/
example :
    let boxPoly : LorenzPolygon :=
      { gens := [(1, 0), (0, 1)]
        nonneg := fun v hv => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl <;> constructor <;> norm_num
        sum_eq := by
          ext <;> simp only [List.sum_cons, List.sum_nil, Prod.fst_add, Prod.snd_add,
            Prod.fst_zero, Prod.snd_zero] <;> norm_num }
    (∃ lam : Fin boxPoly.gens.length → (ℝ × ℝ) → ℝ,
      (∀ j t, 0 ≤ lam j t ∧ lam j t ≤ 1) ∧
      (∀ t, ∑ j, lam j t • boxPoly.gens[j] = boxPoly.euclidProj t) ∧
      ∃ rep : RegionHalfplaneRep,
        rep.regions.length ≤ 12 ∧ (∀ hs ∈ rep.regions, hs.length ≤ 4) ∧
        ∀ t, (1 / 2 : ℝ) ≤ lam ⟨0, by decide⟩ t ↔ rep.mem t) ∧
    (∃ lam : Fin LorenzPolygon.one.gens.length → (ℝ × ℝ) → ℝ,
      (∀ j t, 0 ≤ lam j t ∧ lam j t ≤ 1) ∧
      (∀ t, ∑ j, lam j t • LorenzPolygon.one.gens[j] = LorenzPolygon.one.euclidProj t) ∧
      ∃ rep : RegionHalfplaneRep,
        rep.regions.length ≤ 6 ∧ (∀ hs ∈ rep.regions, hs.length ≤ 4) ∧
        ∀ t, (1 / 3 : ℝ) ≤ lam ⟨0, by decide⟩ t ↔ rep.mem t) := by
  intro boxPoly
  obtain ⟨lam₁, hIcc₁, hproj₁, hrep₁⟩ := exists_piecewiseAffine_lorenzProj boxPoly
  obtain ⟨rep₁, hlen₁, h4₁, hiff₁⟩ := hrep₁ ⟨0, by decide⟩ (1 / 2)
  obtain ⟨lam₂, hIcc₂, hproj₂, hrep₂⟩ := exists_piecewiseAffine_lorenzProj LorenzPolygon.one
  obtain ⟨rep₂, hlen₂, h4₂, hiff₂⟩ := hrep₂ ⟨0, by decide⟩ (1 / 3)
  exact ⟨⟨lam₁, hIcc₁, hproj₁, rep₁, hlen₁, h4₁, hiff₁⟩,
    ⟨lam₂, hIcc₂, hproj₂, rep₂, hlen₂, h4₂, hiff₂⟩⟩

/-- Lemma 6 (`exists_regular_grid_score_hull`) non-vacuous witness at `m = 20`
(`4 / m = 1 / 5 < 1 / 4`, strictly excluding the trivial diagonal segment): on biased coins `P, Q`
and the two-test family `{id, not}`, produces an explicit update trace of length `< 400` whose
pushforward Lorenz hull dominates `(1/4, 3/4)` and `(3/4, 1/4)` within `errBox (1 / 5)`, while
`(1/4, 3/4) ∉ LorenzPolygon.one.hull + errBox (1 / 5)`. -/
example :
    let coinP : FinDist ℝ Bool :=
      { pmf := fun b => if b then 1 / 4 else 3 / 4
        nonneg := fun b => by cases b <;> norm_num
        sum_eq_one := by rw [Fintype.sum_bool]; norm_num }
    let coinQ : FinDist ℝ Bool :=
      { pmf := fun b => if b then 3 / 4 else 1 / 4
        nonneg := fun b => by cases b <;> norm_num
        sum_eq_one := by rw [Fintype.sum_bool]; norm_num }
    let ℱ : Finset (Bool → Bool) := {fun b => b, fun b => !b}
    ((1 / 4 : ℝ), (3 / 4 : ℝ)) ∉ LorenzPolygon.one.hull + errBox (1 / 5) ∧
    ∃ steps : List (ScoreUpdateStep Bool 20),
      steps.length < 400 ∧
      ScoreTraceUses ℱ steps ∧
      let k := evalScoreTrace 20 steps
      let L := distLorenzPolygon (coinP.map k) (coinQ.map k)
      ((1 / 4 : ℝ), (3 / 4 : ℝ)) ∈ L.hull + errBox (1 / 5) ∧
      ((3 / 4 : ℝ), (1 / 4 : ℝ)) ∈ L.hull + errBox (1 / 5) ∧
      convexHull ℝ ((fun f => (coinP.probBool f, coinQ.probBool f)) '' (ℱ : Set (Bool → Bool))) ⊆
        L.hull + errBox (1 / 5) := by
  intro coinP coinQ ℱ
  have hnot_diag : ((1 / 4 : ℝ), (3 / 4 : ℝ)) ∉ LorenzPolygon.one.hull + errBox (1 / 5) := by
    rintro ⟨p, ⟨c, _, rfl⟩, e, he, hsum⟩
    have he1 := (abs_le.mp he.1)
    have he2 := (abs_le.mp he.2)
    have hp_eq : (∑ i : Fin LorenzPolygon.one.gens.length, c i • LorenzPolygon.one.gens[i]) =
        (c ⟨0, by decide⟩, c ⟨0, by decide⟩) := by
      change (∑ i : Fin 1, c i • ([(1, 1)] : List (ℝ × ℝ))[i]) = _
      ext <;> simp only [Fin.sum_univ_one, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero, mul_one] <;> rfl
    rw [hp_eq] at hsum
    have hfst := congrArg Prod.fst hsum
    have hsnd := congrArg Prod.snd hsum
    simp only [Prod.fst_add, Prod.snd_add] at hfst hsnd
    linarith
  obtain ⟨steps, hlen, huses, _, _, hmem, hconv⟩ :=
    exists_regular_grid_score_hull coinP coinQ ℱ (by omega : 1 ≤ 20)
  have h420 : (4 : ℝ) / ((20 : ℕ) : ℝ) = 1 / 5 := by norm_num
  rw [h420] at hmem hconv
  have hid_mem : (fun b : Bool => b) ∈ ℱ := Finset.mem_insert_self _ _
  have hnot_mem : (fun b : Bool => !b) ∈ ℱ :=
    Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have h1 := hmem _ hid_mem
  have h2 := hmem _ hnot_mem
  have hP1 : coinP.probBool (fun b => b) = 1 / 4 := by
    simp only [FinDist.probBool, Fintype.sum_bool, coinP, ↓reduceIte, Bool.false_eq_true]; norm_num
  have hQ1 : coinQ.probBool (fun b => b) = 3 / 4 := by
    simp only [FinDist.probBool, Fintype.sum_bool, coinQ, ↓reduceIte, Bool.false_eq_true]; norm_num
  have hP2 : coinP.probBool (fun b => !b) = 3 / 4 := by
    simp only [FinDist.probBool, Fintype.sum_bool, coinP, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte]; norm_num
  have hQ2 : coinQ.probBool (fun b => !b) = 1 / 4 := by
    simp only [FinDist.probBool, Fintype.sum_bool, coinQ, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte]; norm_num
  rw [hP1, hQ1] at h1
  rw [hP2, hQ2] at h2
  exact ⟨hnot_diag, steps, by omega, huses, h1, h2, hconv⟩

/-- Lemma 7 (`lorenzProd_subset_add_errBox` and `lorenzProdList_subset_add_errBox`) non-vacuous
witness with `δ₁ = 1 / 5`, `δ₂ = 1 / 4`, and strictly nontrivial combined error
`δ₁ + δ₂ = 9 / 20 < 1`. -/
example :
    let K₁ : LorenzPolygon :=
      { gens := [(4 / 5, 1 / 5), (1 / 5, 4 / 5)]
        nonneg := fun v hv => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl <;> constructor <;> norm_num
        sum_eq := by
          ext <;> simp only [List.sum_cons, List.sum_nil, Prod.fst_add, Prod.snd_add,
            Prod.fst_zero, Prod.snd_zero] <;> norm_num }
    let L₁ : LorenzPolygon :=
      { gens := [(3 / 5, 2 / 5), (2 / 5, 3 / 5)]
        nonneg := fun v hv => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl <;> constructor <;> norm_num
        sum_eq := by
          ext <;> simp only [List.sum_cons, List.sum_nil, Prod.fst_add, Prod.snd_add,
            Prod.fst_zero, Prod.snd_zero] <;> norm_num }
    let boxPoly : LorenzPolygon :=
      { gens := [(1, 0), (0, 1)]
        nonneg := fun v hv => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl <;> constructor <;> norm_num
        sum_eq := by
          ext <;> simp only [List.sum_cons, List.sum_nil, Prod.fst_add, Prod.snd_add,
            Prod.fst_zero, Prod.snd_zero] <;> norm_num }
    let coinPoly : LorenzPolygon :=
      { gens := [(3 / 4, 1 / 4), (1 / 4, 3 / 4)]
        nonneg := fun v hv => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl <;> constructor <;> norm_num
        sum_eq := by
          ext <;> simp only [List.sum_cons, List.sum_nil, Prod.fst_add, Prod.snd_add,
            Prod.fst_zero, Prod.snd_zero] <;> norm_num }
    (lorenzProd K₁ boxPoly).hull ⊆ (lorenzProd L₁ coinPoly).hull + errBox (9 / 20) ∧
      (lorenzProdList [K₁, boxPoly]).hull ⊆
        (lorenzProdList [L₁, coinPoly]).hull + errBox (9 / 20) := by
  intro K₁ L₁ boxPoly coinPoly
  have hsub1 : K₁.hull ⊆ L₁.hull + errBox (1 / 5) := by
    rintro p ⟨c, hc, rfl⟩
    refine ⟨∑ i : Fin L₁.gens.length, c i • L₁.gens[i], L₁.sum_smul_mem_hull hc,
      ((c ⟨0, by decide⟩ - c ⟨1, by decide⟩) / 5, (c ⟨1, by decide⟩ - c ⟨0, by decide⟩) / 5),
      ?_, ?_⟩
    · simp only [mem_errBox]
      have h0 := hc ⟨0, by decide⟩
      have h1 := hc ⟨1, by decide⟩
      constructor <;> rw [abs_le] <;> constructor <;> linarith
    · change (∑ i : Fin 2, c i • L₁.gens[i]) +
        ((c (0 : Fin 2) - c (1 : Fin 2)) / 5, (c (1 : Fin 2) - c (0 : Fin 2)) / 5) =
        ∑ i : Fin 2, c i • K₁.gens[i]
      ext <;> simp only [Fin.sum_univ_two, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul, Fin.getElem_fin, Fin.val_zero, Fin.val_one,
        List.getElem_cons_zero, List.getElem_cons_succ, K₁, L₁] <;> linarith
  have hsub2 : boxPoly.hull ⊆ coinPoly.hull + errBox (1 / 4) := by
    rintro p ⟨c, hc, rfl⟩
    refine ⟨∑ i : Fin coinPoly.gens.length, c i • coinPoly.gens[i], coinPoly.sum_smul_mem_hull hc,
      ((c ⟨0, by decide⟩ - c ⟨1, by decide⟩) / 4, (c ⟨1, by decide⟩ - c ⟨0, by decide⟩) / 4),
      ?_, ?_⟩
    · simp only [mem_errBox]
      have h0 := hc ⟨0, by decide⟩
      have h1 := hc ⟨1, by decide⟩
      constructor <;> rw [abs_le] <;> constructor <;> linarith
    · change (∑ i : Fin 2, c i • coinPoly.gens[i]) +
        ((c (0 : Fin 2) - c (1 : Fin 2)) / 4, (c (1 : Fin 2) - c (0 : Fin 2)) / 4) =
        ∑ i : Fin 2, c i • boxPoly.gens[i]
      ext <;> simp only [Fin.sum_univ_two, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul, Fin.getElem_fin, Fin.val_zero, Fin.val_one,
        List.getElem_cons_zero, List.getElem_cons_succ, boxPoly, coinPoly] <;> linarith
  have hbin := lorenzProd_subset_add_errBox (by norm_num : (0 : ℝ) ≤ 1 / 5)
    (by norm_num : (0 : ℝ) ≤ 1 / 4) hsub1 hsub2
  have hlist := lorenzProdList_subset_add_errBox [K₁, boxPoly] [L₁, coinPoly] [1 / 5, 1 / 4]
    rfl rfl
    (fun i => match i with
      | ⟨0, _⟩ => by norm_num
      | ⟨1, _⟩ => by norm_num)
    (fun i => match i with
      | ⟨0, _⟩ => hsub1
      | ⟨1, _⟩ => hsub2)
  have hsum920 : (1 / 5 : ℝ) + 1 / 4 = 9 / 20 := by norm_num
  have hlist920 : ([1 / 5, 1 / 4] : List ℝ).sum = 9 / 20 := by
    simp only [List.sum_cons, List.sum_nil, add_zero]; norm_num
  rw [hsum920] at hbin
  rw [hlist920] at hlist
  exact ⟨hbin, hlist⟩

/-- `scoped grind` automation checks for `dot2`, `hadamard`, and `det2`. -/
example (a b c : ℝ × ℝ) :
    dot2 a (hadamard b c) = a.1 * b.1 * c.1 + a.2 * b.2 * c.2 ∧
    det2 a b + det2 b a = 0 := by
  constructor <;> grind

/-- `scoped grind` automation check for `euclidDistSq` and `euclidDist_self`. -/
example (p q : ℝ × ℝ) :
    euclidDistSq p q = euclidDistSq q p ∧ euclidDist p p = 0 := by
  constructor <;> grind

/-- `scoped grind` automation check for `l1Norm` and `mem_errBox`. -/
example (p : ℝ × ℝ) (δ : ℝ) (hp : p ∈ errBox δ) : l1Norm p ≤ 2 * δ := by
  grind

/-- `simp` and `scoped grind` automation checks for `lorenzProdList_nil`, `lorenzProdList_cons`,
and `mixDist_pmf`. -/
example {α : Type*} [Fintype α] (K : LorenzPolygon) (P Q : FinDist ℝ α) (x : α) :
    lorenzProdList [K] = lorenzProd K LorenzPolygon.one ∧
    2 * (mixDist P Q).pmf x = P.pmf x + Q.pmf x := by
  constructor
  · simp only [lorenzProdList_cons, lorenzProdList_nil]
  · grind

/-- `scoped grind` and `simp` automation check for `LorenzPolygon.sum_gens_fst` / `sum_gens_snd`,
`lorenzProdList`, and `mixDist_pmf`. -/
example {α : Type*} [Fintype α] (L : LorenzPolygon) (P Q : FinDist ℝ α) (x : α)
    (p : ℝ × ℝ) (hp : p ∈ errBox 0) :
    (∑ i : Fin L.gens.length, (L.gens[i]).1) + (∑ i : Fin L.gens.length, (L.gens[i]).2) = 2 ∧
    (mixDist P Q).pmf x = (P.pmf x + Q.pmf x) / 2 ∧
    lorenzProdList [] = LorenzPolygon.one ∧
    lorenzProdList [L] = lorenzProd L LorenzPolygon.one ∧
    l1Norm p = 0 := by
  refine ⟨by simp only [LorenzPolygon.sum_gens_fst, LorenzPolygon.sum_gens_snd]; norm_num,
    by simp only [mixDist_pmf], by grind, by grind, by grind⟩

end CslibFrontierTests.LorenzHull
