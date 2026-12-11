/-
Copyright (c) 2026 Olivia Daniels, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.ThrEval.BetaScan
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RectMatMul
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Foundations.Data.List.SumIndicator
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Stages 2–3 and brute-force fallback: bulk matrix product, boundary pass, and exact correctness

Pure executable pipelines and exact correctness proofs for Stage 2 (bulk `(0, 1)` matrices `P`,
`Q` multiplied via `Turing.MultiTapeTM.rectMatMul`), Stage 3 (boundary-bucket candidate pass and
radix-histogram correction), full fast assembly (`fastEval`), and the brute-force streaming
fallback (`bruteEval`).

## Main definitions

* `Cslib.Circuits.Boolean.SymAnd.ThrEval.matPOf`, `.matQOf`, `.matMulInputOf`, `.bulkCountsOf`:
  Stage 2 rectangular matrix multiplication bulk counts.
* `Cslib.Circuits.Boolean.SymAnd.ThrEval.bndCandsOf`, `.bndHitsOf`, `.boundaryCountsOf`,
  `.fastEval`: Stage 3 boundary correction and full fast evaluator.
* `Cslib.Circuits.Boolean.SymAnd.ThrEval.bruteEval`: streaming brute-force fallback evaluator.

## Main results

* `Cslib.Circuits.Boolean.SymAnd.ThrEval.buildP_spec`, `.buildQ_spec`: exact entry specifications
  of `matPOf` and `matQOf`.
* `Cslib.Circuits.Boolean.SymAnd.ThrEval.fastEval_eq_countList`: exact agreement of `fastEval`
  with `SymAndThrInstance.countList` on valid instances.
* `Cslib.Circuits.Boolean.SymAnd.ThrEval.bruteEval_eq_countList`: unconditional exact agreement of
  `bruteEval` with `SymAndThrInstance.countList`.
-/

public section

namespace Cslib.Circuits.Boolean.SymAnd.ThrEval

open Finset Cslib.BitString Cslib.Circuits.Boolean Turing.MultiTapeTM

/-! #### Stage 2: Bulk rectangular matrix multiplication (`P`, `Q`, `rectMatMul`) -/

/-- Assemble the flat `N₁ × dIn` `{0, 1}` matrix `P` via `gatherByKey`. -/
@[expose] def buildP (p : EvalParams) (offs : List (ℕ × ℕ)) (bktVecs : List (List ℕ)) : List ℤ :=
  let idxs := List.range (p.N₁ * p.M)
  let offFor := idxs.map fun idx => offs.getD (idx % p.M) (0, 0)
  let entries := List.zipWith (fun idx (bktVec, (_, off)) =>
      ((idx / p.M) * p.dIn + off + baseBEncode p.B bktVec, (1 : ℤ)))
    idxs (List.zipWith Prod.mk bktVecs offFor)
  gatherByKey (p.N₁ * p.dIn).size (0 : ℤ) entries (List.range (p.N₁ * p.dIn))

/-- Assemble the flat `dIn × N₁` `{0, 1}` matrix `Q` by checking `checkTupleGe`. -/
@[expose] def buildQ (p : EvalParams) (colMeta : List (ℕ × ℕ)) (betaVecs : List (List ℕ)) :
    List ℤ :=
  let idxs := List.range (p.dIn * p.N₁)
  let cmFor := idxs.map fun idx => colMeta.getD (idx / p.N₁) (0, 0)
  let bvFor := (List.zipWith (fun cm idx => cm.1 * p.N₂ + idx % p.N₁) cmFor idxs).map fun i =>
    betaVecs.getD i []
  List.zipWith (fun ((_, σ), idx) βs =>
    if idx % p.N₁ < p.N₂ && checkTupleGe p.B σ βs then (1 : ℤ) else 0)
    (List.zipWith Prod.mk cmFor idxs) bvFor

/-- Restrict the `N₁ × N₁` product `P * Q` to columns `b < N₂` as natural counts. -/
@[expose] def buildBulkCounts (p : EvalParams) (bulkMat : List ℤ) : List ℕ :=
  ((List.zipWith Prod.mk bulkMat (List.range (p.N₁ * p.N₁))).filter
    fun q => decide (q.2 % p.N₁ < p.N₂)).map fun q => q.1.toNat

/-- Flat `N₁ × dIn` bulk left matrix `P` for `x`. -/
@[expose] def matPOf (x : SymAndThrInstance) : List ℤ :=
  let p := evalParamsOf x
  buildP p (gateOffsetsFrom p.B 0 0 x.gates) (bktVecTableOf x)

/-- Flat `dIn × N₁` bulk right matrix `Q` for `x`. -/
@[expose] def matQOf (x : SymAndThrInstance) : List ℤ :=
  let p := evalParamsOf x
  buildQ p (buildColMeta p.dIn (gateOffsetsFrom p.B 0 0 x.gates)) (betaVecTableOf x)

/-- Pack `(N₁, dIn, matPOf x, matQOf x)` as a `RectMatMulInput`. -/
@[expose] def matMulInputOf (x : SymAndThrInstance) : RectMatMulInput :=
  ⟨(evalParamsOf x).N₁, (evalParamsOf x).dIn, matPOf x, matQOf x⟩

/-- Length-`2 ^ x.n` list of bulk satisfied-AND counts computed via `rectMatMul`. -/
@[expose] def bulkCountsOf (x : SymAndThrInstance) : List ℕ :=
  buildBulkCounts (evalParamsOf x) (rectMatMul (matMulInputOf x))

private def bktAlphaVec (x : SymAndThrInstance) (a j : ℕ) : List ℕ :=
  (List.range (x.gates.getD j []).length).map fun r =>
    bktOfA (evalParamsOf x) (ltfMetaFrom 0 x.gates) (gateLtfOff x.gates j + r) a

private theorem bktAlphaVec_lt (x : SymAndThrInstance)
    (hvalid : ∀ g ∈ x.gates, ∀ L ∈ g, L.weights.length ≤ x.n)
    {a j : ℕ} (ha : a < (evalParamsOf x).N₁) (hj : j < x.gates.length) :
    baseBEncode (evalParamsOf x).B (bktAlphaVec x a j) <
      (evalParamsOf x).B ^ x.gates[j].length := by
  let p := evalParamsOf x
  let ltfs := ltfMetaFrom 0 x.gates
  have hmlen : ltfs.length = p.lTot :=
    (length_ltfMetaFrom 0 x.gates).trans (evalParams_lTot x).symm
  have hlen : (bktAlphaVec x a j).length = x.gates[j].length := by
    simp only [bktAlphaVec, List.length_map, List.length_range, List.getD_eq_getElem _ _ hj]
  rw [← hlen]
  refine baseBEncode_lt (evalParams_B_pos x) fun u hu => ?_
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hu
  have hr' : r < x.gates[j].length := by
    have h := List.mem_range.mp hr
    rwa [List.getD_eq_getElem _ _ hj] at h
  obtain ⟨ht, _⟩ := ltfMetaFrom_fwd x.gates 0 j hj r hr'
  have hp_lt := posOfA_lt x hvalid (hmlen ▸ ht) ha
  dsimp only [bktOfA]
  exact Nat.div_lt_of_lt_mul
    (by rw [Nat.mul_comm]; exact lt_of_lt_of_le hp_lt (evalParams_N1_le_B_mul_bucketSz x))

private def buildPKeyOf (x : SymAndThrInstance) (idx : ℕ) : ℕ :=
  let p := evalParamsOf x
  (idx / p.M) * p.dIn + colOff p.B x.gates (idx % p.M) +
    baseBEncode p.B (bktAlphaVec x (idx / p.M) (idx % p.M))

private theorem buildP_key_iff (x : SymAndThrInstance)
    (hvalid : ∀ g ∈ x.gates, ∀ L ∈ g, L.weights.length ≤ x.n)
    {a j σ : ℕ} (_ha : a < (evalParamsOf x).N₁) (hj : j < x.gates.length)
    (hσ : σ < (evalParamsOf x).B ^ x.gates[j].length) (idx : ℕ)
    (hidx : idx < (evalParamsOf x).N₁ * (evalParamsOf x).M) :
    buildPKeyOf x idx = a * (evalParamsOf x).dIn + (colOff (evalParamsOf x).B x.gates j + σ) ↔
    idx = a * (evalParamsOf x).M + j ∧ baseBEncode (evalParamsOf x).B (bktAlphaVec x a j) = σ := by
  let p := evalParamsOf x
  have hM := evalParams_M x
  have hD_in := evalParams_dIn x
  have hB_pos := evalParams_B_pos x
  have hMpos : 0 < p.M := hM ▸ Nat.zero_lt_of_lt hj
  have hjm : j < p.M := hM.symm ▸ hj
  have ha' : idx / p.M < p.N₁ := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hj' : idx % p.M < x.gates.length := hM ▸ Nat.mod_lt idx hMpos
  have hd_lt : colOff p.B x.gates j + σ < p.dIn :=
    hD_in ▸ colOff_add_lt_innerDim hB_pos x.gates hj hσ
  have hd' : colOff p.B x.gates (idx % p.M) +
      baseBEncode p.B (bktAlphaVec x (idx / p.M) (idx % p.M)) < p.dIn :=
    hD_in ▸ colOff_add_lt_innerDim hB_pos x.gates hj' (bktAlphaVec_lt x hvalid ha' hj')
  dsimp only [buildPKeyOf]
  rw [Nat.add_assoc, pair_key_eq_iff hd' hd_lt]
  constructor
  · rintro ⟨ha_eq, hd_eq⟩
    have hj_eq : idx % p.M = j := by
      rcases lt_trichotomy (idx % p.M) j with hlt | heq | hgt
      · have h1 := colOff_succ p.B x.gates hj'
        have h2 : colOff p.B x.gates (idx % p.M + 1) ≤ colOff p.B x.gates j := by
          by_cases h : idx % p.M + 1 = j
          · rw [h]
          · exact (colOff_strictMono hB_pos x.gates (by omega) (Nat.le_of_lt hj)).le
        have := bktAlphaVec_lt x hvalid ha' hj'
        dsimp only [p] at h1 h2 hd_eq this ⊢; omega
      · exact heq
      · have h1 := colOff_succ p.B x.gates hj
        have h2 : colOff p.B x.gates (j + 1) ≤ colOff p.B x.gates (idx % p.M) := by
          by_cases h : j + 1 = idx % p.M
          · rw [h]
          · exact (colOff_strictMono hB_pos x.gates (by omega) (Nat.le_of_lt hj')).le
        dsimp only [p] at h1 h2 hd_eq hσ ⊢; omega
    refine ⟨by rw [← div_mul_add_mod idx p.M, ha_eq, hj_eq], ?_⟩
    rw [ha_eq, hj_eq] at hd_eq
    dsimp only [p] at hd_eq ⊢; omega
  · rintro ⟨rfl, hσ_eq⟩
    rw [mul_add_div_eq hjm, mul_add_mod_eq hjm, hσ_eq]
    exact ⟨rfl, rfl⟩

private theorem buildP_eq_find (x : SymAndThrInstance)
    (hvalid : ∀ g ∈ x.gates, ∀ L ∈ g, L.weights.length ≤ x.n) :
    let p := evalParamsOf x
    (((List.range (p.N₁ * p.M)).map fun idx => (buildPKeyOf x idx, (1 : ℤ))).map Prod.fst).Nodup ∧
    matPOf x = (List.range (p.N₁ * p.dIn)).map fun q =>
      (((List.range (p.N₁ * p.M)).map fun idx => (buildPKeyOf x idx, (1 : ℤ))).find?
        fun e => e.1 == q).elim 0 Prod.snd := by
  intro p
  have hM := evalParams_M x
  have hD_in := evalParams_dIn x
  have hB_pos := evalParams_B_pos x
  have hnodup :
      (((List.range (p.N₁ * p.M)).map fun idx => (buildPKeyOf x idx, (1 : ℤ))).map
        Prod.fst).Nodup := by
    rw [List.map_map, List.nodup_map_iff_inj_on List.nodup_range]
    intro i₁ hi₁ i₂ hi₂ heq
    have h1 := List.mem_range.mp hi₁
    have h2 := List.mem_range.mp hi₂
    have hMpos : 0 < p.M := Nat.pos_of_ne_zero fun h0 => by simp [h0] at h1
    have ha₂ : i₂ / p.M < p.N₁ := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hj₂ : i₂ % p.M < x.gates.length := hM ▸ Nat.mod_lt i₂ hMpos
    have h := (buildP_key_iff x hvalid ha₂ hj₂ (bktAlphaVec_lt x hvalid ha₂ hj₂) i₁ h1).mp
      (by simpa only [Function.comp_apply, buildPKeyOf, Nat.add_assoc] using heq)
    rw [h.1, div_mul_add_mod]
  have hent_eq : List.zipWith (fun idx (bktVec, (_, off)) =>
        ((idx / p.M) * p.dIn + off + baseBEncode p.B bktVec, (1 : ℤ)))
      (List.range (p.N₁ * p.M))
      (List.zipWith Prod.mk (bktVecTableOf x)
        ((List.range (p.N₁ * p.M)).map fun idx =>
          (gateOffsetsFrom p.B 0 0 x.gates).getD (idx % p.M) (0, 0))) =
      (List.range (p.N₁ * p.M)).map fun idx => (buildPKeyOf x idx, (1 : ℤ)) := by
    have hbktv' : bktVecTableOf x = (List.range (p.N₁ * p.M)).map fun g =>
        bktAlphaVec x (g / p.M) (g % p.M) := buildBktVecTable_spec x hvalid
    refine List.ext_getElem (by simp [hbktv']) fun idx h1 h2 => ?_
    have hidx : idx < p.N₁ * p.M := by simpa using h2
    have hMpos : 0 < p.M := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hidx
    have hjm : idx % p.M < x.gates.length := hM ▸ Nat.mod_lt idx hMpos
    have hoff_gd : (gateOffsetsFrom p.B 0 0 x.gates).getD (idx % p.M) (0, 0) =
        (idx % p.M, colOff p.B x.gates (idx % p.M)) := by
      rw [gateOffsetsFrom_spec p.B x.gates 0 0, List.getD_eq_getElem _ _ (by simp [hjm]),
        List.getElem_map, List.getElem_range]
      simp only [Nat.zero_add]
    simp only [List.getElem_zipWith, List.getElem_map, List.getElem_range, hbktv', hoff_gd,
      buildPKeyOf, p]
  refine ⟨hnodup, ?_⟩
  dsimp only [matPOf, buildP]
  rw [hent_eq]
  refine gatherByKey_eq _ _ _ _ hnodup (fun e he => ?_)
    (fun q hq => lt_of_lt_of_le (List.mem_range.mp hq) (Nat.lt_size_self _).le)
  obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp he
  have hidx' := List.mem_range.mp hidx
  have hMpos : 0 < p.M := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hidx'
  have ha : idx / p.M < p.N₁ := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hj : idx % p.M < x.gates.length := hM ▸ Nat.mod_lt idx hMpos
  have hd := hD_in ▸ colOff_add_lt_innerDim hB_pos x.gates hj (bktAlphaVec_lt x hvalid ha hj)
  have hlt : buildPKeyOf x idx < p.N₁ * p.dIn := by dsimp only [buildPKeyOf]; nlinarith
  exact lt_of_lt_of_le hlt (Nat.lt_size_self _).le

theorem buildP_spec (x : SymAndThrInstance)
    (hvalid : ∀ g ∈ x.gates, ∀ L ∈ g, L.weights.length ≤ x.n) :
    let p := evalParamsOf x
    let ltfs := ltfMetaFrom 0 x.gates
    (matPOf x).length = p.N₁ * p.dIn ∧
    ∀ a (_ha : a < p.N₁) j (hj : j < x.gates.length) σ (_hσ : σ < p.B ^ x.gates[j].length),
      let d := colOff p.B x.gates j + σ
      let αvec := (List.range x.gates[j].length).map fun r =>
        bktOfA p ltfs (gateLtfOff x.gates j + r) a
      (matPOf x).getD (a * p.dIn + d) 0 = if baseBEncode p.B αvec = σ then 1 else 0 := by
  intro p ltfs
  obtain ⟨hnodup, hP_eq⟩ := buildP_eq_find x hvalid
  refine ⟨by rw [hP_eq]; simp [p], fun a ha j hj σ hσ => ?_⟩
  intro d αvec
  have hd_lt : d < p.dIn :=
    evalParams_dIn x ▸ colOff_add_lt_innerDim (evalParams_B_pos x) x.gates hj hσ
  have hq_lt : a * p.dIn + d < p.N₁ * p.dIn := by nlinarith
  rw [hP_eq, List.getD_eq_getElem _ _ (by simp [p, hq_lt]), List.getElem_map, List.getElem_range]
  have hjm : j < p.M := (evalParams_M x).symm ▸ hj
  have hidx_lt : a * p.M + j < p.N₁ * p.M := by nlinarith
  have hα_eq : bktAlphaVec x a j = αvec := by
    simp only [bktAlphaVec, αvec, List.getD_eq_getElem _ _ hj, p, ltfs]
  by_cases hmatch : baseBEncode p.B αvec = σ
  · have hmem : (a * p.dIn + d, (1 : ℤ)) ∈
        (List.range (p.N₁ * p.M)).map fun idx => (buildPKeyOf x idx, (1 : ℤ)) :=
      List.mem_map.mpr ⟨a * p.M + j, List.mem_range.mpr hidx_lt, by
        rw [(buildP_key_iff x hvalid ha hj hσ (a * p.M + j) hidx_lt).mpr ⟨rfl, hα_eq ▸ hmatch⟩]⟩
    rw [find?_eq_some_of_nodup_fst hnodup hmem]
    simp [hmatch]
  · have hnot : ∀ e ∈ (List.range (p.N₁ * p.M)).map fun idx => (buildPKeyOf x idx, (1 : ℤ)),
        e.1 ≠ a * p.dIn + d := by
      intro e he
      obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp he
      intro h
      have := ((buildP_key_iff x hvalid ha hj hσ idx (List.mem_range.mp hidx)).mp h).2
      exact hmatch (hα_eq ▸ this)
    rw [find?_eq_none_of_not_mem_fst hnot]
    simp [hmatch]

private theorem colMeta_getD_eq {B : ℕ} (hB : 0 < B) (gates : List (List IntLTFCode))
    {j σ : ℕ} (hj : j < gates.length) (hσ : σ < B ^ gates[j].length) :
    (buildColMeta (innerDim B gates) (gateOffsetsFrom B 0 0 gates)).getD
        (colOff B gates j + σ) (0, 0) = (j, σ) := by
  rw [buildColMeta_spec hB gates]
  have hrec : ∀ (gs : List (List IntLTFCode)) (j σ : ℕ) (hj : j < gs.length)
      (hσ : σ < B ^ gs[j].length),
      ((List.range gs.length).flatMap fun i =>
        (List.range (B ^ (gs.getD i []).length)).map (i, ·)).getD (colOff B gs j + σ) (0, 0) =
        (j, σ) := by
    intro gs; induction gs with
    | nil => intro _ _ h; exact absurd h (Nat.not_lt_zero _)
    | cons g rest ih =>
      intro j σ hj hσ
      rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
      have hfst_len : ((List.range (B ^ ((g :: rest).getD 0 []).length)).map (0, ·)).length =
          B ^ g.length := by simp
      cases j with
      | zero =>
        have hσ' : σ < B ^ g.length := hσ
        simp only [colOff, List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add]
        rw [List.getD_eq_getElem _ _ (by rw [List.length_append, hfst_len]; omega),
          List.getElem_append_left (by rw [hfst_len]; exact hσ')]
        simp
      | succ j =>
        have hco : colOff B (g :: rest) (j + 1) = B ^ g.length + colOff B rest j := by
          simp [colOff]
        have htail_eq : ((List.range rest.length).flatMap fun i =>
            (List.range (B ^ ((g :: rest).getD (i + 1) []).length)).map (i + 1, ·)) =
            ((List.range rest.length).flatMap fun i =>
              (List.range (B ^ (rest.getD i []).length)).map (i, ·)).map
              fun p => (p.1 + 1, p.2) := by
          rw [List.map_flatMap]
          refine List.flatMap_congr fun i _ => by
            simp [List.map_map, Function.comp_def]
        have hlen_tail : ((List.range rest.length).flatMap fun i =>
            (List.range (B ^ (rest.getD i []).length)).map (i, ·)).length = innerDim B rest := by
          have h1 := congrArg List.length (range_innerDim_eq_flatMap B rest)
          simp only [List.length_range, List.length_flatMap, List.length_map] at h1 ⊢
          exact h1.symm
        have hj' : j < rest.length := Nat.lt_of_succ_lt_succ hj
        have hσ' : σ < B ^ rest[j].length := hσ
        have hd_lt : colOff B rest j + σ < innerDim B rest :=
          colOff_add_lt_innerDim hB rest hj' hσ'
        rw [hco, Nat.add_assoc, htail_eq,
          List.getD_eq_getElem _ _
            (by rw [List.length_append, hfst_len, List.length_map, hlen_tail]; omega),
          List.getElem_append_right (by rw [hfst_len]; omega)]
        simp only [hfst_len, Nat.add_sub_cancel_left, List.getElem_map]
        have hih := ih j σ hj' hσ'
        rw [List.getD_eq_getElem _ _ (by rw [hlen_tail]; exact hd_lt)] at hih
        rw [hih]
  exact hrec gates j σ hj hσ

theorem buildQ_spec (x : SymAndThrInstance)
    (hvalid : ∀ g ∈ x.gates, ∀ L ∈ g, L.weights.length ≤ x.n) :
    let p := evalParamsOf x
    let ltfs := ltfMetaFrom 0 x.gates
    (matQOf x).length = p.dIn * p.N₁ ∧
    ∀ j (hj : j < x.gates.length) σ (_hσ : σ < p.B ^ x.gates[j].length) b (_hb : b < p.N₂),
      let d := colOff p.B x.gates j + σ
      let βvec := (List.range x.gates[j].length).map fun r =>
        betaSpec p ltfs (gateLtfOff x.gates j + r) b
      (matQOf x).getD (d * p.N₁ + b) 0 = if checkTupleGe p.B σ βvec then 1 else 0 := by
  intro p ltfs
  have hM : p.M = x.gates.length := evalParams_M x
  have hD_in : p.dIn = innerDim p.B x.gates := evalParams_dIn x
  have hB_pos : 0 < p.B := evalParams_B_pos x
  have hN2_le : p.N₂ ≤ p.N₁ := evalParams_N2_le_N1 x
  have hbetav : betaVecTableOf x = (List.range (p.M * p.N₂)).map fun g =>
      (List.range (x.gates.getD (g / p.N₂) []).length).map fun r =>
        betaSpec p ltfs (gateLtfOff x.gates (g / p.N₂) + r) (g % p.N₂) :=
    buildBetaVecTable_spec x hvalid
  have hlen : (matQOf x).length = p.dIn * p.N₁ := by
    dsimp only [matQOf, buildQ, p]
    simp only [List.length_zipWith, List.length_map, List.length_range, min_self]
  refine ⟨hlen, fun j hj σ hσ b hb => ?_⟩
  intro d βvec
  have hd_lt : d < p.dIn := hD_in ▸ colOff_add_lt_innerDim hB_pos x.gates hj hσ
  have hb1 : b < p.N₁ := lt_of_lt_of_le hb hN2_le
  have hidx_lt : d * p.N₁ + b < p.dIn * p.N₁ := by nlinarith
  have hcm : (buildColMeta p.dIn (gateOffsetsFrom p.B 0 0 x.gates)).getD d (0, 0) = (j, σ) := by
    rw [hD_in]; exact colMeta_getD_eq hB_pos x.gates hj hσ
  have hbv : (betaVecTableOf x).getD (j * p.N₂ + b) [] = βvec := by
    have hjb : j * p.N₂ + b < p.M * p.N₂ := by rw [hM]; nlinarith
    rw [hbetav, List.getD_eq_getElem _ _
        (by simp only [List.length_map, List.length_range]; exact hjb),
      List.getElem_map, List.getElem_range, mul_add_div_eq hb, mul_add_mod_eq hb,
      List.getD_eq_getElem _ _ hj]
  have hgetQ : (matQOf x).getD (d * p.N₁ + b) 0 =
      if (d * p.N₁ + b) % p.N₁ < p.N₂ &&
          checkTupleGe p.B ((buildColMeta p.dIn (gateOffsetsFrom p.B 0 0 x.gates)).getD
            ((d * p.N₁ + b) / p.N₁) (0, 0)).2
            ((betaVecTableOf x).getD (((buildColMeta p.dIn (gateOffsetsFrom p.B 0 0 x.gates)).getD
              ((d * p.N₁ + b) / p.N₁) (0, 0)).1 * p.N₂ + (d * p.N₁ + b) % p.N₁) [])
      then (1 : ℤ) else 0 := by
    dsimp only [matQOf, buildQ, p] at hidx_lt ⊢
    rw [List.getD_eq_getElem _ _ (by simp [hidx_lt])]
    simp only [List.getElem_zipWith, List.getElem_map, List.getElem_range]
  rw [hgetQ, mul_add_div_eq hb1, mul_add_mod_eq hb1, hcm, hbv]
  simp only [hb, decide_true, Bool.true_and]

private theorem bulkCountsOf_eq_map (x : SymAndThrInstance) :
    bulkCountsOf x = (List.range ((evalParamsOf x).N₁ * (evalParamsOf x).N₂)).map fun k =>
      ((rectMatMul (matMulInputOf x)).getD
        ((k / (evalParamsOf x).N₂) * (evalParamsOf x).N₁ + k % (evalParamsOf x).N₂) 0).toNat := by
  let p := evalParamsOf x
  let inp := matMulInputOf x
  have hN2_le : p.N₂ ≤ p.N₁ := evalParams_N2_le_N1 x
  have hrm_len : (rectMatMul inp).length = p.N₁ * p.N₁ := length_rectMatMul inp
  let f1 (a b : ℕ) : ℤ × ℕ := ((rectMatMul inp).getD (a * p.N₁ + b) 0, a * p.N₁ + b)
  let f2 (a b : ℕ) : ℕ := ((rectMatMul inp).getD (a * p.N₁ + b) 0).toNat
  have hzip : List.zipWith Prod.mk (rectMatMul inp) (List.range (p.N₁ * p.N₁)) =
      (List.range (p.N₁ * p.N₁)).map fun idx => f1 (idx / p.N₁) (idx % p.N₁) :=
    List.ext_getElem (by simp [hrm_len]) fun idx h1 h2 => by
      have hi : idx < (rectMatMul inp).length := by simpa [hrm_len] using h2
      simp only [List.getElem_zipWith, List.getElem_map, List.getElem_range, f1, div_mul_add_mod,
        List.getD_eq_getElem _ _ hi]
  dsimp only [bulkCountsOf, buildBulkCounts]
  change (((List.zipWith Prod.mk (rectMatMul inp) (List.range (p.N₁ * p.N₁))).filter
    fun q => decide (q.2 % p.N₁ < p.N₂)).map fun q => q.1.toNat) =
    (List.range (p.N₁ * p.N₂)).map fun k => f2 (k / p.N₂) (k % p.N₂)
  rw [hzip, map_range_mul_eq_flatMap p.N₁ p.N₁ f1, map_range_mul_eq_flatMap p.N₁ p.N₂ f2,
    List.filter_flatMap, List.map_flatMap]
  refine List.flatMap_congr fun a _ => ?_
  rw [List.filter_map, List.map_map]
  have hfilt : (List.range p.N₁).filter (fun b => decide ((a * p.N₁ + b) % p.N₁ < p.N₂)) =
      List.range p.N₂ := by
    conv_lhs =>
      arg 2
      rw [show p.N₁ = p.N₂ + (p.N₁ - p.N₂) by omega, List.range_add]
    rw [List.filter_append]
    have h1 : (List.range p.N₂).filter (fun b => decide ((a * p.N₁ + b) % p.N₁ < p.N₂)) =
        List.range p.N₂ := List.filter_eq_self.mpr fun b hb => by
      have hb' := List.mem_range.mp hb
      rw [mul_add_mod_eq (lt_of_lt_of_le hb' hN2_le)]
      simp [hb']
    have h2 : ((List.range (p.N₁ - p.N₂)).map (p.N₂ + ·)).filter
        (fun b => decide ((a * p.N₁ + b) % p.N₁ < p.N₂)) = [] :=
      List.filter_eq_nil_iff.mpr fun b hb => by
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hb
        have hd' := List.mem_range.mp hd
        rw [mul_add_mod_eq (by omega : p.N₂ + d < p.N₁)]
        simp
    rw [h1, h2, List.append_nil]
  simp only [Function.comp_def, f1, f2, hfilt]

private theorem matPQ_gate_sum_eq (x : SymAndThrInstance)
    (hvalid : ∀ g ∈ x.gates, ∀ L ∈ g, L.weights.length ≤ x.n)
    {a b j : ℕ} (ha : a < (evalParamsOf x).N₁) (hb : b < (evalParamsOf x).N₂)
    (hj : j < x.gates.length) :
    let p := evalParamsOf x
    let ltfs := ltfMetaFrom 0 x.gates
    let inp := matMulInputOf x
    (((List.range (p.B ^ (x.gates.getD j []).length)).map (colOff p.B x.gates j + ·)).map
      fun d => inp.A.getD (a * p.dIn + d) 0 * inp.B.getD (d * p.N₁ + b) 0).sum =
    ↑((decide (∀ r : Fin x.gates[j].length,
      betaSpec p ltfs (gateLtfOff x.gates j + r.val) b ≤
        bktOfA p ltfs (gateLtfOff x.gates j + r.val) a)).toNat) := by
  intro p ltfs inp
  have hB_pos := evalParams_B_pos x
  have hmlen : ltfs.length = p.lTot :=
    (length_ltfMetaFrom 0 x.gates).trans (evalParams_lTot x).symm
  obtain ⟨_, hP⟩ := buildP_spec x hvalid
  obtain ⟨_, hQ⟩ := buildQ_spec x hvalid
  rw [List.getD_eq_getElem _ _ hj, List.map_map]
  set αvec := (List.range x.gates[j].length).map fun r => bktOfA p ltfs (gateLtfOff x.gates j + r) a
  set βvec := (List.range x.gates[j].length).map fun r =>
    betaSpec p ltfs (gateLtfOff x.gates j + r) b
  have hα_lt : ∀ d ∈ αvec, d < p.B := fun d hd => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hd
    obtain ⟨ht, _⟩ := ltfMetaFrom_fwd x.gates 0 j hj r (List.mem_range.mp hr)
    have hp_lt := posOfA_lt x hvalid (hmlen ▸ ht) ha
    dsimp only [bktOfA]
    refine Nat.div_lt_of_lt_mul ?_
    rw [Nat.mul_comm]
    exact lt_of_lt_of_le hp_lt (evalParams_N1_le_B_mul_bucketSz x)
  have hσ₀ : baseBEncode p.B αvec < p.B ^ x.gates[j].length := by
    have hlen : αvec.length = x.gates[j].length := by simp [αvec]
    rw [← hlen]
    exact baseBEncode_lt hB_pos hα_lt
  have hterm : ((List.range (p.B ^ x.gates[j].length)).map
      ((fun d => inp.A.getD (a * p.dIn + d) 0 * inp.B.getD (d * p.N₁ + b) 0) ∘
        (colOff p.B x.gates j + ·))) =
      (List.range (p.B ^ x.gates[j].length)).map fun σ =>
        if σ = baseBEncode p.B αvec then
          (if checkTupleGe p.B (baseBEncode p.B αvec) βvec then (1 : ℤ) else 0)
        else 0 := by
    refine List.map_congr_left fun σ hσ => ?_
    have hσ' := List.mem_range.mp hσ
    have hPe : inp.A.getD (a * p.dIn + (colOff p.B x.gates j + σ)) 0 =
        if baseBEncode p.B αvec = σ then 1 else 0 := hP a ha j hj σ hσ'
    have hQe : inp.B.getD ((colOff p.B x.gates j + σ) * p.N₁ + b) 0 =
        if checkTupleGe p.B σ βvec then 1 else 0 := hQ j hj σ hσ' b hb
    simp only [Function.comp_apply, hPe, hQe]
    by_cases heq : σ = baseBEncode p.B αvec
    · subst heq
      simp
    · simp [heq, Ne.symm heq]
  rw [hterm, List.sum_map_range_ite_eq, ite_eq_left hσ₀]
  have hchk := checkTupleGe_baseBEncode_iff hB_pos
    (by simp [αvec, βvec] : αvec.length = βvec.length) hα_lt
  have hall_iff : (∀ r (hr : r < αvec.length),
        βvec[r]'(by
          simp only [αvec, βvec, List.length_map, List.length_range] at hr ⊢
          exact hr) ≤ αvec[r]'hr) ↔
      (∀ r : Fin x.gates[j].length,
        betaSpec p ltfs (gateLtfOff x.gates j + r.val) b ≤
          bktOfA p ltfs (gateLtfOff x.gates j + r.val) a) :=
    ⟨fun h r => by simpa [αvec, βvec] using h r.val (by simp [αvec]),
     fun h r hr => by simpa [αvec, βvec] using h ⟨r, by simpa [αvec] using hr⟩⟩
  by_cases hcond : ∀ r : Fin x.gates[j].length,
      betaSpec p ltfs (gateLtfOff x.gates j + r.val) b ≤
        bktOfA p ltfs (gateLtfOff x.gates j + r.val) a
  · dsimp only [p, ltfs] at hchk hall_iff hcond ⊢
    simp [hchk.mpr (hall_iff.mpr hcond), hcond]
  · have hc : checkTupleGe p.B (baseBEncode p.B αvec) βvec = false :=
      Bool.eq_false_iff.mpr fun h => hcond (hall_iff.mp (hchk.mp h))
    simp [hc, hcond]

private theorem buildBulkCounts_spec (x : SymAndThrInstance)
    (hvalid : ∀ g ∈ x.gates, ∀ L ∈ g, L.weights.length ≤ x.n) :
    let p := evalParamsOf x
    let ltfs := ltfMetaFrom 0 x.gates
    (bulkCountsOf x).length = 2 ^ x.n ∧
    ∀ a (_ha : a < p.N₁) b (_hb : b < p.N₂),
      ∃ hk : a * p.N₂ + b < (bulkCountsOf x).length,
        (bulkCountsOf x)[a * p.N₂ + b]'hk =
          ∑ j : Fin x.gates.length,
            (decide (∀ r : Fin x.gates[j.val].length,
              betaSpec p ltfs (gateLtfOff x.gates j.val + r.val) b ≤
                bktOfA p ltfs (gateLtfOff x.gates j.val + r.val) a)).toNat := by
  intro p ltfs
  let inp := matMulInputOf x
  have hbulk_eq := bulkCountsOf_eq_map x
  refine ⟨by rw [hbulk_eq, List.length_map, List.length_range, evalParams_N1_mul_N2 x],
    fun a ha b hb => ?_⟩
  have hk : a * p.N₂ + b < (bulkCountsOf x).length := by
    rw [hbulk_eq, List.length_map, List.length_range]
    nlinarith
  refine ⟨hk, ?_⟩
  have hb1 : b < p.N₁ := lt_of_lt_of_le hb (evalParams_N2_le_N1 x)
  have hrm_get : (rectMatMul inp).getD (a * p.N₁ + b) 0 =
      ∑ d : Fin p.dIn, inp.A.getD (a * p.dIn + d.val) 0 * inp.B.getD (d.val * p.N₁ + b) 0 := by
    have h := rectMatMul_eq_mul inp ⟨a, ha⟩ ⟨b, hb1⟩
    dsimp only [inp, matMulInputOf, p] at h ⊢
    rw [List.getD_eq_getElem?_getD, h, Option.getD_some]
    rfl
  have hsum_d : (∑ d : Fin p.dIn, inp.A.getD (a * p.dIn + d.val) 0 *
      inp.B.getD (d.val * p.N₁ + b) 0) =
      ((List.range p.dIn).map fun d =>
        inp.A.getD (a * p.dIn + d) 0 * inp.B.getD (d * p.N₁ + b) 0).sum :=
    (List.sum_map_range p.dIn fun d =>
      inp.A.getD (a * p.dIn + d) 0 * inp.B.getD (d * p.N₁ + b) 0).symm
  have hlist_sum : ((List.range p.dIn).map fun d =>
      inp.A.getD (a * p.dIn + d) 0 * inp.B.getD (d * p.N₁ + b) 0).sum =
      ↑(∑ j : Fin x.gates.length,
        (decide (∀ r : Fin x.gates[j.val].length,
          betaSpec p ltfs (gateLtfOff x.gates j.val + r.val) b ≤
            bktOfA p ltfs (gateLtfOff x.gates j.val + r.val) a)).toNat) := by
    conv_lhs =>
      arg 1
      arg 2
      rw [evalParams_dIn x, range_innerDim_eq_flatMap p.B x.gates]
    rw [List.sum_map_flatMap]
    have hmap_g : (List.range x.gates.length).map (fun j =>
        (((List.range (p.B ^ (x.gates.getD j []).length)).map (colOff p.B x.gates j + ·)).map
          fun d => inp.A.getD (a * p.dIn + d) 0 * inp.B.getD (d * p.N₁ + b) 0).sum) =
        (List.range x.gates.length).map fun j =>
          if hj : j < x.gates.length then
            ↑((decide (∀ r : Fin x.gates[j].length,
              betaSpec p ltfs (gateLtfOff x.gates j + r.val) b ≤
                bktOfA p ltfs (gateLtfOff x.gates j + r.val) a)).toNat)
          else (0 : ℤ) :=
      List.map_congr_left fun j hj => by
        have hj' := List.mem_range.mp hj
        simp only [hj', ↓reduceDIte]
        exact matPQ_gate_sum_eq x hvalid ha hb hj'
    rw [hmap_g, List.sum_map_range, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [j.isLt, ↓reduceDIte]
  rw [List.getElem_of_eq hbulk_eq hk]
  dsimp only [p, ltfs, inp] at hb hrm_get hsum_d hlist_sum ⊢
  simp only [List.getElem_map, List.getElem_range, mul_add_div_eq hb, mul_add_mod_eq hb,
    hrm_get, hsum_d, hlist_sum, Int.toNat_natCast]

/-! #### Stage 3: Boundary candidate pass, histogram counting, and full assembly -/

/-- Check whether `betaVec[r] ≤ bktVec[r]` for all `r < r₀`. -/
@[expose] def checkPrefixGe (r₀ : ℕ) (bktVec betaVec : List ℕ) : Bool :=
  ((bktVec.zip betaVec).take r₀).all fun q => decide (q.2 ≤ q.1)

private theorem checkPrefixGe_eq_true_iff {k r₀ : ℕ} {bktVec betaVec : List ℕ}
    (h1 : bktVec.length = k) (h2 : betaVec.length = k) (hr₀ : r₀ ≤ k) :
    checkPrefixGe r₀ bktVec betaVec = true ↔
      ∀ r (hr : r < r₀), betaVec[r]'(by omega) ≤ bktVec[r]'(by omega) := by
  simp only [checkPrefixGe, List.all_eq_true, decide_eq_true_eq]
  have hlen : ((bktVec.zip betaVec).take r₀).length = r₀ := by simp [h1, h2, hr₀]
  constructor
  · intro hall r hr
    have hmem : (bktVec[r]'(by omega), betaVec[r]'(by omega)) ∈ (bktVec.zip betaVec).take r₀ := by
      have h :=
        List.getElem_mem (l := (bktVec.zip betaVec).take r₀) (n := r) (by rw [hlen]; exact hr)
      simpa only [List.getElem_take, List.getElem_zip] using h
    exact hall _ hmem
  · intro hall q hq
    obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hq
    rw [hlen] at hr
    simpa only [List.getElem_take, List.getElem_zip] using hall r hr

/-- Pre-gathered boundary candidate tuple ready for single-pass filtering. -/
structure BndCand where
  /-- Whether the boundary bucket `β - 1` exists and the candidate position is `< N₁`. -/
  active : Bool
  /-- First constituent LTF index hitting its boundary bucket. -/
  r₀ : ℕ
  /-- Candidate upper-half assignment index. -/
  a : ℕ
  /-- Candidate lower-half assignment index. -/
  b : ℕ
  /-- Bucket-index vector for all constituent LTFs of the candidate's gate at `a`. -/
  bktVec : List ℕ
  /-- Critical-bucket vector for all constituent LTFs of the candidate's gate at `b`. -/
  betaVec : List ℕ
  /-- List of constituent LTF codes of the candidate's gate. -/
  gate : List IntLTFCode
  deriving DecidableEq

/-- Mixed binary/unary structure encoding of `BndCand`. -/
enc_structure encBndCand : BndCand where
  active : encBool, r₀ : encUnary, a : encNat, b : encNat,
  bktVec : (encList encNat), betaVec : (encList encNat), gate : (encList encIntLTFCode)

/-- Pre-gather all `lTot * N₂ * bucketSz` boundary candidate records. -/
@[expose] def buildBndCands (x : SymAndThrInstance) (p : EvalParams) (ltfs : List LtfEntry)
    (sortedABkt : List (AItem × ℕ)) (betaTable : List ℕ)
    (bktVecs betaVecs : List (List ℕ)) : List BndCand :=
  let idxs := List.range (p.lTot * p.N₂ * p.bucketSz)
  let tList := idxs.map fun idx => (idx / p.bucketSz) / p.N₂
  let tbList := idxs.map fun idx => idx / p.bucketSz
  let eList := tList.map fun t => ltfs.getD t defaultLtfEntry
  let βList := tbList.map fun tb => betaTable.getD tb 0
  let posInfo := List.zipWith (fun idx β =>
      let t := (idx / p.bucketSz) / p.N₂
      let off := idx % p.bucketSz
      let pos := (β - 1) * p.bucketSz + off
      (decide (0 < β ∧ pos < p.N₁), t * p.N₁ + pos)) idxs βList
  let aList := (posInfo.map Prod.snd).map fun i => (sortedABkt.getD i (defaultAItem, 0)).1.a
  let bktFor := (List.zipWith (fun a e => a * p.M + e.j) aList eList).map fun i => bktVecs.getD i []
  let betaFor := (List.zipWith (fun e idx => e.j * p.N₂ + (idx / p.bucketSz) % p.N₂) eList idxs).map
    fun i => betaVecs.getD i []
  let gateFor := (eList.map LtfEntry.j).map fun j => x.gates.getD j []
  List.zipWith (fun ((act, b), (e, a)) ((bktVec, betaVec), gate) =>
      (⟨act, e.r, a, b, bktVec, betaVec, gate⟩ : BndCand))
    (List.zipWith Prod.mk
      (List.zipWith (fun pi idx => (pi.1, (idx / p.bucketSz) % p.N₂)) posInfo idxs)
      (List.zipWith Prod.mk eList aList))
    (List.zipWith Prod.mk (List.zipWith Prod.mk bktFor betaFor) gateFor)

/-- Emit `(lowBits n (a * N₂ + b), false)` iff a boundary candidate satisfies its gate. -/
@[expose] def evalBndCand (p : EvalParams) (c : BndCand) : List (List Bool × Bool) :=
  if c.active && checkPrefixGe c.r₀ c.bktVec c.betaVec &&
      c.gate.all (fun L => decide (evalHalfLo p.n₂ L c.b ≤ evalHalfHi p.n₂ L c.a)) then
    [(lowBits p.n (c.a * p.N₂ + c.b), false)]
  else []

/-- Histogram-count boundary hits across all `2 ^ n` inputs via `radixSortLSB`. -/
@[expose] def buildBoundaryCounts (p : EvalParams) (bndHits : List (List Bool × Bool)) : List ℕ :=
  countEmitted 0 (radixSortLSB p.n (bndHits ++ (allMasks p.n).map (·, true)))

/-- Pre-gathered boundary candidate list for `x`. -/
@[expose] def bndCandsOf (x : SymAndThrInstance) : List BndCand :=
  buildBndCands x (evalParamsOf x) (ltfMetaFrom 0 x.gates) (sortedABktOf x) (betaTableOf x)
    (bktVecTableOf x) (betaVecTableOf x)

/-- Filtered boundary hit keys emitted by `evalBndCand` on `bndCandsOf x`. -/
@[expose] def bndHitsOf (x : SymAndThrInstance) : List (List Bool × Bool) :=
  (bndCandsOf x).flatMap (evalBndCand (evalParamsOf x))

/-- Length-`2 ^ x.n` list of boundary-bucket satisfied-AND counts for `x`. -/
@[expose] def boundaryCountsOf (x : SymAndThrInstance) : List ℕ :=
  buildBoundaryCounts (evalParamsOf x) (bndHitsOf x)

/-- Pointwise sum of `bulkCountsOf x` and `boundaryCountsOf x`. -/
@[expose] def fastEval (x : SymAndThrInstance) : List ℕ :=
  List.zipWith (· + ·) (bulkCountsOf x) (boundaryCountsOf x)

theorem buildBndCands_getElem (x : SymAndThrInstance) (p : EvalParams)
    (ltfs : List LtfEntry) (sb : List (AItem × ℕ)) (bt : List ℕ) (bktv betav : List (List ℕ)) :
    let cands := buildBndCands x p ltfs sb bt bktv betav
    cands.length = p.lTot * p.N₂ * p.bucketSz ∧
    ∀ idx (_ : idx < p.lTot * p.N₂ * p.bucketSz),
      let tb := idx / p.bucketSz; let t := tb / p.N₂; let b := tb % p.N₂
      let off := idx % p.bucketSz
      let e := ltfs.getD t defaultLtfEntry
      let β := bt.getD tb 0
      let pos := (β - 1) * p.bucketSz + off
      let a := (sb.getD (t * p.N₁ + pos) (defaultAItem, 0)).1.a
      cands.getD idx ⟨false, 0, 0, 0, [], [], []⟩ =
        ⟨decide (0 < β ∧ pos < p.N₁), e.r, a, b,
          bktv.getD (a * p.M + e.j) [], betav.getD (e.j * p.N₂ + b) [], x.gates.getD e.j []⟩ := by
  intro cands
  have hlen : cands.length = p.lTot * p.N₂ * p.bucketSz := by simp [cands, buildBndCands]
  refine ⟨hlen, fun idx hidx => ?_⟩
  rw [List.getD_eq_getElem _ _ (hlen.symm ▸ hidx)]
  simp only [cands, buildBndCands, List.getElem_zipWith, List.getElem_map, List.getElem_range]

private def bndSpecEmit (x : SymAndThrInstance) (t b off : ℕ) : List (List Bool × Bool) :=
  let p := evalParamsOf x
  let ltfs := ltfMetaFrom 0 x.gates
  let e := ltfs.getD t defaultLtfEntry
  let β := betaSpec p ltfs t b
  let pos := (β - 1) * p.bucketSz + off
  if 0 < β ∧ pos < p.N₁ then
    let a := ((groupSortedA p ltfs t).getD pos defaultAItem).a
    let bktVec := (List.range (x.gates.getD e.j []).length).map fun r =>
      bktOfA p ltfs (gateLtfOff x.gates e.j + r) a
    let betaVec := (List.range (x.gates.getD e.j []).length).map fun r =>
      betaSpec p ltfs (gateLtfOff x.gates e.j + r) b
    if checkPrefixGe e.r bktVec betaVec &&
        (x.gates.getD e.j []).all (fun L => decide (evalHalfLo p.n₂ L b ≤ evalHalfHi p.n₂ L a))
    then [(lowBits p.n (a * p.N₂ + b), false)] else []
  else []

private theorem buildBndHits_entry_eq (x : SymAndThrInstance)
    (hvalid : ∀ g ∈ x.gates, ∀ L ∈ g, L.weights.length ≤ x.n)
    {idx : ℕ} (hidx : idx < (evalParamsOf x).lTot * (evalParamsOf x).N₂ *
      (evalParamsOf x).bucketSz) :
    let p := evalParamsOf x
    evalBndCand p ((bndCandsOf x).getD idx ⟨false, 0, 0, 0, [], [], []⟩) =
      bndSpecEmit x ((idx / p.bucketSz) / p.N₂) ((idx / p.bucketSz) % p.N₂) (idx % p.bucketSz) := by
  intro p
  let ltfs := ltfMetaFrom 0 x.gates
  have hmlen : ltfs.length = p.lTot :=
    (length_ltfMetaFrom 0 x.gates).trans (evalParams_lTot x).symm
  have hcget := (buildBndCands_getElem x p ltfs (sortedABktOf x) (betaTableOf x)
    (bktVecTableOf x) (betaVecTableOf x)).2 idx hidx
  set tb := idx / p.bucketSz
  set t := tb / p.N₂
  set b := tb % p.N₂
  set off := idx % p.bucketSz
  have htb : tb < p.lTot * p.N₂ := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have ht : t < p.lTot := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hb : b < p.N₂ := Nat.mod_lt tb (evalParams_N2_pos x)
  have hβ_gd : (betaTableOf x).getD (idx / (evalParamsOf x).bucketSz) 0 = betaSpec p ltfs t b := by
    change (betaTableOf x).getD tb 0 = betaSpec p ltfs t b
    rw [buildBetaTable_spec x hvalid,
      List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_range]; exact htb),
      List.getElem_map, List.getElem_range]
  dsimp only [bndCandsOf]
  rw [hcget]
  simp only [evalBndCand, bndSpecEmit]
  rw [hβ_gd]
  change (if (decide (0 < betaSpec p ltfs t b ∧
      (betaSpec p ltfs t b - 1) * p.bucketSz + off < p.N₁) && _) && _ then _ else _) =
    if 0 < betaSpec p ltfs t b ∧ (betaSpec p ltfs t b - 1) * p.bucketSz + off < p.N₁ then _ else _
  by_cases hact : 0 < betaSpec p ltfs t b ∧ (betaSpec p ltfs t b - 1) * p.bucketSz + off < p.N₁
  · set pos := (betaSpec p ltfs t b - 1) * p.bucketSz + off
    have hsb_get := sortedABkt_getElem x hvalid ht hact.2
    have hgl := (groupSortedA_spec x hvalid ht).1
    have ha_eq : ((sortedABktOf x).getD (t * p.N₁ + pos) (defaultAItem, 0)).1.a =
        ((groupSortedA p ltfs t).getD pos defaultAItem).a := congrArg (fun r => r.1.a) hsb_get
    set a := ((groupSortedA p ltfs t).getD pos defaultAItem).a
    have ha_lt : a < p.N₁ := by
      dsimp only [a]
      rw [List.getD_eq_getElem _ _ (hgl.symm ▸ hact.2)]
      exact ((groupSortedA_spec x hvalid ht).2.2.1 _ (List.getElem_mem _)).2.2.2.1
    have htm : t < ltfs.length := hmlen.symm ▸ ht
    have hjm : (ltfs.getD t defaultLtfEntry).j < p.M := by
      obtain ⟨_, hj, _, _, _⟩ := ltfMetaFrom_rev x.gates 0 t htm
      rw [List.getD_eq_getElem _ _ htm, evalParams_M x]
      simpa only [Nat.sub_zero] using hj
    have hbkt_gd : (bktVecTableOf x).getD (a * p.M + (ltfs.getD t defaultLtfEntry).j) [] =
        (List.range (x.gates.getD (ltfs.getD t defaultLtfEntry).j []).length).map fun r =>
          bktOfA p ltfs (gateLtfOff x.gates (ltfs.getD t defaultLtfEntry).j + r) a := by
      rw [buildBktVecTable_spec x hvalid,
        List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_range]; nlinarith),
        List.getElem_map, List.getElem_range, mul_add_div_eq hjm, mul_add_mod_eq hjm]
    have hbeta_gd : (betaVecTableOf x).getD ((ltfs.getD t defaultLtfEntry).j * p.N₂ + b) [] =
        (List.range (x.gates.getD (ltfs.getD t defaultLtfEntry).j []).length).map fun r =>
          betaSpec p ltfs (gateLtfOff x.gates (ltfs.getD t defaultLtfEntry).j + r) b := by
      rw [buildBetaVecTable_spec x hvalid,
        List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_range]; nlinarith),
        List.getElem_map, List.getElem_range, mul_add_div_eq hb, mul_add_mod_eq hb]
    dsimp only [p, ltfs, pos, a, tb, t, b, off] at hact ha_eq hbkt_gd hbeta_gd ⊢
    rw [decide_eq_true hact, ite_eq_left hact, Bool.true_and, ha_eq, hbkt_gd, hbeta_gd]
  · dsimp only [p, ltfs, tb, t, b, off] at hact ⊢
    rw [decide_eq_false hact, ite_eq_right hact, Bool.false_and, Bool.false_and]
    rfl

private theorem buildBndHits_eq (x : SymAndThrInstance)
    (hvalid : ∀ g ∈ x.gates, ∀ L ∈ g, L.weights.length ≤ x.n) :
    bndHitsOf x = (List.range ((evalParamsOf x).lTot * (evalParamsOf x).N₂ *
        (evalParamsOf x).bucketSz)).flatMap fun idx =>
      bndSpecEmit x ((idx / (evalParamsOf x).bucketSz) / (evalParamsOf x).N₂)
        ((idx / (evalParamsOf x).bucketSz) % (evalParamsOf x).N₂)
        (idx % (evalParamsOf x).bucketSz) := by
  let p := evalParamsOf x
  have hclen := (buildBndCands_getElem x p (ltfMetaFrom 0 x.gates) (sortedABktOf x)
    (betaTableOf x) (bktVecTableOf x) (betaVecTableOf x)).1
  have hcm : bndCandsOf x = (List.range (p.lTot * p.N₂ * p.bucketSz)).map fun idx =>
      (bndCandsOf x).getD idx ⟨false, 0, 0, 0, [], [], []⟩ :=
    List.ext_getElem (by rw [List.length_map, List.length_range]; exact hclen) fun i hi _ => by
      simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ hi]
  dsimp only [bndHitsOf]
  conv_lhs => rw [hcm, List.flatMap_map]
  exact List.flatMap_congr fun idx hidx => buildBndHits_entry_eq x hvalid (List.mem_range.mp hidx)

private theorem bndSpecEmit_key_iff (x : SymAndThrInstance)
    (hvalid : ∀ g ∈ x.gates, ∀ L ∈ g, L.weights.length ≤ x.n)
    {a b t b' off : ℕ} (ha : a < (evalParamsOf x).N₁) (hb : b < (evalParamsOf x).N₂)
    (ht : t < (evalParamsOf x).lTot) (hb' : b' < (evalParamsOf x).N₂)
    (hoff : off < (evalParamsOf x).bucketSz)
    (hact : 0 < betaSpec (evalParamsOf x) (ltfMetaFrom 0 x.gates) t b' ∧
      (betaSpec (evalParamsOf x) (ltfMetaFrom 0 x.gates) t b' - 1) * (evalParamsOf x).bucketSz +
        off < (evalParamsOf x).N₁) :
    let p := evalParamsOf x
    let ltfs := ltfMetaFrom 0 x.gates
    let pos := (betaSpec p ltfs t b' - 1) * p.bucketSz + off
    let a' := ((groupSortedA p ltfs t).getD pos defaultAItem).a
    (evalBits p.n (lowBits p.n (a' * p.N₂ + b')) == a * p.N₂ + b) = true ↔
      b' = b ∧ off = posOfA p ltfs t a % p.bucketSz ∧
      bktOfA p ltfs t a + 1 = betaSpec p ltfs t b := by
  intro p ltfs pos a'
  have hgl := (groupSortedA_spec x hvalid ht).1
  have ha'_lt : a' < p.N₁ := by
    dsimp only [a']
    rw [List.getD_eq_getElem _ _ (hgl.symm ▸ hact.2)]
    exact ((groupSortedA_spec x hvalid ht).2.2.1 _ (List.getElem_mem _)).2.2.2.1
  have hk'_lt : a' * p.N₂ + b' < 2 ^ p.n := by
    rw [evalParams_n x, ← evalParams_N1_mul_N2 x]
    nlinarith
  rw [evalBits_lowBits p.n _ hk'_lt, beq_iff_eq, pair_key_eq_iff hb' hb]
  constructor
  · rintro ⟨ha_eq, rfl⟩
    have hpos_eq : pos = posOfA p ltfs t a :=
      (posOfA_spec x hvalid ht ha).2 pos (hgl.symm ▸ hact.2)
        (by rw [← List.getD_eq_getElem _ _ (hgl.symm ▸ hact.2)]; exact ha_eq)
    refine ⟨rfl, by rw [← hpos_eq, mul_add_mod_eq hoff], ?_⟩
    dsimp only [bktOfA]
    rw [← hpos_eq, mul_add_div_eq hoff]
    dsimp only [p, ltfs] at hact ⊢; omega
  · rintro ⟨hb_eq, ho, hβ_eq⟩
    have hpos_eq : pos = posOfA p ltfs t a := by
      dsimp only [pos]
      rw [hb_eq, ← hβ_eq, Nat.add_sub_cancel, ho]
      exact div_mul_add_mod _ _
    have hlt_g : pos < (groupSortedA p ltfs t).length := hgl.symm ▸ hact.2
    have ha_eq : a' = a := by
      dsimp only [a']
      rw [List.getD_eq_getElem _ _ hlt_g]
      simpa only [hpos_eq] using (posOfA_spec x hvalid ht ha).1
    exact ⟨ha_eq, hb_eq⟩

private theorem bndSpecEmit_cond_iff (x : SymAndThrInstance) {t a' b' : ℕ}
    (ht : t < (evalParamsOf x).lTot) :
    let p := evalParamsOf x
    let ltfs := ltfMetaFrom 0 x.gates
    let e := ltfs.getD t defaultLtfEntry
    (checkPrefixGe e.r
        ((List.range (x.gates.getD e.j []).length).map fun r =>
          bktOfA p ltfs (gateLtfOff x.gates e.j + r) a')
        ((List.range (x.gates.getD e.j []).length).map fun r =>
          betaSpec p ltfs (gateLtfOff x.gates e.j + r) b') &&
      (x.gates.getD e.j []).all (fun L => decide (evalHalfLo p.n₂ L b' ≤ evalHalfHi p.n₂ L a'))) =
      true ↔
    (∀ r (_hr : r < e.r), betaSpec p ltfs (gateLtfOff x.gates e.j + r) b' ≤
      bktOfA p ltfs (gateLtfOff x.gates e.j + r) a') ∧
    (∀ L ∈ x.gates.getD e.j [], evalHalfLo p.n₂ L b' ≤ evalHalfHi p.n₂ L a') := by
  intro p ltfs e
  have hmlen : ltfs.length = p.lTot :=
    (length_ltfMetaFrom 0 x.gates).trans (evalParams_lTot x).symm
  have htm : t < ltfs.length := hmlen.symm ▸ ht
  obtain ⟨_, hgj, hgr, _, _⟩ := ltfMetaFrom_rev x.gates 0 t htm
  simp only [Nat.sub_zero] at hgj hgr
  have he_r : e.r < (x.gates.getD e.j []).length := by
    dsimp only [e]
    rw [List.getD_eq_getElem _ _ htm, List.getD_eq_getElem _ _ hgj]
    exact hgr
  rw [Bool.and_eq_true, checkPrefixGe_eq_true_iff (by simp) (by simp) he_r.le, List.all_eq_true]
  simp only [decide_eq_true_eq, List.getElem_map, List.getElem_range]

private theorem bndSpecEmit_filter_length (x : SymAndThrInstance)
    (hvalid : ∀ g ∈ x.gates, ∀ L ∈ g, L.weights.length ≤ x.n)
    {a b t b' off : ℕ} (ha : a < (evalParamsOf x).N₁) (hb : b < (evalParamsOf x).N₂)
    (ht : t < (evalParamsOf x).lTot) (hb' : b' < (evalParamsOf x).N₂)
    (hoff : off < (evalParamsOf x).bucketSz) :
    let p := evalParamsOf x
    let ltfs := ltfMetaFrom 0 x.gates
    let e := ltfs.getD t defaultLtfEntry
    ((bndSpecEmit x t b' off).filter fun q => evalBits p.n q.1 == a * p.N₂ + b).length =
    if off = posOfA p ltfs t a % p.bucketSz then
      if b' = b then
        (decide ((∀ r (_hr : r < e.r), betaSpec p ltfs (gateLtfOff x.gates e.j + r) b ≤
            bktOfA p ltfs (gateLtfOff x.gates e.j + r) a) ∧
          bktOfA p ltfs t a + 1 = betaSpec p ltfs t b ∧
          (∀ L ∈ x.gates.getD e.j [], evalHalfLo p.n₂ L b ≤ evalHalfHi p.n₂ L a))).toNat
      else 0
    else 0 := by
  intro p ltfs e
  let β := betaSpec p ltfs t b'
  let pos := (β - 1) * p.bucketSz + off
  let a' := ((groupSortedA p ltfs t).getD pos defaultAItem).a
  let cond : Bool :=
    checkPrefixGe e.r
      ((List.range (x.gates.getD e.j []).length).map fun r =>
        bktOfA p ltfs (gateLtfOff x.gates e.j + r) a')
      ((List.range (x.gates.getD e.j []).length).map fun r =>
        betaSpec p ltfs (gateLtfOff x.gates e.j + r) b') &&
    (x.gates.getD e.j []).all (fun L => decide (evalHalfLo p.n₂ L b' ≤ evalHalfHi p.n₂ L a'))
  have hpos_of_eq (hb_eq : b' = b) (ho : off = posOfA p ltfs t a % p.bucketSz)
      (hβ_eq : bktOfA p ltfs t a + 1 = betaSpec p ltfs t b) : pos = posOfA p ltfs t a := by
    dsimp only [pos, β]
    rw [hb_eq, ← hβ_eq, Nat.add_sub_cancel, ho]
    exact div_mul_add_mod _ _
  have hzero {P : Prop} [Decidable P] (h : off = posOfA p ltfs t a % p.bucketSz → b' = b → ¬ P) :
      0 = if off = posOfA p ltfs t a % p.bucketSz then if b' = b then (decide P).toNat else 0
        else 0 := by
    split_ifs with ho hb_eq
    · simp only [decide_eq_false (h ho hb_eq), Bool.toNat_false]
    · rfl
    · rfl
  change ((if 0 < β ∧ pos < p.N₁ then
      if cond then [(lowBits p.n (a' * p.N₂ + b'), false)] else [] else []).filter _).length = _
  by_cases hact : 0 < β ∧ pos < p.N₁
  · rw [ite_eq_left hact]
    have hkm_iff := bndSpecEmit_key_iff x hvalid ha hb ht hb' hoff hact
    have ha_of_eq (hb_eq : b' = b) (ho : off = posOfA p ltfs t a % p.bucketSz)
        (hβ_eq : bktOfA p ltfs t a + 1 = betaSpec p ltfs t b) : a' = a := by
      have hgl := (groupSortedA_spec x hvalid ht).1
      dsimp only [a']
      rw [List.getD_eq_getElem _ _ (hgl.symm ▸ hact.2)]
      simpa only [hpos_of_eq hb_eq ho hβ_eq] using (posOfA_spec x hvalid ht ha).1
    have hchk_iff := bndSpecEmit_cond_iff x (a' := a') (b' := b') ht
    cases hcond : cond
    · simp only [Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.length_nil]
      exact hzero fun ho hb_eq ⟨hpre, hβ_eq, hall⟩ =>
        have ha_eq := ha_of_eq hb_eq ho hβ_eq
        Bool.false_ne_true (hcond ▸ hchk_iff.mpr ⟨ha_eq ▸ hb_eq ▸ hpre, ha_eq ▸ hb_eq ▸ hall⟩)
    · simp only [↓reduceIte, List.filter_cons, List.filter_nil]
      cases hkm : (evalBits p.n (lowBits p.n (a' * p.N₂ + b')) == a * p.N₂ + b)
      · simp only [Bool.false_eq_true, ↓reduceIte, List.length_nil]
        exact hzero fun ho hb_eq hgp =>
          Bool.false_ne_true (hkm ▸ hkm_iff.mpr ⟨hb_eq, ho, hgp.2.1⟩)
      · obtain ⟨hb_eq, ho, hβ_eq⟩ := hkm_iff.mp hkm
        have ha_eq := ha_of_eq hb_eq ho hβ_eq
        obtain ⟨hpre, hall⟩ := hchk_iff.mp hcond
        rw [ha_eq, hb_eq] at hpre hall
        dsimp only [p, ltfs, e] at hpre hβ_eq hall ⊢
        simp only [↓reduceIte, List.length_singleton, ite_eq_left ho, ite_eq_left hb_eq,
          decide_eq_true (And.intro hpre (And.intro hβ_eq hall)), Bool.toNat_true]
  · rw [ite_eq_right hact]
    simp only [List.filter_nil, List.length_nil]
    refine hzero fun ho hb_eq ⟨_, hβ_eq, _⟩ => hact ⟨?_,
      hpos_of_eq hb_eq ho hβ_eq ▸ posOfA_lt x hvalid ht ha⟩
    dsimp only [β]
    rw [hb_eq]
    omega

private theorem list_sum_flatMap {α β : Type*} [AddCommMonoid β] (l : List α) (f : α → List β) :
    (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
  simpa only [List.map_id] using List.sum_map_flatMap l f id

private theorem bndHit_group_count (x : SymAndThrInstance)
    (hvalid : ∀ g ∈ x.gates, ∀ L ∈ g, L.weights.length ≤ x.n)
    {a b t : ℕ} (ha : a < (evalParamsOf x).N₁) (hb : b < (evalParamsOf x).N₂)
    (ht : t < (evalParamsOf x).lTot) :
    let p := evalParamsOf x
    let ltfs := ltfMetaFrom 0 x.gates
    let e := ltfs.getD t defaultLtfEntry
    ((List.range p.N₂).flatMap fun b' =>
      (List.range p.bucketSz).map fun off =>
        ((bndSpecEmit x t b' off).filter fun q => evalBits p.n q.1 == a * p.N₂ + b).length).sum =
    (decide (
      (∀ r (_hr : r < e.r), betaSpec p ltfs (gateLtfOff x.gates e.j + r) b ≤
        bktOfA p ltfs (gateLtfOff x.gates e.j + r) a) ∧
      bktOfA p ltfs t a + 1 = betaSpec p ltfs t b ∧
      (∀ L ∈ x.gates.getD e.j [], evalHalfLo p.n₂ L b ≤ evalHalfHi p.n₂ L a))).toNat := by
  intro p ltfs e
  rw [list_sum_flatMap]
  have houter : (List.range p.N₂).map (fun b' =>
      ((List.range p.bucketSz).map fun off =>
        ((bndSpecEmit x t b' off).filter fun q => evalBits p.n q.1 == a * p.N₂ + b).length).sum) =
      (List.range p.N₂).map fun b' =>
        if b' = b then
          (decide ((∀ r (_hr : r < e.r), betaSpec p ltfs (gateLtfOff x.gates e.j + r) b ≤
              bktOfA p ltfs (gateLtfOff x.gates e.j + r) a) ∧
            bktOfA p ltfs t a + 1 = betaSpec p ltfs t b ∧
            (∀ L ∈ x.gates.getD e.j [], evalHalfLo p.n₂ L b ≤ evalHalfHi p.n₂ L a))).toNat
        else 0 := by
    refine List.map_congr_left fun b' hb' => ?_
    have hcongr := List.map_congr_left fun off hoff =>
      bndSpecEmit_filter_length x hvalid ha hb ht (List.mem_range.mp hb') (List.mem_range.mp hoff)
    rw [hcongr, List.sum_map_range_ite_eq, ite_eq_left (Nat.mod_lt _ (evalParams_bucketSz_pos x))]
  rw [houter, List.sum_map_range_ite_eq, ite_eq_left hb]

private theorem fin_ltf_sum_eq_sigma_gates (x : SymAndThrInstance) (a b : ℕ) :
    let p := evalParamsOf x
    let ltfs := ltfMetaFrom 0 x.gates
    (∑ t : Fin p.lTot,
      let e := ltfs.getD t.val defaultLtfEntry
      (decide (
        (∀ r (_hr : r < e.r), betaSpec p ltfs (gateLtfOff x.gates e.j + r) b ≤
          bktOfA p ltfs (gateLtfOff x.gates e.j + r) a) ∧
        bktOfA p ltfs t.val a + 1 = betaSpec p ltfs t.val b ∧
        (∀ L ∈ x.gates.getD e.j [], evalHalfLo p.n₂ L b ≤ evalHalfHi p.n₂ L a))).toNat) =
    ∑ j : Fin x.gates.length, ∑ r₀ : Fin x.gates[j.val].length,
      (decide (
        (∀ r < r₀, betaSpec p ltfs (gateLtfOff x.gates j.val + r.val) b ≤
          bktOfA p ltfs (gateLtfOff x.gates j.val + r.val) a) ∧
        bktOfA p ltfs (gateLtfOff x.gates j.val + r₀.val) a + 1 =
          betaSpec p ltfs (gateLtfOff x.gates j.val + r₀.val) b ∧
        (∀ r : Fin x.gates[j.val].length,
          evalHalfLo p.n₂ x.gates[j.val][r.val] b ≤
            evalHalfHi p.n₂ x.gates[j.val][r.val] a))).toNat := by
  intro p ltfs
  have hmlen : ltfs.length = p.lTot :=
    (length_ltfMetaFrom 0 x.gates).trans (evalParams_lTot x).symm
  refine Eq.trans ?_ (Finset.sum_sigma' Finset.univ
    (fun j : Fin x.gates.length => (Finset.univ : Finset (Fin x.gates[j.val].length)))
    (fun j r₀ =>
      (decide (
        (∀ r < r₀, betaSpec p ltfs (gateLtfOff x.gates j.val + r.val) b ≤
          bktOfA p ltfs (gateLtfOff x.gates j.val + r.val) a) ∧
        bktOfA p ltfs (gateLtfOff x.gates j.val + r₀.val) a + 1 =
          betaSpec p ltfs (gateLtfOff x.gates j.val + r₀.val) b ∧
        (∀ r : Fin x.gates[j.val].length,
          evalHalfLo p.n₂ x.gates[j.val][r.val] b ≤
            evalHalfHi p.n₂ x.gates[j.val][r.val] a))).toNat)).symm
  refine Finset.sum_bij
    (fun (t : Fin p.lTot) _ =>
      have htm : t.val < ltfs.length := hmlen.symm ▸ t.isLt
      let h := ltfMetaFrom_rev x.gates 0 t.val htm
      (⟨⟨(ltfs[t.val]'htm).j, by simpa using h.2.1⟩,
        ⟨(ltfs[t.val]'htm).r, by simpa using h.2.2.1⟩⟩ :
        Σ j : Fin x.gates.length, Fin x.gates[j.val].length))
    (fun _ _ => Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
    (fun t₁ _ t₂ _ heq => by
      have h1 : t₁.val < ltfs.length := hmlen.symm ▸ t₁.isLt
      have h2 : t₂.val < ltfs.length := hmlen.symm ▸ t₂.isLt
      obtain ⟨_, _, _, _, ht1⟩ := ltfMetaFrom_rev x.gates 0 t₁.val h1
      obtain ⟨_, _, _, _, ht2⟩ := ltfMetaFrom_rev x.gates 0 t₂.val h2
      simp only [Nat.sub_zero] at ht1 ht2
      have hj_eq : (ltfs[t₁.val]'h1).j = (ltfs[t₂.val]'h2).j := congrArg (fun s => s.1.val) heq
      have hr_eq : (ltfs[t₁.val]'h1).r = (ltfs[t₂.val]'h2).r := congrArg (fun s => s.2.val) heq
      exact Fin.ext (by rw [ht1, ht2, hj_eq, hr_eq]))
    (fun ⟨j, r₀⟩ _ => by
      obtain ⟨ht, hget⟩ := ltfMetaFrom_fwd x.gates 0 j.val j.isLt r₀.val r₀.isLt
      refine ⟨⟨gateLtfOff x.gates j.val + r₀.val, hmlen ▸ ht⟩, Finset.mem_univ _, ?_⟩
      dsimp only [ltfs]
      exact Sigma.ext (Fin.ext (by simp [hget]))
        ((Fin.heq_ext_iff (by simp [hget])).mpr (by simp [hget])))
    (fun t _ => by
      have htm : t.val < ltfs.length := hmlen.symm ▸ t.isLt
      obtain ⟨_, hj, hr, _, ht_eq⟩ := ltfMetaFrom_rev x.gates 0 t.val htm
      simp only [Nat.sub_zero] at hj hr ht_eq
      simp only [List.getD_eq_getElem _ _ htm]
      congr 1
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      refine ⟨fun ⟨h1, h2, h3⟩ => ⟨fun r hlt => h1 r.val hlt, ?_, fun r => ?_⟩,
        fun ⟨h1, h2, h3⟩ => ⟨fun r hlt => h1 ⟨r, lt_trans hlt hr⟩ hlt, ?_, fun L hL => ?_⟩⟩
      · dsimp only [ltfs] at h2 ⊢; rwa [← ht_eq]
      · exact h3 _ (by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem r.isLt)
      · dsimp only [ltfs] at h2 ⊢; rwa [ht_eq]
      · rw [List.getD_eq_getElem _ _ hj] at hL
        obtain ⟨r, hr', rfl⟩ := List.getElem_of_mem hL
        exact h3 ⟨r, hr'⟩)

private theorem buildBoundaryCounts_spec (x : SymAndThrInstance)
    (hvalid : ∀ g ∈ x.gates, ∀ L ∈ g, L.weights.length ≤ x.n) :
    let p := evalParamsOf x
    let ltfs := ltfMetaFrom 0 x.gates
    (boundaryCountsOf x).length = 2 ^ x.n ∧
    ∀ a (_ha : a < p.N₁) b (_hb : b < p.N₂),
      ∃ hk : a * p.N₂ + b < (boundaryCountsOf x).length,
        (boundaryCountsOf x)[a * p.N₂ + b]'hk =
          ∑ j : Fin x.gates.length, ∑ r₀ : Fin x.gates[j.val].length,
            (decide (
              (∀ r < r₀, betaSpec p ltfs (gateLtfOff x.gates j.val + r.val) b ≤
                bktOfA p ltfs (gateLtfOff x.gates j.val + r.val) a) ∧
              bktOfA p ltfs (gateLtfOff x.gates j.val + r₀.val) a + 1 =
                betaSpec p ltfs (gateLtfOff x.gates j.val + r₀.val) b ∧
              (∀ r : Fin x.gates[j.val].length,
                evalHalfLo p.n₂ x.gates[j.val][r.val] b ≤
                  evalHalfHi p.n₂ x.gates[j.val][r.val] a))).toNat := by
  intro p ltfs
  have hhits := buildBndHits_eq x hvalid
  have hfalse : ∀ q ∈ bndHitsOf x, q.2 = false := fun q hq => by
    rw [hhits, List.mem_flatMap] at hq
    obtain ⟨_, _, hq2⟩ := hq
    dsimp only [bndSpecEmit] at hq2
    split_ifs at hq2
    · obtain rfl := List.mem_singleton.mp hq2; rfl
    · simp at hq2
    · simp at hq2
  have hbnd_eq : boundaryCountsOf x = (List.range (2 ^ x.n)).map fun k =>
      ((bndHitsOf x).filter fun q => evalBits p.n q.1 == k).length := by
    dsimp only [boundaryCountsOf, buildBoundaryCounts]
    have h := countEmitted_radixSortLSB_hits p.n (bndHitsOf x) hfalse
    rw [evalParams_n x] at h ⊢
    exact h
  refine ⟨by rw [hbnd_eq]; simp, fun a ha b hb => ?_⟩
  have hk_lt : a * p.N₂ + b < 2 ^ x.n := by rw [← evalParams_N1_mul_N2 x]; nlinarith
  have hk_bnd : a * p.N₂ + b < (boundaryCountsOf x).length := by rw [hbnd_eq]; simp [hk_lt]
  refine ⟨hk_bnd, ?_⟩
  rw [List.getElem_of_eq hbnd_eq hk_bnd, List.getElem_map, List.getElem_range,
    ← fin_ltf_sum_eq_sigma_gates]
  rw [hhits, List.filter_flatMap, List.length_flatMap]
  have hflat_sum : ((List.range (p.lTot * p.N₂ * p.bucketSz)).map fun idx =>
      ((bndSpecEmit x ((idx / p.bucketSz) / p.N₂) ((idx / p.bucketSz) % p.N₂)
        (idx % p.bucketSz)).filter fun q => evalBits p.n q.1 == a * p.N₂ + b).length).sum =
      ((List.range p.lTot).map fun t =>
        let e := ltfs.getD t defaultLtfEntry
        (decide (
          (∀ r (_hr : r < e.r), betaSpec p ltfs (gateLtfOff x.gates e.j + r) b ≤
            bktOfA p ltfs (gateLtfOff x.gates e.j + r) a) ∧
          bktOfA p ltfs t a + 1 = betaSpec p ltfs t b ∧
          (∀ L ∈ x.gates.getD e.j [],
            evalHalfLo p.n₂ L b ≤ evalHalfHi p.n₂ L a))).toNat).sum := by
    rw [map_range_mul_eq_flatMap (p.lTot * p.N₂) p.bucketSz
          (fun tb off => ((bndSpecEmit x (tb / p.N₂) (tb % p.N₂) off).filter
            fun q => evalBits p.n q.1 == a * p.N₂ + b).length),
        list_sum_flatMap,
        map_range_mul_eq_flatMap p.lTot p.N₂
          (fun t b' => ((List.range p.bucketSz).map fun off =>
            ((bndSpecEmit x t b' off).filter
              fun q => evalBits p.n q.1 == a * p.N₂ + b).length).sum),
        list_sum_flatMap]
    congr 1
    refine List.map_congr_left fun t ht => ?_
    have h := bndHit_group_count x hvalid ha hb (List.mem_range.mp ht)
    dsimp only at h
    rwa [list_sum_flatMap] at h
  change ((List.range (p.lTot * p.N₂ * p.bucketSz)).map fun idx =>
      ((bndSpecEmit x ((idx / p.bucketSz) / p.N₂) ((idx / p.bucketSz) % p.N₂)
        (idx % p.bucketSz)).filter fun q => evalBits p.n q.1 == a * p.N₂ + b).length).sum = _
  rw [hflat_sum, List.sum_map_range]

private theorem countP_gates_eq_fin_sum (x : SymAndThrInstance)
    (hvalid : ∀ g ∈ x.gates, ∀ L ∈ g, L.weights.length ≤ x.n)
    {k : ℕ} (hk : k < 2 ^ x.n) :
    let p := evalParamsOf x
    x.gates.countP (fun g => g.all fun L =>
      evalIntLTFCode x.n L ((BitString.equivFin x.n).symm ⟨k, hk⟩)) =
    ∑ j : Fin x.gates.length,
      (decide (∀ r : Fin x.gates[j.val].length,
        evalHalfLo p.n₂ x.gates[j.val][r.val] (k % p.N₂) ≤
          evalHalfHi p.n₂ x.gates[j.val][r.val] (k / p.N₂))).toNat := by
  intro p
  rw [List.countP_eq_length_filter]
  have hsum_l : ∀ (l : List (List IntLTFCode)) (q : List IntLTFCode → Bool),
      (l.filter q).length = ∑ j : Fin l.length, (q l[j.val]).toNat := by
    intro l q
    induction l with
    | nil => simp
    | cons g rest ih =>
      rw [List.filter_cons]
      change (if q g = true then g :: List.filter q rest else List.filter q rest).length =
        ∑ j : Fin (rest.length + 1), (q (g :: rest)[j.val]).toNat
      rw [Fin.sum_univ_succ]
      cases hqg : q g <;> simp [hqg, ih, Nat.add_comm]
  rw [hsum_l]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [List.all_eq_true, decide_eq_true_eq]
  have ha_pow : k / p.N₂ < 2 ^ ((x.n + 1) / 2) := by
    rw [← evalParams_n1 x, ← evalParams_N1 x]
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, evalParams_N1_mul_N2 x]; exact hk)
  have hb_pow : k % p.N₂ < 2 ^ (x.n / 2) := by
    rw [← evalParams_n2 x, ← evalParams_N2 x]
    exact Nat.mod_lt k (evalParams_N2_pos x)
  have hkeq' : (⟨(k / p.N₂) * 2 ^ (x.n / 2) + k % p.N₂, by
      rw [← evalParams_n2 x, ← evalParams_N2 x, div_mul_add_mod]; exact hk⟩ :
      Fin (2 ^ x.n)) = ⟨k, hk⟩ :=
    Fin.ext (by dsimp only; rw [← evalParams_n2 x, ← evalParams_N2 x, div_mul_add_mod])
  constructor
  · intro hall r
    have hL := hvalid _ (List.getElem_mem j.isLt) _ (List.getElem_mem r.isLt)
    have hsp := evalIntLTFCode_split_iff hL ha_pow hb_pow
    rw [evalParams_n2 x]
    exact hsp.mp (hkeq'.symm ▸ hall _ (List.getElem_mem r.isLt))
  · intro hall L hL
    obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hL
    have hLw := hvalid _ (List.getElem_mem j.isLt) _ (List.getElem_mem hr)
    have hsp := evalIntLTFCode_split_iff hLw ha_pow hb_pow
    exact hkeq' ▸ hsp.mpr (evalParams_n2 x ▸ hall ⟨r, hr⟩)

theorem fastEval_eq_countList (x : SymAndThrInstance)
    (hvalid : ∀ g ∈ x.gates, ∀ L ∈ g, L.weights.length ≤ x.n) :
    fastEval x = x.countList := by
  let p := evalParamsOf x
  let ltfs := ltfMetaFrom 0 x.gates
  have hmlen : ltfs.length = p.lTot :=
    (length_ltfMetaFrom 0 x.gates).trans (evalParams_lTot x).symm
  obtain ⟨hbulk_len, hbulk_get⟩ := buildBulkCounts_spec x hvalid
  obtain ⟨hbnd_len, hbnd_get⟩ := buildBoundaryCounts_spec x hvalid
  have hlen : (fastEval x).length = 2 ^ x.n := by
    dsimp only [fastEval]
    rw [List.length_zipWith, hbulk_len, hbnd_len, min_self]
  refine List.ext_getElem (by rw [hlen, x.length_countList]) fun k hk1 hk2 => ?_
  have hk_lt : k < 2 ^ x.n := hlen ▸ hk1
  let a := k / p.N₂
  let b := k % p.N₂
  have ha : a < p.N₁ :=
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, evalParams_N1_mul_N2 x]; exact hk_lt)
  have hb : b < p.N₂ := Nat.mod_lt k (evalParams_N2_pos x)
  have hk_eq : k = a * p.N₂ + b := (div_mul_add_mod k p.N₂).symm
  obtain ⟨_, hbg⟩ := hbulk_get a ha b hb
  obtain ⟨_, hbndg⟩ := hbnd_get a ha b hb
  rw [x.getElem_countList k hk2, SymAndThrInstance.count]
  have hfe : (fastEval x)[k]'hk1 =
      (bulkCountsOf x)[k]'(hbulk_len.symm ▸ hk_lt) +
        (boundaryCountsOf x)[k]'(hbnd_len.symm ▸ hk_lt) := by
    simp only [fastEval, List.getElem_zipWith]
  rw [hfe,
    show (bulkCountsOf x)[k]'(hbulk_len.symm ▸ hk_lt) = _ from by simpa only [hk_eq] using hbg,
    show (boundaryCountsOf x)[k]'(hbnd_len.symm ▸ hk_lt) = _ from by simpa only [hk_eq] using hbndg,
    ← Finset.sum_add_distrib, countP_gates_eq_fin_sum x hvalid hk_lt]
  refine Finset.sum_congr rfl fun j _ => ?_
  symm
  refine and_indicator_eq_bulk_add_boundary
    (fun r : Fin x.gates[j.val].length =>
      evalHalfLo p.n₂ x.gates[j.val][r.val] b ≤ evalHalfHi p.n₂ x.gates[j.val][r.val] a)
    (fun r : Fin x.gates[j.val].length =>
      betaSpec p ltfs (gateLtfOff x.gates j.val + r.val) b ≤
        bktOfA p ltfs (gateLtfOff x.gates j.val + r.val) a)
    (fun r : Fin x.gates[j.val].length =>
      bktOfA p ltfs (gateLtfOff x.gates j.val + r.val) a + 1 =
        betaSpec p ltfs (gateLtfOff x.gates j.val + r.val) b)
    (fun r hA => by
      obtain ⟨ht, hget⟩ := ltfMetaFrom_fwd x.gates 0 j.val j.isLt r.val r.isLt
      have hbp := (betaSpec_props x hvalid (hmlen ▸ ht) ha (b := b)).2.1 hA
      rwa [List.getD_eq_getElem _ _ ht, hget, Nat.zero_add] at hbp)
    (fun r hT => by
      by_cases hA : betaSpec p ltfs (gateLtfOff x.gates j.val + r.val) b ≤
          bktOfA p ltfs (gateLtfOff x.gates j.val + r.val) a
      · exact Or.inl hA
      · right
        obtain ⟨ht, hget⟩ := ltfMetaFrom_fwd x.gates 0 j.val j.isLt r.val r.isLt
        have hlt_imp := (betaSpec_props x hvalid (hmlen ▸ ht) ha (b := b)).2.2
        rw [List.getD_eq_getElem _ _ ht, hget, Nat.zero_add] at hlt_imp
        dsimp only at hlt_imp
        dsimp only [p, ltfs] at hA hT
        by_contra hne
        dsimp only [p, ltfs] at hne
        have := hlt_imp (by omega)
        omega)
    (fun r ⟨hA, hC⟩ => by omega)

/-- Verified agreement of `fastEval` with `countList` on the concrete 2-gate `AND_2 ∘ THR` witness.
-/
private example :
    fastEval ⟨3,
      [[⟨[2, -1, 3], 2⟩, ⟨[-2, 2, -1], -1⟩],
       [⟨[1, 1, -2], 0⟩, ⟨[-1, 3, 1], 1⟩]]⟩ = [0, 0, 1, 1, 1, 0, 1, 2] := by
  rw [fastEval_eq_countList _ (by decide)]
  decide

/-! #### Brute-force streaming fallback (`bruteEval`) -/

/-- Bit-list evaluation of an `IntLTFCode` used by the brute-force fallback. -/
@[expose] def evalIntLTFCodeBits (bs : List Bool) (L : IntLTFCode) : Bool :=
  decide (L.threshold ≤ ((L.weights.zip bs).map fun p => if p.2 then p.1 else 0).sum)

/-- Direct streaming all-input evaluator used outside Williams's matrix-multiplication regime. -/
@[expose] def bruteEval (x : SymAndThrInstance) : List ℕ :=
  (allMasks x.n).map fun bs => x.gates.countP fun g => g.all (evalIntLTFCodeBits bs)

private theorem evalIntLTFCodeBits_lowBits {n k : ℕ} (hk : k < 2 ^ n) (L : IntLTFCode) :
    evalIntLTFCodeBits (lowBits n k) L =
      evalIntLTFCode n L ((BitString.equivFin n).symm ⟨k, hk⟩) := by
  dsimp only [evalIntLTFCodeBits, evalIntLTFCode]
  congr 1; apply propext
  suffices h : ((L.weights.zip (lowBits n k)).map fun p => if p.2 then p.1 else 0).sum =
      ∑ i : Fin n,
        if ((BitString.equivFin n).symm ⟨k, hk⟩) i then L.weights.getD i.val 0 else 0 by
    rw [h]
  have hrhs : (∑ i : Fin n,
        if ((BitString.equivFin n).symm ⟨k, hk⟩) i then L.weights.getD i.val 0 else 0) =
      ∑ i ∈ Finset.range n, if k.testBit i then L.weights.getD i 0 else 0 := by
    have h1 : (∑ i : Fin n,
          if ((BitString.equivFin n).symm ⟨k, hk⟩) i then L.weights.getD i.val 0 else 0) =
        ∑ i : Fin n, if k.testBit i.val then L.weights.getD i.val 0 else 0 :=
      Finset.sum_congr rfl fun i _ => by simp [BitString.equivFin_symm_apply]
    rw [h1, Fin.sum_univ_eq_sum_range (fun i => if k.testBit i then L.weights.getD i 0 else 0)]
  rw [sum_zip_bits_eq_range, List.length_zip, length_lowBits, hrhs]
  have hsplit : Finset.range n = Finset.range (min L.weights.length n) ∪
      (Finset.range n \ Finset.range (min L.weights.length n)) :=
    (Finset.union_sdiff_of_subset (Finset.range_mono (Nat.min_le_right _ _))).symm
  rw [hsplit, Finset.sum_union Finset.disjoint_sdiff]
  have htail : ∑ i ∈ Finset.range n \ Finset.range (min L.weights.length n),
      (if k.testBit i then L.weights.getD i 0 else 0) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hi
    simp only [Finset.mem_range] at h1 h2
    rw [List.getD_eq_default _ _ (by omega)]; simp
  rw [htail, add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  have h1 : i < L.weights.length := lt_of_lt_of_le hi' (Nat.min_le_left _ _)
  have h2 : i < n := lt_of_lt_of_le hi' (Nat.min_le_right _ _)
  have hlb : (lowBits n k)[i]'(by rw [length_lowBits]; exact h2) = k.testBit i := by
    have htb := congrArg (·.testBit i) (evalBits_lowBits n k hk)
    rw [testBit_evalBits] at htb
    simpa only [h2, decide_true, Bool.true_and,
      List.getD_eq_getElem (lowBits n k) false (by rw [length_lowBits]; exact h2)] using htb
  have hgd : (L.weights.zip (lowBits n k)).getD i (0, false) = (L.weights[i], k.testBit i) := by
    rw [List.getD_eq_getElem _ _ (by simp [h1, h2]), List.getElem_zip, hlb]
  rw [hgd, List.getD_eq_getElem _ _ h1]

theorem bruteEval_eq_countList (x : SymAndThrInstance) :
    bruteEval x = x.countList := by
  dsimp only [bruteEval, SymAndThrInstance.countList]
  rw [allMasks_eq, List.map_map]
  refine List.ext_getElem (by simp) fun k hk1 hk2 => ?_
  have hk : k < 2 ^ x.n := by simpa using hk1
  simp only [Function.comp_apply, List.getElem_map, List.getElem_range, List.getElem_ofFn,
    SymAndThrInstance.count]
  refine List.countP_congr fun g _ => ?_
  simp only [List.all_eq_true, evalIntLTFCodeBits_lowBits hk]

end Cslib.Circuits.Boolean.SymAnd.ThrEval
