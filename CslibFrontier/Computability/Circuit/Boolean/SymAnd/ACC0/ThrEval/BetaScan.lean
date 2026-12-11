/-
Copyright (c) 2026 Olivia Daniels, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.ThrEval.Buckets
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Stage 1: Batched upper-half bucketing and critical-bucket merge-scan

Pure Stage 1 executable pipeline and correctness proofs for Williams's `SYM ∘ AND_K ∘ THR`
evaluator: radix-sorting upper-half linear sums `u_t(a)` into `B` buckets (`sortedAOf`,
`sortedABktOf`), computing exact critical bucket thresholds `β_t(b)` via merge-scan (`betaSpec`,
`betaRawOf`, `betaTableOf`), and collecting per-gate bucket/threshold tables (`bktVecTableOf`,
`betaVecTableOf`).

## Main definitions

* `Cslib.Circuits.Boolean.SymAnd.ThrEval.sortedAOf`, `.sortedABktOf`, `.bktOfA`: batched
  upper-half sorting and bucket assignment.
* `Cslib.Circuits.Boolean.SymAnd.ThrEval.betaSpec`, `.betaRawOf`, `.betaTableOf`: critical bucket
  threshold specification and merge-scan realization.
* `Cslib.Circuits.Boolean.SymAnd.ThrEval.bktVecTableOf`, `.betaVecTableOf`: grouped per-gate
  bucket and critical-threshold tables.

## Main results

* `Cslib.Circuits.Boolean.SymAnd.ThrEval.betaSpec_props`: bulk soundness and sub-boundary
  completeness of `betaSpec`.
* `Cslib.Circuits.Boolean.SymAnd.ThrEval.buildBetaTable_spec`: exact correctness of `betaTableOf`.
* `Cslib.Circuits.Boolean.SymAnd.ThrEval.buildBktVecTable_spec`, `.buildBetaVecTable_spec`: exact
  correctness of the grouped per-gate tables.
-/

public section

namespace Cslib.Circuits.Boolean.SymAnd.ThrEval

open Finset Cslib.BitString Cslib.Circuits.Boolean Turing.MultiTapeTM

/-! #### Stage 1: Batched sorting of `u_t(a)` and critical bucket merge-scan (`β_t(b)`) -/

/-- Evaluated upper-half LTF record `(t, j, r, a, u_t(a))`. -/
structure AItem where
  /-- Flattened global LTF index. -/
  t : ℕ
  /-- Enclosing AND-gate index. -/
  j : ℕ
  /-- Within-gate LTF index. -/
  r : ℕ
  /-- Upper-half assignment index `a < N₁`. -/
  a : ℕ
  /-- Evaluated upper-half linear sum `evalHalfHi n₂ ltf a`. -/
  u : ℤ
  deriving DecidableEq

/-- Binary/unary structure encoding of `AItem`. -/
enc_structure encAItem : AItem where
  t : encNat, j : encNat, r : encUnary, a : encNat, u : encIntBin

/-- Fallback `AItem` used for out-of-range lookups. -/
@[expose] def defaultAItem : AItem := ⟨0, 0, 0, 0, 0⟩

/-- Keyed list of all `(t, a)` upper-half evaluations ready for `radixSortLSB`. -/
@[expose] def buildAEval (p : EvalParams) (ltfs : List LtfEntry) : List (List Bool × AItem) :=
  let shiftS := p.W + (p.n + 1).size
  let bT := p.lTot.size
  let idxs := List.range (p.lTot * p.N₁)
  let entries := idxs.map fun idx => ltfs.getD (idx / p.N₁) defaultLtfEntry
  List.zipWith (fun e idx =>
    let t := idx / p.N₁
    let a := idx % p.N₁
    let u := evalHalfHi p.n₂ e.ltf a
    (keyBits shiftS u ++ lowBits bT t, ⟨t, e.j, e.r, a, u⟩)) entries idxs

/-- All `(t, a)` records sorted lexicographically by `(t, evalHalfHi)`. -/
@[expose] def buildSortedA (p : EvalParams) (ltfs : List LtfEntry) : List AItem :=
  (radixSortLSB (p.W + (p.n + 1).size + 1 + p.lTot.size) (buildAEval p ltfs)).map Prod.snd

/-- Sorted `(t, a)` records paired with their within-group bucket index. -/
@[expose] def buildSortedABkt (p : EvalParams) (sortedA : List AItem) : List (AItem × ℕ) :=
  List.zipWith (fun item idx => (item, (idx % p.N₁) / p.bucketSz))
    sortedA (List.range (p.lTot * p.N₁))

/-- Sorted `AItem` records belonging to LTF index `t`. -/
@[expose] def groupSortedA (p : EvalParams) (ltfs : List LtfEntry) (t : ℕ) : List AItem :=
  let e := ltfs.getD t defaultLtfEntry
  let shiftS := p.W + (p.n + 1).size
  (radixSortLSB (shiftS + 1) ((List.range p.N₁).map fun a =>
    let u := evalHalfHi p.n₂ e.ltf a
    (keyBits shiftS u, ⟨t, e.j, e.r, a, u⟩))).map Prod.snd

/-- Global radix-sorted list of `AItem` records for `x`. -/
@[expose] def sortedAOf (x : SymAndThrInstance) : List AItem :=
  buildSortedA (evalParamsOf x) (ltfMetaFrom 0 x.gates)

/-- Global radix-sorted `(AItem, bucket)` list for `x`. -/
@[expose] def sortedABktOf (x : SymAndThrInstance) : List (AItem × ℕ) :=
  buildSortedABkt (evalParamsOf x) (sortedAOf x)

private theorem ltf_natAbs_evalHalf_lt (x : SymAndThrInstance)
    (hvalid : ∀ g ∈ x.gates, ∀ L ∈ g, L.weights.length ≤ x.n)
    {t : ℕ} (ht : t < (evalParamsOf x).lTot) (a b : ℕ) :
    let p := evalParamsOf x
    let e := (ltfMetaFrom 0 x.gates).getD t defaultLtfEntry
    (evalHalfHi p.n₂ e.ltf a).natAbs < 2 ^ (p.W + (p.n + 1).size) ∧
    (evalHalfLo p.n₂ e.ltf b).natAbs < 2 ^ (p.W + (p.n + 1).size) := by
  intro p e
  have htm : t < (ltfMetaFrom 0 x.gates).length := by
    rw [length_ltfMetaFrom, ← evalParams_lTot x]; exact ht
  have he_eq : e = (ltfMetaFrom 0 x.gates)[t]'htm := List.getD_eq_getElem _ _ htm
  obtain ⟨_, hj, hr, hltf, _⟩ := ltfMetaFrom_rev x.gates 0 t htm
  simp only [Nat.sub_zero] at hj hr hltf
  have hg_mem : x.gates[(ltfMetaFrom 0 x.gates)[t].j] ∈ x.gates := List.getElem_mem hj
  have hL_mem : e.ltf ∈ x.gates[(ltfMetaFrom 0 x.gates)[t].j] := by
    rw [he_eq, hltf]; exact List.getElem_mem hr
  have hW_L : ltfBits e.ltf ≤ p.W := by
    rw [evalParams_W x]
    exact (le_listMax (f := ltfBits) hL_mem).trans
      (le_listMax (f := fun g => listMax ltfBits g) hg_mem)
  rw [evalParams_n x]
  exact natAbs_evalHalf_lt (n := x.n) (n₂ := p.n₂) (W := p.W)
    (hvalid _ hg_mem _ hL_mem) ((le_max_left _ _).trans hW_L)
    (fun w hw => ((le_listMax (f := fun w : ℤ => w.natAbs.size + 1) hw).trans
      (le_max_right _ _)).trans hW_L) a b

private theorem buildSortedA_eq_flatMap (x : SymAndThrInstance) :
    sortedAOf x = (List.range (evalParamsOf x).lTot).flatMap
      (groupSortedA (evalParamsOf x) (ltfMetaFrom 0 x.gates)) := by
  set p := evalParamsOf x
  set ltfs := ltfMetaFrom 0 x.gates
  set shiftS := p.W + (p.n + 1).size
  set bT := p.lTot.size
  have hL_lt : p.lTot ≤ 2 ^ bT := (Nat.lt_size_self p.lTot).le
  have hae : buildAEval p ltfs = (List.range p.lTot).flatMap fun t =>
      (List.range p.N₁).map fun a =>
        (keyBits shiftS (evalHalfHi p.n₂ (ltfs.getD t defaultLtfEntry).ltf a) ++ lowBits bT t,
          (⟨t, (ltfs.getD t defaultLtfEntry).j, (ltfs.getD t defaultLtfEntry).r, a,
            evalHalfHi p.n₂ (ltfs.getD t defaultLtfEntry).ltf a⟩ : AItem)) := by
    let f (t a : ℕ) : List Bool × AItem :=
      (keyBits shiftS (evalHalfHi p.n₂ (ltfs.getD t defaultLtfEntry).ltf a) ++ lowBits bT t,
        ⟨t, (ltfs.getD t defaultLtfEntry).j, (ltfs.getD t defaultLtfEntry).r, a,
          evalHalfHi p.n₂ (ltfs.getD t defaultLtfEntry).ltf a⟩)
    have h1 : buildAEval p ltfs = (List.range (p.lTot * p.N₁)).map fun idx =>
        f (idx / p.N₁) (idx % p.N₁) :=
      List.ext_getElem (by simp [buildAEval]) fun idx h1 h2 => by
        simp [buildAEval, f, shiftS, bT]
    rw [h1, map_range_mul_eq_flatMap p.lTot p.N₁ f]
  dsimp only [sortedAOf, buildSortedA]
  rw [radixSortLSB_range_split (shiftS + 1) bT p.lTot hL_lt _ fun q hq => by
    rw [hae, List.mem_flatMap] at hq
    obtain ⟨t, ht, ha⟩ := hq
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp ha
    have ht' := List.mem_range.mp ht
    rw [evalBits_keyBits_append (ht'.trans_le hL_lt), mul_add_div_eq (evalBits_lt _ _)]
    exact ht', List.map_flatMap]
  refine List.flatMap_congr fun t ht => ?_
  have ht' := List.mem_range.mp ht
  dsimp only [groupSortedA]
  rw [radixSortLSB_eq, List.map_flatMap, List.map_flatMap]
  refine List.flatMap_congr fun v hv => ?_
  have hv' := List.mem_range.mp hv
  rw [hae, filter_flatMap_range_eq p.lTot _ _ t fun i hi hne => by
    rw [List.filter_eq_nil_iff]
    intro q hq; obtain ⟨a, _, rfl⟩ := List.mem_map.mp hq
    rw [evalBits_keyBits_append (hi.trans_le hL_lt)]
    simp only [beq_iff_eq, pair_key_eq_iff (evalBits_lt _ _) hv']
    exact fun h => hne h.1]
  simp only [ht', ↓reduceIte, List.filter_map, List.map_map, Function.comp_def]
  have hfeq : (List.range p.N₁).filter (fun a =>
      evalBits (shiftS + 1 + bT)
        (keyBits shiftS (evalHalfHi p.n₂ (ltfs.getD t defaultLtfEntry).ltf a) ++ lowBits bT t) ==
        t * 2 ^ (shiftS + 1) + v) =
      (List.range p.N₁).filter (fun a =>
        evalBits (shiftS + 1)
          (keyBits shiftS (evalHalfHi p.n₂ (ltfs.getD t defaultLtfEntry).ltf a)) == v) :=
    List.filter_congr fun a _ => by
      apply Bool.eq_iff_iff.mpr
      rw [evalBits_keyBits_append (ht'.trans_le hL_lt)]
      simp only [beq_iff_eq, pair_key_eq_iff (evalBits_lt _ _) hv', true_and]
  rw [hfeq]

theorem groupSortedA_spec (x : SymAndThrInstance)
    (hvalid : ∀ g ∈ x.gates, ∀ L ∈ g, L.weights.length ≤ x.n)
    {t : ℕ} (ht : t < (evalParamsOf x).lTot) :
    let p := evalParamsOf x
    let ltfs := ltfMetaFrom 0 x.gates
    let G := groupSortedA p ltfs t
    let e := ltfs.getD t defaultLtfEntry
    G.length = p.N₁ ∧
    (G.map AItem.a).Perm (List.range p.N₁) ∧
    (∀ it ∈ G, it.t = t ∧ it.j = e.j ∧ it.r = e.r ∧ it.a < p.N₁ ∧
      it.u = evalHalfHi p.n₂ e.ltf it.a) ∧
    (∀ {i₁ i₂ : ℕ} (h12 : i₁ ≤ i₂) (hi₂ : i₂ < G.length),
      (G[i₁]'(lt_of_le_of_lt h12 hi₂)).u ≤ (G[i₂]'hi₂).u) := by
  intro p ltfs G e
  set shiftS := p.W + (p.n + 1).size
  let raw := (List.range p.N₁).map fun a =>
    (keyBits shiftS (evalHalfHi p.n₂ e.ltf a), (⟨t, e.j, e.r, a, evalHalfHi p.n₂ e.ltf a⟩ : AItem))
  have hperm : G.Perm (raw.map Prod.snd) := (perm_radixSortLSB (shiftS + 1) raw).map Prod.snd
  have hraw_a : (raw.map Prod.snd).map AItem.a = List.range p.N₁ := by
    simp [raw, List.map_map, Function.comp_def]
  have hlen : G.length = p.N₁ := by rw [hperm.length_eq]; simp [raw]
  have hmem : ∀ it ∈ G, it.t = t ∧ it.j = e.j ∧ it.r = e.r ∧ it.a < p.N₁ ∧
      it.u = evalHalfHi p.n₂ e.ltf it.a := by
    intro it hit
    obtain ⟨⟨_, _⟩, hr, rfl⟩ := List.mem_map.mp (hperm.mem_iff.mp hit)
    obtain ⟨a, ha, hpair⟩ := List.mem_map.mp hr
    obtain ⟨_, rfl⟩ := Prod.mk.inj hpair
    exact ⟨rfl, rfl, rfl, List.mem_range.mp ha, rfl⟩
  refine ⟨hlen, hraw_a ▸ hperm.map AItem.a, hmem, ?_⟩
  intro i₁ i₂ h12 hi₂
  have hG_eq : G = (List.range (2 ^ (shiftS + 1))).flatMap fun v =>
      (raw.filter fun q => evalBits (shiftS + 1) q.1 == v).map Prod.snd := by
    dsimp only [G, groupSortedA]
    rw [radixSortLSB_eq, List.map_flatMap]
  have hmono := flatMap_range_key_mono (2 ^ (shiftS + 1))
    (fun v => (raw.filter fun q => evalBits (shiftS + 1) q.1 == v).map Prod.snd)
    (fun it => evalBits (shiftS + 1) (keyBits shiftS it.u))
    (fun v _ it hit => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hit
      obtain ⟨hqm, hqv⟩ := List.mem_filter.mp hq
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hqm
      simpa only [beq_iff_eq] using hqv)
    h12 (hG_eq ▸ hi₂)
  rw [← List.getElem_of_eq hG_eq (lt_of_le_of_lt h12 hi₂), ← List.getElem_of_eq hG_eq hi₂] at hmono
  have hm1 := hmem _ (List.getElem_mem (lt_of_le_of_lt h12 hi₂))
  have hm2 := hmem _ (List.getElem_mem hi₂)
  rw [evalBits_keyBits_le_iff
    (hm1.2.2.2.2 ▸ (ltf_natAbs_evalHalf_lt x hvalid ht _ 0).1)
    (hm2.2.2.2.2 ▸ (ltf_natAbs_evalHalf_lt x hvalid ht _ 0).1)] at hmono
  exact hmono

/-- Rank position of upper-half assignment `a` in `groupSortedA p ltfs t`. -/
@[expose] def posOfA (p : EvalParams) (ltfs : List LtfEntry) (t a : ℕ) : ℕ :=
  (groupSortedA p ltfs t).findIdx fun it => it.a == a

/-- Bucket index `posOfA p ltfs t a / p.bucketSz` of `a` for LTF `t`. -/
@[expose] def bktOfA (p : EvalParams) (ltfs : List LtfEntry) (t a : ℕ) : ℕ :=
  posOfA p ltfs t a / p.bucketSz

theorem posOfA_lt (x : SymAndThrInstance)
    (hvalid : ∀ g ∈ x.gates, ∀ L ∈ g, L.weights.length ≤ x.n)
    {t a : ℕ} (ht : t < (evalParamsOf x).lTot) (ha : a < (evalParamsOf x).N₁) :
    posOfA (evalParamsOf x) (ltfMetaFrom 0 x.gates) t a < (evalParamsOf x).N₁ := by
  obtain ⟨hlen, hperm, _, _⟩ := groupSortedA_spec x hvalid ht
  have hmem : a ∈ (groupSortedA (evalParamsOf x) (ltfMetaFrom 0 x.gates) t).map AItem.a :=
    hperm.mem_iff.mpr (List.mem_range.mpr ha)
  obtain ⟨it, hit, hita⟩ := List.mem_map.mp hmem
  exact hlen ▸ List.findIdx_lt_length.mpr ⟨it, hit, by simp [hita]⟩

theorem posOfA_spec (x : SymAndThrInstance)
    (hvalid : ∀ g ∈ x.gates, ∀ L ∈ g, L.weights.length ≤ x.n)
    {t a : ℕ} (ht : t < (evalParamsOf x).lTot) (ha : a < (evalParamsOf x).N₁) :
    let p := evalParamsOf x
    let ltfs := ltfMetaFrom 0 x.gates
    let G := groupSortedA p ltfs t
    ((G[posOfA p ltfs t a]'(by
      rw [(groupSortedA_spec x hvalid ht).1]
      exact posOfA_lt x hvalid ht ha)).a = a) ∧
    (∀ pos (hpos : pos < G.length), (G[pos]'hpos).a = a → pos = posOfA p ltfs t a) := by
  intro p ltfs G
  obtain ⟨hlen, hperm, _, _⟩ := groupSortedA_spec x hvalid ht
  have hlt : posOfA p ltfs t a < G.length := hlen.symm ▸ posOfA_lt x hvalid ht ha
  have hget : (G[posOfA p ltfs t a]'hlt).a = a := by
    have hlt' : G.findIdx (fun it : AItem => it.a == a) < G.length := hlt
    have h := List.findIdx_getElem (xs := G) (p := fun it : AItem => it.a == a) (w := hlt')
    exact beq_iff_eq.mp h
  have hnodup : (G.map AItem.a).Nodup := hperm.nodup_iff.mpr List.nodup_range
  refine ⟨hget, fun pos hpos hpa => ?_⟩
  have hinj := (List.nodup_iff_injective_getElem.mp hnodup)
    (a₁ := ⟨pos, by simp [hpos]⟩) (a₂ := ⟨posOfA p ltfs t a, by simp [hlt]⟩)
    (by simp [hpa, hget])
  exact Fin.mk.inj hinj

private theorem sortedABkt_eq_flatMap (x : SymAndThrInstance)
    (hvalid : ∀ g ∈ x.gates, ∀ L ∈ g, L.weights.length ≤ x.n) :
    sortedABktOf x =
      (List.range (evalParamsOf x).lTot).flatMap fun t =>
        (List.range (evalParamsOf x).N₁).map fun pos =>
          ((groupSortedA (evalParamsOf x) (ltfMetaFrom 0 x.gates) t).getD pos defaultAItem,
            pos / (evalParamsOf x).bucketSz) := by
  have hsa_eq : sortedAOf x = (List.range (evalParamsOf x).lTot).flatMap fun t =>
      (List.range (evalParamsOf x).N₁).map fun pos =>
        (groupSortedA (evalParamsOf x) (ltfMetaFrom 0 x.gates) t).getD pos defaultAItem := by
    rw [buildSortedA_eq_flatMap]
    refine List.flatMap_congr fun t ht => ?_
    have hgl := (groupSortedA_spec x hvalid (List.mem_range.mp ht)).1
    exact List.ext_getElem (by simp [hgl]) fun i hi _ => by
      simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ hi]
  rw [← map_range_mul_eq_flatMap (evalParamsOf x).lTot (evalParamsOf x).N₁] at hsa_eq ⊢
  dsimp only [sortedABktOf, buildSortedABkt]
  rw [hsa_eq]
  exact List.ext_getElem (by simp) fun idx h1 h2 => by
    simp only [List.getElem_zipWith, List.getElem_map, List.getElem_range]

private theorem length_sortedABktOf (x : SymAndThrInstance)
    (hvalid : ∀ g ∈ x.gates, ∀ L ∈ g, L.weights.length ≤ x.n) :
    (sortedABktOf x).length = (evalParamsOf x).lTot * (evalParamsOf x).N₁ := by
  rw [sortedABkt_eq_flatMap x hvalid, ← map_range_mul_eq_flatMap]; simp

theorem sortedABkt_getElem (x : SymAndThrInstance)
    (hvalid : ∀ g ∈ x.gates, ∀ L ∈ g, L.weights.length ≤ x.n)
    {t pos : ℕ} (ht : t < (evalParamsOf x).lTot) (hpos : pos < (evalParamsOf x).N₁) :
    let p := evalParamsOf x
    let ltfs := ltfMetaFrom 0 x.gates
    (sortedABktOf x).getD (t * p.N₁ + pos) (defaultAItem, 0) =
      ((groupSortedA p ltfs t).getD pos defaultAItem, pos / p.bucketSz) := by
  intro p ltfs
  have hsb := sortedABkt_eq_flatMap x hvalid
  rw [← map_range_mul_eq_flatMap (evalParamsOf x).lTot (evalParamsOf x).N₁] at hsb
  have hlt : t * p.N₁ + pos < (sortedABktOf x).length := by
    rw [length_sortedABktOf x hvalid]; nlinarith
  rw [List.getD_eq_getElem _ _ hlt, List.getElem_of_eq hsb hlt]
  dsimp only [p, ltfs]
  simp only [List.getElem_map, List.getElem_range, mul_add_div_eq hpos, mul_add_mod_eq hpos]

/-- Query record `(t, j, r, b)` for the critical-bucket merge-scan. -/
structure BetaQuery where
  /-- Flattened global LTF index. -/
  t : ℕ
  /-- Enclosing AND-gate index. -/
  j : ℕ
  /-- Within-gate LTF index. -/
  r : ℕ
  /-- Lower-half assignment index `b < N₂`. -/
  b : ℕ
  deriving DecidableEq

/-- Binary/unary structure encoding of `BetaQuery`. -/
enc_structure encBetaQuery : BetaQuery where
  t : encNat, j : encNat, r : encUnary, b : encNat

/-- Single-pass merge-scan emitting `(BetaQuery, β)` pairs from sorted data and queries. -/
@[expose] def betaScan : (ℕ × ℕ) → List (List Bool × ((ℕ × ℕ) ⊕ BetaQuery)) →
    List (BetaQuery × ℕ)
  | _, [] => []
  | (curT, curMax), (_, .inl (t, bp1)) :: rest =>
      let m := if t == curT then max curMax bp1 else bp1
      betaScan (t, m) rest
  | (curT, curMax), (_, .inr q) :: rest =>
      let m := if q.t == curT then curMax else 0
      (q, m) :: betaScan (q.t, m) rest

/-- Compute all `(BetaQuery, β)` pairs via batched `radixSortLSB` and `betaScan`. -/
@[expose] def buildBetaRaw (p : EvalParams) (ltfs : List LtfEntry) (sortedABkt : List (AItem × ℕ)) :
    List (BetaQuery × ℕ) :=
  let shiftS := p.W + (p.n + 1).size
  let bT := p.lTot.size
  let idxs := List.range (p.lTot * p.N₂)
  let entries := idxs.map fun idx => ltfs.getD (idx / p.N₂) defaultLtfEntry
  let qItems : List (List Bool × ((ℕ × ℕ) ⊕ BetaQuery)) :=
    List.zipWith (fun e idx =>
      let t := idx / p.N₂
      let b := idx % p.N₂
      let θ := evalHalfLo p.n₂ e.ltf b
      (false :: (keyBits shiftS θ ++ lowBits bT t), Sum.inr ⟨t, e.j, e.r, b⟩)) entries idxs
  let dItems : List (List Bool × ((ℕ × ℕ) ⊕ BetaQuery)) :=
    sortedABkt.map fun r =>
      (true :: (keyBits shiftS r.1.u ++ lowBits bT r.1.t), Sum.inl (r.1.t, r.2 + 1))
  betaScan (0, 0) (radixSortLSB (1 + (shiftS + 1 + bT)) (qItems ++ dItems))

/-- Batched critical-bucket query results for `x`. -/
@[expose] def betaRawOf (x : SymAndThrInstance) : List (BetaQuery × ℕ) :=
  buildBetaRaw (evalParamsOf x) (ltfMetaFrom 0 x.gates) (sortedABktOf x)

/-- Exact critical bucket `β_t(b) = sup { bktOfA t a + 1 | u_t(a) < θ_t(b) }`. -/
@[expose] def betaTerm (p : EvalParams) (ltfs : List LtfEntry) (t b : ℕ) (a' : Fin p.N₁) : ℕ :=
  let e := ltfs.getD t defaultLtfEntry
  if evalHalfHi p.n₂ e.ltf a'.val < evalHalfLo p.n₂ e.ltf b then bktOfA p ltfs t a'.val + 1 else 0

/-- Exact critical bucket `β_t(b)` above every `a` failing LTF `t` at `b`. -/
@[expose] def betaSpec (p : EvalParams) (ltfs : List LtfEntry) (t b : ℕ) : ℕ :=
  Finset.univ.sup (betaTerm p ltfs t b)

private theorem betaSpec_lt_imp (x : SymAndThrInstance)
    (hvalid : ∀ g ∈ x.gates, ∀ L ∈ g, L.weights.length ≤ x.n)
    {t a b : ℕ} (ht : t < (evalParamsOf x).lTot) (ha : a < (evalParamsOf x).N₁)
    (hlt : bktOfA (evalParamsOf x) (ltfMetaFrom 0 x.gates) t a + 1 <
      betaSpec (evalParamsOf x) (ltfMetaFrom 0 x.gates) t b) :
    evalHalfHi (evalParamsOf x).n₂ ((ltfMetaFrom 0 x.gates).getD t defaultLtfEntry).ltf a <
      evalHalfLo (evalParamsOf x).n₂ ((ltfMetaFrom 0 x.gates).getD t defaultLtfEntry).ltf b := by
  let p := evalParamsOf x
  let ltfs := ltfMetaFrom 0 x.gates
  let e := ltfs.getD t defaultLtfEntry
  obtain ⟨a', _, ha'_eq⟩ := Finset.exists_mem_eq_sup Finset.univ
    ⟨⟨0, Nat.zero_lt_of_lt ha⟩, Finset.mem_univ _⟩ (betaTerm p ltfs t b)
  have hcond : evalHalfHi p.n₂ e.ltf a'.val < evalHalfLo p.n₂ e.ltf b := by
    by_contra hnot
    have h0 : betaTerm p ltfs t b a' = 0 := by
      dsimp only [betaTerm]; dsimp only [e] at hnot; simp only [hnot, ↓reduceIte]
    have hsup0 : betaSpec p ltfs t b = 0 := by rw [betaSpec, ha'_eq, h0]
    dsimp only [p, ltfs] at hsup0
    omega
  have hfa' : betaTerm p ltfs t b a' = bktOfA p ltfs t a'.val + 1 := by
    dsimp only [betaTerm]; dsimp only [e] at hcond; simp only [hcond, ↓reduceIte]
  have hα_lt : bktOfA p ltfs t a < bktOfA p ltfs t a'.val := by
    change bktOfA p ltfs t a + 1 < Finset.univ.sup (betaTerm p ltfs t b) at hlt
    omega
  have hpos_le : posOfA p ltfs t a ≤ posOfA p ltfs t a'.val := by
    by_contra hgt
    push Not at hgt
    have := Nat.div_le_div_right (c := p.bucketSz) hgt.le
    dsimp only [bktOfA] at hα_lt; omega
  obtain ⟨hgl, _, hmem, hmono⟩ := groupSortedA_spec x hvalid ht
  have hp1 : posOfA p ltfs t a < (groupSortedA p ltfs t).length :=
    hgl.symm ▸ posOfA_lt x hvalid ht ha
  have hp2 : posOfA p ltfs t a'.val < (groupSortedA p ltfs t).length :=
    hgl.symm ▸ posOfA_lt x hvalid ht a'.isLt
  have hu_le := hmono hpos_le hp2
  have hu1 := (hmem _ (List.getElem_mem hp1)).2.2.2.2
  have hu2 := (hmem _ (List.getElem_mem hp2)).2.2.2.2
  rw [(posOfA_spec x hvalid ht ha).1] at hu1
  rw [(posOfA_spec x hvalid ht a'.isLt).1] at hu2
  dsimp only [p, ltfs, e] at hu1 hu2 hcond ⊢
  rw [hu1, hu2] at hu_le
  omega

theorem betaSpec_props (x : SymAndThrInstance)
    (hvalid : ∀ g ∈ x.gates, ∀ L ∈ g, L.weights.length ≤ x.n)
    {t a b : ℕ} (ht : t < (evalParamsOf x).lTot) (ha : a < (evalParamsOf x).N₁) :
    let p := evalParamsOf x
    let ltfs := ltfMetaFrom 0 x.gates
    let e := ltfs.getD t defaultLtfEntry
    betaSpec p ltfs t b ≤ p.B ∧
    (betaSpec p ltfs t b ≤ bktOfA p ltfs t a → evalHalfLo p.n₂ e.ltf b ≤ evalHalfHi p.n₂ e.ltf a) ∧
    (bktOfA p ltfs t a + 1 < betaSpec p ltfs t b →
      evalHalfHi p.n₂ e.ltf a < evalHalfLo p.n₂ e.ltf b) := by
  have hN1_le := evalParams_N1_le_B_mul_bucketSz x
  let p := evalParamsOf x
  let ltfs := ltfMetaFrom 0 x.gates
  let e := ltfs.getD t defaultLtfEntry
  have hβ_le : betaSpec p ltfs t b ≤ p.B := by
    refine Finset.sup_le fun a' _ => ?_
    dsimp only [betaTerm]
    split_ifs
    · have hlt := posOfA_lt x hvalid ht a'.isLt
      dsimp only [bktOfA]
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact lt_of_lt_of_le hlt hN1_le)
    · exact Nat.zero_le _
  have hge_imp : betaSpec p ltfs t b ≤ bktOfA p ltfs t a →
      evalHalfLo p.n₂ e.ltf b ≤ evalHalfHi p.n₂ e.ltf a := by
    intro hle
    by_contra hlt
    push Not at hlt
    have hsup : betaTerm p ltfs t b ⟨a, ha⟩ ≤ betaSpec p ltfs t b :=
      Finset.le_sup (Finset.mem_univ (⟨a, ha⟩ : Fin p.N₁))
    have hsup' : bktOfA p ltfs t a + 1 ≤ betaSpec p ltfs t b := by
      dsimp only [betaTerm] at hsup
      dsimp only [e] at hlt
      simpa only [hlt, ↓reduceIte] using hsup
    omega
  exact ⟨hβ_le, hge_imp, betaSpec_lt_imp x hvalid ht ha⟩

/-- Running-maximum state transition for the critical-bucket merge-scan. -/
@[expose] def betaStep (st : ℕ × ℕ) (it : List Bool × ((ℕ × ℕ) ⊕ BetaQuery)) : ℕ × ℕ :=
  match it.2 with
  | .inl (t, bp1) => (t, if t == st.1 then max st.2 bp1 else bp1)
  | .inr q => (q.t, if q.t == st.1 then st.2 else 0)

private theorem betaScan_append (st : ℕ × ℕ) (l₁ l₂ : List (List Bool × ((ℕ × ℕ) ⊕ BetaQuery))) :
    betaScan st (l₁ ++ l₂) = betaScan st l₁ ++ betaScan (l₁.foldl betaStep st) l₂ := by
  induction l₁ generalizing st with
  | nil => simp [betaScan]
  | cons a rest ih =>
    rcases st with ⟨curT, curMax⟩
    rcases a with ⟨k, ⟨t, bp1⟩ | q⟩ <;> simp [betaScan, betaStep, ih]

private def betaGroupWalk (m : ℕ) :
    List (List (List Bool × BetaQuery) × List (List Bool × ℕ)) → List (BetaQuery × ℕ)
  | [] => []
  | grp :: rest =>
      grp.1.map (fun p => (p.2, m)) ++
        betaGroupWalk (grp.2.foldl (fun acc p => max acc p.2) m) rest

private theorem betaScan_group_run (t : ℕ) (st : ℕ × ℕ) (m₀ : ℕ)
    (hm₀ : m₀ = if t == st.1 then st.2 else 0)
    (vs : List (List (List Bool × BetaQuery) × List (List Bool × ℕ)))
    (hqt : ∀ grp ∈ vs, ∀ q ∈ grp.1, q.2.t = t) :
    let flat (ws : List (List (List Bool × BetaQuery) × List (List Bool × ℕ))) :=
      ws.flatMap fun grp =>
        grp.1.map (fun p => (p.1, (Sum.inr p.2 : (ℕ × ℕ) ⊕ BetaQuery))) ++
        grp.2.map (fun p => (p.1, (Sum.inl (t, p.2) : (ℕ × ℕ) ⊕ BetaQuery)))
    betaScan st (flat vs) = betaGroupWalk m₀ vs := by
  intro flat
  induction vs generalizing st m₀ with
  | nil => simp [flat, betaScan, betaGroupWalk]
  | cons grp rest ih =>
    rcases grp with ⟨qs, ds⟩
    have hq_t : ∀ q ∈ qs, q.2.t = t := hqt (qs, ds) (List.mem_cons_self ..)
    have hq_run : ∀ (l : List (List Bool × BetaQuery)) (s : ℕ × ℕ) (m : ℕ),
        (∀ q ∈ l, q.2.t = t) → m = (if t == s.1 then s.2 else 0) →
        betaScan s (l.map fun p => (p.1, (Sum.inr p.2 : (ℕ × ℕ) ⊕ BetaQuery))) =
          l.map (fun p => (p.2, m)) ∧
        (let s' := (l.map fun p => (p.1, (Sum.inr p.2 : (ℕ × ℕ) ⊕ BetaQuery))).foldl betaStep s
         (if t == s'.1 then s'.2 else 0) = m) := by
      intro l; induction l with
      | nil => intro s m _ hm; simp [betaScan, hm]
      | cons p tl iht =>
        intro s m hlt hm
        rcases s with ⟨cT, cM⟩
        have hpt : p.2.t = t := hlt p (List.mem_cons_self ..)
        obtain ⟨h1, h2⟩ := iht (t, m) m (fun q hq => hlt q (List.mem_cons_of_mem _ hq)) (by simp)
        simp only [List.map_cons, betaScan, betaStep, List.foldl_cons, hpt, ← hm]
        exact ⟨congrArg ((p.2, m) :: ·) h1, h2⟩
    have hd_run : ∀ (l : List (List Bool × ℕ)) (s : ℕ × ℕ) (m : ℕ),
        m = (if t == s.1 then s.2 else 0) →
        betaScan s (l.map fun p => (p.1, (Sum.inl (t, p.2) : (ℕ × ℕ) ⊕ BetaQuery))) = [] ∧
        (let s' := (l.map fun p => (p.1, (Sum.inl (t, p.2) : (ℕ × ℕ) ⊕ BetaQuery))).foldl betaStep s
         (if t == s'.1 then s'.2 else 0) = l.foldl (fun acc p => max acc p.2) m) := by
      intro l; induction l with
      | nil => intro s m hm; simp [betaScan, hm]
      | cons p tl iht =>
        intro s m hm
        rcases s with ⟨cT, cM⟩
        have hstep : (if t == cT then max cM p.2 else p.2) = max m p.2 := by
          rw [hm]; split_ifs <;> simp
        obtain ⟨h1, h2⟩ := iht (t, max m p.2) (max m p.2) (by simp)
        simp only [List.map_cons, betaScan, betaStep, List.foldl_cons, hstep]
        exact ⟨h1, h2⟩
    obtain ⟨hq1, hq2⟩ := hq_run qs st m₀ hq_t hm₀
    set st1 := (qs.map fun p => (p.1, (Sum.inr p.2 : (ℕ × ℕ) ⊕ BetaQuery))).foldl betaStep st
    obtain ⟨hd1, hd2⟩ := hd_run ds st1 m₀ hq2.symm
    have hflat_cons : flat ((qs, ds) :: rest) =
        (qs.map fun p => (p.1, (Sum.inr p.2 : (ℕ × ℕ) ⊕ BetaQuery))) ++
        ((ds.map fun p => (p.1, (Sum.inl (t, p.2) : (ℕ × ℕ) ⊕ BetaQuery))) ++ flat rest) := by
      simp [flat, List.append_assoc]
    rw [hflat_cons, betaScan_append, hq1, betaScan_append, hd1, List.nil_append]
    exact congrArg (qs.map (fun p => (p.2, m₀)) ++ ·)
      (ih _ _ hd2.symm fun g hg => hqt g (List.mem_cons_of_mem _ hg))

private theorem foldl_max_eq_sup {α : Type*} (l : List α) (f : α → ℕ) (m : ℕ) :
    l.foldl (fun acc a => max acc (f a)) m = max m (listMax f l) := by
  induction l generalizing m with
  | nil => simp [listMax]
  | cons a rest ih =>
    simp only [List.foldl_cons, ih, listMax]
    exact Nat.max_assoc m (f a) (listMax f rest)

private def betaGroupList (x : SymAndThrInstance) (t : ℕ) :
    List (List Bool × ((ℕ × ℕ) ⊕ BetaQuery)) :=
  let p := evalParamsOf x
  let ltfs := ltfMetaFrom 0 x.gates
  let shiftS := p.W + (p.n + 1).size
  let bT := p.lTot.size
  let e := ltfs.getD t defaultLtfEntry
  (List.range (2 ^ (shiftS + 1))).flatMap fun v =>
    (((List.range p.N₂).filter fun b =>
        evalBits (shiftS + 1) (keyBits shiftS (evalHalfLo p.n₂ e.ltf b)) == v).map fun b =>
      (false :: (keyBits shiftS (evalHalfLo p.n₂ e.ltf b) ++ lowBits bT t),
        (Sum.inr ⟨t, e.j, e.r, b⟩ : (ℕ × ℕ) ⊕ BetaQuery))) ++
    (((List.range p.N₁).filter fun pos =>
        evalBits (shiftS + 1) (keyBits shiftS
          ((groupSortedA p ltfs t).getD pos defaultAItem).u) == v).map fun pos =>
      (true :: (keyBits shiftS
          ((groupSortedA p ltfs t).getD pos defaultAItem).u ++ lowBits bT t),
        (Sum.inl (t, pos / p.bucketSz + 1) : (ℕ × ℕ) ⊕ BetaQuery)))

private theorem filter_flatMap_keyBits_eq {α : Type*} (L M shiftS bT t v : ℕ)
    (hL : L ≤ 2 ^ bT) (hv : v < 2 ^ (shiftS + 1)) (tag : Bool)
    (zFn : ℕ → ℕ → ℤ) (valFn : ℕ → ℕ → α) :
    ((List.range L).flatMap fun i =>
        (List.range M).map fun j =>
          (tag :: (keyBits shiftS (zFn i j) ++ lowBits bT i), valFn i j)).filter
      (fun q => evalBits (shiftS + 1 + bT) q.1.tail == t * 2 ^ (shiftS + 1) + v) =
    if t < L then
      ((List.range M).filter fun j => evalBits (shiftS + 1) (keyBits shiftS (zFn t j)) == v).map
        fun j => (tag :: (keyBits shiftS (zFn t j) ++ lowBits bT t), valFn t j)
    else [] := by
  rw [filter_flatMap_range_eq L _ _ t fun i hi hne => by
    rw [List.filter_eq_nil_iff]
    intro q hq
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hq
    rw [List.tail_cons, evalBits_keyBits_append (hi.trans_le hL)]
    simp only [beq_iff_eq, pair_key_eq_iff (evalBits_lt _ _) hv]
    exact fun h => hne h.1]
  split_ifs with ht
  · rw [List.filter_map]
    congr 1
    refine List.filter_congr fun j _ => ?_
    apply Bool.eq_iff_iff.mpr
    rw [Function.comp_apply, List.tail_cons, evalBits_keyBits_append (ht.trans_le hL)]
    simp only [beq_iff_eq, pair_key_eq_iff (evalBits_lt _ _) hv, true_and]
  · rfl

private theorem betaRaw_dItems_eq_flatMap (x : SymAndThrInstance)
    (hvalid : ∀ g ∈ x.gates, ∀ L ∈ g, L.weights.length ≤ x.n) :
    let p := evalParamsOf x
    let ltfs := ltfMetaFrom 0 x.gates
    let shiftS := p.W + (p.n + 1).size
    let bT := p.lTot.size
    (sortedABktOf x).map (fun r =>
      (true :: (keyBits shiftS r.1.u ++ lowBits bT r.1.t),
        (Sum.inl (r.1.t, r.2 + 1) : (ℕ × ℕ) ⊕ BetaQuery))) =
    (List.range p.lTot).flatMap fun t =>
      (List.range p.N₁).map fun pos =>
        let it := (groupSortedA p ltfs t).getD pos defaultAItem
        (true :: (keyBits shiftS it.u ++ lowBits bT t),
          (Sum.inl (t, pos / p.bucketSz + 1) : (ℕ × ℕ) ⊕ BetaQuery)) := by
  intro p ltfs shiftS bT
  rw [sortedABkt_eq_flatMap x hvalid, List.map_flatMap]
  refine List.flatMap_congr fun t ht => ?_
  rw [List.map_map]
  refine List.map_congr_left fun pos hpos => ?_
  have ht' := List.mem_range.mp ht
  have hpos' := List.mem_range.mp hpos
  have hgl := (groupSortedA_spec x hvalid ht').1
  have hgd := List.getD_eq_getElem (groupSortedA p ltfs t) defaultAItem (hgl ▸ hpos')
  have hit_t := ((groupSortedA_spec x hvalid ht').2.2.1 _ (List.getElem_mem (hgl ▸ hpos'))).1
  simp only [Function.comp_apply]
  change (true :: (keyBits shiftS ((groupSortedA p ltfs t).getD pos defaultAItem).u ++
    lowBits bT ((groupSortedA p ltfs t).getD pos defaultAItem).t),
    (Sum.inl (((groupSortedA p ltfs t).getD pos defaultAItem).t, pos / p.bucketSz + 1) :
      (ℕ × ℕ) ⊕ BetaQuery)) = _
  rw [hgd, hit_t, ← hgd]

private theorem betaRaw_qItems_eq_flatMap (x : SymAndThrInstance) :
    let p := evalParamsOf x
    let ltfs := ltfMetaFrom 0 x.gates
    let shiftS := p.W + (p.n + 1).size
    let bT := p.lTot.size
    let idxs := List.range (p.lTot * p.N₂)
    let entries := idxs.map fun idx => ltfs.getD (idx / p.N₂) defaultLtfEntry
    List.zipWith (fun e idx =>
      (false :: (keyBits shiftS (evalHalfLo p.n₂ e.ltf (idx % p.N₂)) ++ lowBits bT (idx / p.N₂)),
        (Sum.inr ⟨idx / p.N₂, e.j, e.r, idx % p.N₂⟩ : (ℕ × ℕ) ⊕ BetaQuery))) entries idxs =
    (List.range p.lTot).flatMap fun t =>
      (List.range p.N₂).map fun b =>
        (false :: (keyBits shiftS (evalHalfLo p.n₂ (ltfs.getD t defaultLtfEntry).ltf b) ++
          lowBits bT t),
          (Sum.inr ⟨t, (ltfs.getD t defaultLtfEntry).j,
            (ltfs.getD t defaultLtfEntry).r, b⟩ : (ℕ × ℕ) ⊕ BetaQuery)) := by
  intro p ltfs shiftS bT idxs entries
  let fq (t b : ℕ) : List Bool × ((ℕ × ℕ) ⊕ BetaQuery) :=
    (false :: (keyBits shiftS (evalHalfLo p.n₂ (ltfs.getD t defaultLtfEntry).ltf b) ++
      lowBits bT t),
      Sum.inr ⟨t, (ltfs.getD t defaultLtfEntry).j, (ltfs.getD t defaultLtfEntry).r, b⟩)
  have h1 : List.zipWith (fun e idx =>
        (false :: (keyBits shiftS (evalHalfLo p.n₂ e.ltf (idx % p.N₂)) ++ lowBits bT (idx / p.N₂)),
          (Sum.inr ⟨idx / p.N₂, e.j, e.r, idx % p.N₂⟩ : (ℕ × ℕ) ⊕ BetaQuery))) entries idxs =
      (List.range (p.lTot * p.N₂)).map fun idx => fq (idx / p.N₂) (idx % p.N₂) :=
    List.ext_getElem (by simp [entries, idxs]) fun idx _ _ => by simp [entries, idxs, fq]
  rw [h1, map_range_mul_eq_flatMap p.lTot p.N₂ fq]

private theorem betaRaw_filt_pair (x : SymAndThrInstance)
    (hvalid : ∀ g ∈ x.gates, ∀ L ∈ g, L.weights.length ≤ x.n)
    (t v : ℕ) (hv : v < 2 ^ ((evalParamsOf x).W + ((evalParamsOf x).n + 1).size + 1)) :
    let p := evalParamsOf x
    let ltfs := ltfMetaFrom 0 x.gates
    let shiftS := p.W + (p.n + 1).size
    let bT := p.lTot.size
    let qItems : List (List Bool × ((ℕ × ℕ) ⊕ BetaQuery)) :=
      List.zipWith (fun e idx =>
        (false :: (keyBits shiftS (evalHalfLo p.n₂ e.ltf (idx % p.N₂)) ++ lowBits bT (idx / p.N₂)),
          Sum.inr ⟨idx / p.N₂, e.j, e.r, idx % p.N₂⟩))
        ((List.range (p.lTot * p.N₂)).map fun idx => ltfs.getD (idx / p.N₂) defaultLtfEntry)
        (List.range (p.lTot * p.N₂))
    let dItems : List (List Bool × ((ℕ × ℕ) ⊕ BetaQuery)) :=
      (sortedABktOf x).map fun r =>
        (true :: (keyBits shiftS r.1.u ++ lowBits bT r.1.t), Sum.inl (r.1.t, r.2 + 1))
    qItems.filter (fun q => evalBits (shiftS + 1 + bT) q.1.tail == t * 2 ^ (shiftS + 1) + v) ++
    dItems.filter (fun q => evalBits (shiftS + 1 + bT) q.1.tail == t * 2 ^ (shiftS + 1) + v) =
    if t < p.lTot then
      let e := ltfs.getD t defaultLtfEntry
      (((List.range p.N₂).filter fun b =>
          evalBits (shiftS + 1) (keyBits shiftS (evalHalfLo p.n₂ e.ltf b)) == v).map fun b =>
        (false :: (keyBits shiftS (evalHalfLo p.n₂ e.ltf b) ++ lowBits bT t),
          (Sum.inr ⟨t, e.j, e.r, b⟩ : (ℕ × ℕ) ⊕ BetaQuery))) ++
      (((List.range p.N₁).filter fun pos =>
          evalBits (shiftS + 1) (keyBits shiftS
            ((groupSortedA p ltfs t).getD pos defaultAItem).u) == v).map fun pos =>
        (true :: (keyBits shiftS
            ((groupSortedA p ltfs t).getD pos defaultAItem).u ++ lowBits bT t),
          (Sum.inl (t, pos / p.bucketSz + 1) : (ℕ × ℕ) ⊕ BetaQuery)))
    else [] := by
  intro p ltfs shiftS bT qItems dItems
  have hL_lt : p.lTot ≤ 2 ^ bT := (Nat.lt_size_self p.lTot).le
  have hq_f := (betaRaw_qItems_eq_flatMap x) ▸
    filter_flatMap_keyBits_eq p.lTot p.N₂ shiftS bT t v hL_lt hv false
      (fun i b => evalHalfLo p.n₂ (ltfs.getD i defaultLtfEntry).ltf b)
      (fun i b => (Sum.inr ⟨i, (ltfs.getD i defaultLtfEntry).j,
        (ltfs.getD i defaultLtfEntry).r, b⟩ : (ℕ × ℕ) ⊕ BetaQuery))
  have hd_f := (betaRaw_dItems_eq_flatMap x hvalid) ▸
    filter_flatMap_keyBits_eq p.lTot p.N₁ shiftS bT t v hL_lt hv true
      (fun i pos => ((groupSortedA p ltfs i).getD pos defaultAItem).u)
      (fun i pos => (Sum.inl (i, pos / p.bucketSz + 1) : (ℕ × ℕ) ⊕ BetaQuery))
  rw [hq_f, hd_f]
  split_ifs <;> simp

private theorem betaRawOf_eq_betaScan (x : SymAndThrInstance)
    (hvalid : ∀ g ∈ x.gates, ∀ L ∈ g, L.weights.length ≤ x.n) :
    betaRawOf x =
      betaScan (0, 0) ((List.range (evalParamsOf x).lTot).flatMap (betaGroupList x)) := by
  let p := evalParamsOf x
  let ltfs := ltfMetaFrom 0 x.gates
  let shiftS := p.W + (p.n + 1).size
  let bT := p.lTot.size
  have hL_lt : p.lTot ≤ 2 ^ bT := (Nat.lt_size_self p.lTot).le
  dsimp only [betaRawOf, buildBetaRaw]
  congr 1
  set qItems : List (List Bool × ((ℕ × ℕ) ⊕ BetaQuery)) :=
    List.zipWith (fun e idx =>
      (false :: (keyBits shiftS (evalHalfLo p.n₂ e.ltf (idx % p.N₂)) ++ lowBits bT (idx / p.N₂)),
        Sum.inr ⟨idx / p.N₂, e.j, e.r, idx % p.N₂⟩))
      ((List.range (p.lTot * p.N₂)).map fun idx => ltfs.getD (idx / p.N₂) defaultLtfEntry)
      (List.range (p.lTot * p.N₂))
  set dItems : List (List Bool × ((ℕ × ℕ) ⊕ BetaQuery)) :=
    (sortedABktOf x).map fun r =>
      (true :: (keyBits shiftS r.1.u ++ lowBits bT r.1.t), Sum.inl (r.1.t, r.2 + 1))
  rw [show 1 + (shiftS + 1 + bT) = (shiftS + 1 + bT) + 1 by omega]
  rw [radixSortLSB_interleaved_even_odd ((shiftS + 1 + bT) + 1) qItems dItems
      (fun q => evalBits (shiftS + 1 + bT) q.1.tail)
      (fun q => evalBits (shiftS + 1 + bT) q.1.tail)]
  · rw [Nat.add_sub_cancel, pow_add, Nat.mul_comm (2 ^ (shiftS + 1)), range_mul_eq_flatMap,
      List.flatMap_assoc]
    simp_rw [List.flatMap_map]
    rw [flatMap_range_drop_tail hL_lt _ fun t ht _ => by
      rw [List.flatMap_eq_nil_iff]
      intro v hv
      dsimp only [qItems, dItems]
      rw [betaRaw_filt_pair x hvalid t v (List.mem_range.mp hv),
        ite_eq_right (show ¬ t < p.lTot by omega)]]
    refine List.flatMap_congr fun t ht => List.flatMap_congr fun v hv => ?_
    dsimp only [qItems, dItems]
    rw [betaRaw_filt_pair x hvalid t v (List.mem_range.mp hv), ite_eq_left (List.mem_range.mp ht)]
  · intro q hq
    dsimp only [qItems] at hq
    rw [betaRaw_qItems_eq_flatMap x, List.mem_flatMap] at hq
    obtain ⟨_, _, hb⟩ := hq
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
    simp [evalBits_cons]
  · intro q hq
    dsimp only [dItems] at hq
    rw [betaRaw_dItems_eq_flatMap x hvalid, List.mem_flatMap] at hq
    obtain ⟨_, _, hp⟩ := hq
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
    simp [evalBits_cons]

private def betaPrefMax (x : SymAndThrInstance) (t V : ℕ) : ℕ :=
  let p := evalParamsOf x
  let ltfs := ltfMetaFrom 0 x.gates
  let shiftS := p.W + (p.n + 1).size
  let e := ltfs.getD t defaultLtfEntry
  Finset.univ.sup fun a : Fin p.N₁ =>
    if evalBits (shiftS + 1) (keyBits shiftS (evalHalfHi p.n₂ e.ltf a.val)) < V then
      bktOfA p ltfs t a.val + 1 else 0

private def betaMkGrp (x : SymAndThrInstance) (t v : ℕ) :
    List (List Bool × BetaQuery) × List (List Bool × ℕ) :=
  let p := evalParamsOf x
  let ltfs := ltfMetaFrom 0 x.gates
  let shiftS := p.W + (p.n + 1).size
  let bT := p.lTot.size
  let e := ltfs.getD t defaultLtfEntry
  (((List.range p.N₂).filter fun b =>
      evalBits (shiftS + 1) (keyBits shiftS (evalHalfLo p.n₂ e.ltf b)) == v).map fun b =>
    (false :: (keyBits shiftS (evalHalfLo p.n₂ e.ltf b) ++ lowBits bT t), ⟨t, e.j, e.r, b⟩),
   ((List.range p.N₁).filter fun pos =>
      evalBits (shiftS + 1) (keyBits shiftS
        ((groupSortedA p ltfs t).getD pos defaultAItem).u) == v).map fun pos =>
    (true :: (keyBits shiftS
        ((groupSortedA p ltfs t).getD pos defaultAItem).u ++ lowBits bT t), pos / p.bucketSz + 1))

private theorem betaGroup_step_max (x : SymAndThrInstance)
    (hvalid : ∀ g ∈ x.gates, ∀ L ∈ g, L.weights.length ≤ x.n)
    {t : ℕ} (ht : t < (evalParamsOf x).lTot) (V : ℕ) :
    (betaMkGrp x t V).2.foldl (fun acc q => max acc q.2) (betaPrefMax x t V) =
      betaPrefMax x t (V + 1) := by
  let p := evalParamsOf x
  let ltfs := ltfMetaFrom 0 x.gates
  let shiftS := p.W + (p.n + 1).size
  let e := ltfs.getD t defaultLtfEntry
  have le_prefMax (W : ℕ) (a' : Fin p.N₁) :
      (if evalBits (shiftS + 1) (keyBits shiftS (evalHalfHi p.n₂ e.ltf a'.val)) < W then
        bktOfA p ltfs t a'.val + 1 else 0) ≤ betaPrefMax x t W :=
    Finset.le_sup (f := fun b' : Fin p.N₁ =>
      if evalBits (shiftS + 1) (keyBits shiftS (evalHalfHi p.n₂ e.ltf b'.val)) < W then
        bktOfA p ltfs t b'.val + 1 else 0) (Finset.mem_univ a')
  rw [foldl_max_eq_sup]
  apply le_antisymm
  · refine max_le (Finset.sup_le fun a _ => ?_) (listMax_le fun q hq => ?_)
    · split_ifs with hlt
      · have hlt' : evalBits (shiftS + 1) (keyBits shiftS (evalHalfHi p.n₂ e.ltf a.val)) <
            V + 1 := Nat.lt_succ_of_lt hlt
        simpa only [hlt', ↓reduceIte] using le_prefMax (V + 1) a
      · exact Nat.zero_le _
    · obtain ⟨pos, hpos, rfl⟩ := List.mem_map.mp hq
      obtain ⟨hpm, hpv⟩ := List.mem_filter.mp hpos
      have hpos' := List.mem_range.mp hpm
      have hgl := (groupSortedA_spec x hvalid ht).1
      have hpos_g : pos < (groupSortedA p ltfs t).length := by
        dsimp only [p, ltfs] at hpos' ⊢; omega
      have hgd := List.getD_eq_getElem (groupSortedA p ltfs t) defaultAItem hpos_g
      have hit := (groupSortedA_spec x hvalid ht).2.2.1 _ (List.getElem_mem hpos_g)
      set a := ((groupSortedA p ltfs t)[pos]'hpos_g).a
      have ha_lt : a < p.N₁ := hit.2.2.2.1
      have hpos_eq : pos = posOfA p ltfs t a := (posOfA_spec x hvalid ht ha_lt).2 pos hpos_g rfl
      have hv_eq : evalBits (shiftS + 1) (keyBits shiftS (evalHalfHi p.n₂ e.ltf a)) = V := by
        rw [← hit.2.2.2.2, ← hgd]
        exact beq_iff_eq.mp hpv
      simpa only [hv_eq, Nat.lt_succ_self, ↓reduceIte, bktOfA, ← hpos_eq] using
        le_prefMax (V + 1) ⟨a, ha_lt⟩
  · refine Finset.sup_le fun a _ => ?_
    split_ifs with hlt
    · by_cases hltV :
          evalBits (shiftS + 1) (keyBits shiftS (evalHalfHi p.n₂ e.ltf a.val)) < V
      · exact le_trans (by simpa only [hltV, ↓reduceIte] using le_prefMax V a) (le_max_left _ _)
      · have heqV :
            evalBits (shiftS + 1) (keyBits shiftS (evalHalfHi p.n₂ e.ltf a.val)) = V := by
          dsimp only [p, ltfs, e, shiftS] at hlt hltV ⊢; omega
        have hp_lt := posOfA_lt x hvalid ht a.isLt
        have hgl := (groupSortedA_spec x hvalid ht).1
        have hp_lt_g : posOfA p ltfs t a.val < (groupSortedA p ltfs t).length := by
          dsimp only [p, ltfs] at hp_lt ⊢; omega
        have hgd := List.getD_eq_getElem (groupSortedA p ltfs t) defaultAItem hp_lt_g
        have hu_eq := ((groupSortedA_spec x hvalid ht).2.2.1 _ (List.getElem_mem hp_lt_g)).2.2.2.2
        rw [(posOfA_spec x hvalid ht a.isLt).1] at hu_eq
        have hmem_d : (true :: (keyBits shiftS
            ((groupSortedA p ltfs t).getD (posOfA p ltfs t a.val) defaultAItem).u ++
            lowBits p.lTot.size t), bktOfA p ltfs t a.val + 1) ∈ (betaMkGrp x t V).2 :=
          List.mem_map.mpr ⟨posOfA p ltfs t a.val, List.mem_filter.mpr
            ⟨List.mem_range.mpr hp_lt, by rw [hgd, hu_eq, heqV]; simp⟩, rfl⟩
        exact le_trans (le_listMax (f := Prod.snd) hmem_d) (le_max_right _ _)
    · exact Nat.zero_le _

private theorem betaGroup_walk_spec (x : SymAndThrInstance)
    (hvalid : ∀ g ∈ x.gates, ∀ L ∈ g, L.weights.length ≤ x.n)
    {t : ℕ} (ht : t < (evalParamsOf x).lTot) (V : ℕ)
    (hV : V ≤ 2 ^ ((evalParamsOf x).W + ((evalParamsOf x).n + 1).size + 1)) :
    let p := evalParamsOf x
    let ltfs := ltfMetaFrom 0 x.gates
    let shiftS := p.W + (p.n + 1).size
    let e := ltfs.getD t defaultLtfEntry
    (∀ r ∈ betaGroupWalk (betaPrefMax x t V)
        (((List.range (2 ^ (shiftS + 1) - V)).map (V + ·)).map (betaMkGrp x t)),
      r.1.t = t ∧ r.1.b < p.N₂ ∧ r.1.j = e.j ∧ r.1.r = e.r ∧
      r.2 = betaSpec p ltfs t r.1.b) ∧
    ((betaGroupWalk (betaPrefMax x t V)
        (((List.range (2 ^ (shiftS + 1) - V)).map (V + ·)).map (betaMkGrp x t))).map fun r =>
        r.1.b) =
      ((List.range (2 ^ (shiftS + 1) - V)).map (V + ·)).flatMap fun v =>
        (List.range p.N₂).filter fun b =>
          evalBits (shiftS + 1) (keyBits shiftS (evalHalfLo p.n₂ e.ltf b)) == v := by
  intro p ltfs shiftS e
  induction hrem : 2 ^ (shiftS + 1) - V generalizing V with
  | zero => simp [betaGroupWalk]
  | succ k ih =>
    have hsplit : (List.range (k + 1)).map (V + ·) = V :: (List.range k).map ((V + 1) + ·) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      refine congrArg (V :: ·) (List.map_congr_left fun i _ => ?_)
      simp only [Function.comp_apply]; omega
    obtain ⟨ih1, ih2⟩ := ih (V + 1) (by dsimp only [shiftS, p] at hV hrem ⊢; omega)
      (by dsimp only [shiftS, p] at hrem ⊢; omega)
    rw [hsplit, List.map_cons, betaGroupWalk, betaGroup_step_max x hvalid ht V]
    refine ⟨fun r hr => ?_, ?_⟩
    · rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hq
        obtain ⟨hbm, hbv⟩ := List.mem_filter.mp hb
        have hb' := List.mem_range.mp hbm
        have hv_eq : evalBits (shiftS + 1) (keyBits shiftS (evalHalfLo p.n₂ e.ltf b)) = V :=
          beq_iff_eq.mp hbv
        refine ⟨rfl, hb', rfl, rfl, ?_⟩
        dsimp only [betaPrefMax, betaSpec, e, shiftS, p, ltfs] at hv_eq ⊢
        refine Finset.sup_congr rfl fun a _ => ?_
        dsimp only [betaTerm]
        simp only [← hv_eq, evalBits_keyBits_lt_iff
          (ltf_natAbs_evalHalf_lt x hvalid ht a.val b).1
          (ltf_natAbs_evalHalf_lt x hvalid ht a.val b).2]
      · exact ih1 r hr
    · rw [List.map_append, ih2, List.flatMap_cons]
      congr 1
      simp [betaMkGrp, p, ltfs, e, shiftS, List.map_map, Function.comp_def]

private theorem betaGroup_perm_b (x : SymAndThrInstance) (t : ℕ) :
    let p := evalParamsOf x
    let shiftS := p.W + (p.n + 1).size
    let e := (ltfMetaFrom 0 x.gates).getD t defaultLtfEntry
    ((List.range (2 ^ (shiftS + 1))).flatMap fun v =>
      (List.range p.N₂).filter fun b =>
        evalBits (shiftS + 1) (keyBits shiftS (evalHalfLo p.n₂ e.ltf b)) == v).Perm
      (List.range p.N₂) := by
  intro p shiftS e
  have hr := (perm_radixSortLSB (shiftS + 1)
    ((List.range p.N₂).map fun b =>
      (keyBits shiftS (evalHalfLo p.n₂ e.ltf b), b))).map Prod.snd
  have hmap_r : (((List.range p.N₂).map fun b =>
      (keyBits shiftS (evalHalfLo p.n₂ e.ltf b), b)).map Prod.snd) = List.range p.N₂ := by
    simp [List.map_map, Function.comp_def]
  rw [radixSortLSB_eq, List.map_flatMap] at hr
  have heq : ((List.range (2 ^ (shiftS + 1))).flatMap fun v =>
      (((List.range p.N₂).map fun b =>
        (keyBits shiftS (evalHalfLo p.n₂ e.ltf b), b)).filter fun q =>
          evalBits (shiftS + 1) q.1 == v).map Prod.snd) =
      (List.range (2 ^ (shiftS + 1))).flatMap fun v =>
        (List.range p.N₂).filter fun b =>
          evalBits (shiftS + 1) (keyBits shiftS (evalHalfLo p.n₂ e.ltf b)) == v :=
    List.flatMap_congr fun v _ => by rw [List.filter_map, List.map_map]; simp [Function.comp_def]
  rwa [heq, hmap_r] at hr

private theorem betaRaw_group_spec (x : SymAndThrInstance)
    (hvalid : ∀ g ∈ x.gates, ∀ L ∈ g, L.weights.length ≤ x.n)
    {t : ℕ} (ht : t < (evalParamsOf x).lTot) (st : ℕ × ℕ)
    (hst : st.1 < t ∨ (st.1 = 0 ∧ st.2 = 0)) :
    let p := evalParamsOf x
    let ltfs := ltfMetaFrom 0 x.gates
    let e := ltfs.getD t defaultLtfEntry
    (∀ r ∈ betaScan st (betaGroupList x t),
      r.1.t = t ∧ r.1.b < p.N₂ ∧ r.1.j = e.j ∧ r.1.r = e.r ∧ r.2 = betaSpec p ltfs t r.1.b) ∧
    ((betaScan st (betaGroupList x t)).map fun r => r.1.b).Perm (List.range p.N₂) ∧
    ((betaGroupList x t).foldl betaStep st).1 < t + 1 := by
  intro p ltfs e
  set shiftS := p.W + (p.n + 1).size
  have hst0 : (0 : ℕ) = if t == st.1 then st.2 else 0 := by
    rcases hst with hlt | ⟨_, h0⟩
    · simp [show (t == st.1) = false by simp; omega]
    · simp [h0]
  have hrun := betaScan_group_run t st 0 hst0 ((List.range (2 ^ (shiftS + 1))).map (betaMkGrp x t))
    (fun grp hgrp q hq => by
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hgrp
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hq
      rfl)
  have hflat : ((List.range (2 ^ (shiftS + 1))).map (betaMkGrp x t)).flatMap (fun grp =>
      grp.1.map (fun q => (q.1, (Sum.inr q.2 : (ℕ × ℕ) ⊕ BetaQuery))) ++
      grp.2.map (fun q => (q.1, (Sum.inl (t, q.2) : (ℕ × ℕ) ⊕ BetaQuery)))) =
        betaGroupList x t := by
    rw [List.flatMap_map]
    refine List.flatMap_congr fun v _ => by
      dsimp only [betaMkGrp, p, ltfs, e, shiftS]
      simp only [List.map_map, Function.comp_def]
  dsimp only at hrun
  rw [hflat] at hrun
  have h0 : betaPrefMax x t 0 = 0 := by simp [betaPrefMax]
  obtain ⟨h1, h2⟩ := betaGroup_walk_spec x hvalid ht 0 (Nat.zero_le _)
  simp only [Nat.sub_zero, Nat.zero_add, List.map_id', h0] at h1 h2
  have hst_end : ((betaGroupList x t).foldl betaStep st).1 < t + 1 := by
    have hinv : ∀ (l : List (List Bool × ((ℕ × ℕ) ⊕ BetaQuery))) (s : ℕ × ℕ),
        (∀ q ∈ l, q.2.elim (·.1 = t) (·.t = t)) → s.1 < t + 1 →
        (l.foldl betaStep s).1 < t + 1 := by
      intro l
      induction l with
      | nil => intro _ _ h; exact h
      | cons a rest ih =>
        intro s hall hs
        refine ih (betaStep s a) (fun q hq => hall q (List.mem_cons_of_mem _ hq)) ?_
        have ha := hall a (List.mem_cons_self ..)
        rcases a with ⟨_, ⟨t', bp1⟩ | q⟩ <;> simp only [betaStep]
        · simp only [Sum.elim_inl] at ha; omega
        · simp only [Sum.elim_inr] at ha; omega
    refine hinv (betaGroupList x t) st (fun q hq => ?_) (by rcases hst with hlt | ⟨h0, _⟩ <;> omega)
    dsimp only [betaGroupList] at hq
    obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp hq
    rcases List.mem_append.mp hv with hv | hv
    · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hv; rfl
    · obtain ⟨pos, _, rfl⟩ := List.mem_map.mp hv; rfl
  exact ⟨hrun ▸ h1, hrun ▸ h2 ▸ betaGroup_perm_b x t, hst_end⟩

private theorem buildBetaRaw_spec (x : SymAndThrInstance)
    (hvalid : ∀ g ∈ x.gates, ∀ L ∈ g, L.weights.length ≤ x.n) :
    let p := evalParamsOf x
    let ltfs := ltfMetaFrom 0 x.gates
    (∀ r ∈ betaRawOf x, r.1.t < p.lTot ∧ r.1.b < p.N₂ ∧
      r.1.j = (ltfs.getD r.1.t defaultLtfEntry).j ∧
      r.1.r = (ltfs.getD r.1.t defaultLtfEntry).r ∧
      r.2 = betaSpec p ltfs r.1.t r.1.b) ∧
    ((betaRawOf x).map fun r => r.1.t * p.N₂ + r.1.b).Perm (List.range (p.lTot * p.N₂)) := by
  intro p ltfs
  have hraw_eq := betaRawOf_eq_betaScan x hvalid
  have hprefix : ∀ k ≤ p.lTot,
      let out := betaScan (0, 0) ((List.range k).flatMap (betaGroupList x))
      (∀ r ∈ out, r.1.t < k ∧ r.1.b < p.N₂ ∧
        r.1.j = (ltfs.getD r.1.t defaultLtfEntry).j ∧
        r.1.r = (ltfs.getD r.1.t defaultLtfEntry).r ∧
        r.2 = betaSpec p ltfs r.1.t r.1.b) ∧
      (out.map fun r => r.1.t * p.N₂ + r.1.b).Perm (List.range (k * p.N₂)) ∧
      ((((List.range k).flatMap (betaGroupList x)).foldl betaStep (0, 0)).1 < k ∨
        ((((List.range k).flatMap (betaGroupList x)).foldl betaStep (0, 0)).1 = 0 ∧
         (((List.range k).flatMap (betaGroupList x)).foldl betaStep (0, 0)).2 = 0)) := by
    intro k hk
    induction k with
    | zero =>
      exact ⟨fun _ h => by simp [betaScan] at h, by simp [betaScan], Or.inr ⟨rfl, rfl⟩⟩
    | succ k ih =>
      obtain ⟨ih1, ih2, ih3⟩ := ih (Nat.le_of_succ_le hk)
      set st := ((List.range k).flatMap (betaGroupList x)).foldl betaStep (0, 0)
      obtain ⟨hg1, hg2, hg3⟩ := betaRaw_group_spec x hvalid hk st ih3
      have hsplit : (List.range (k + 1)).flatMap (betaGroupList x) =
          (List.range k).flatMap (betaGroupList x) ++ betaGroupList x k := by
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      have hscan : betaScan (0, 0) ((List.range (k + 1)).flatMap (betaGroupList x)) =
          betaScan (0, 0) ((List.range k).flatMap (betaGroupList x)) ++
            betaScan st (betaGroupList x k) := by
        rw [hsplit, betaScan_append]
      refine ⟨fun r hr => ?_, ?_, ?_⟩
      · rw [hscan] at hr
        rcases List.mem_append.mp hr with hr | hr
        · obtain ⟨h1, h2, h3, h4, h5⟩ := ih1 r hr
          exact ⟨Nat.lt_succ_of_lt h1, h2, h3, h4, h5⟩
        · obtain ⟨h1, h2, h3, h4, h5⟩ := hg1 r hr
          exact ⟨by omega, h2, h1 ▸ h3, h1 ▸ h4, h1 ▸ h5⟩
      · rw [hscan, List.map_append, Nat.succ_mul, List.range_add]
        refine ih2.append ?_
        have hmap : (betaScan st (betaGroupList x k)).map (fun r => r.1.t * p.N₂ + r.1.b) =
            ((betaScan st (betaGroupList x k)).map fun r => r.1.b).map (fun b => k * p.N₂ + b) := by
          rw [List.map_map]
          refine List.map_congr_left fun r hr => ?_
          simp only [Function.comp_apply, (hg1 r hr).1]
        rw [hmap]
        exact hg2.map (k * p.N₂ + ·)
      · rw [hsplit, List.foldl_append]; exact Or.inl hg3
  obtain ⟨h1, h2, _⟩ := hprefix p.lTot le_rfl
  exact ⟨hraw_eq ▸ h1, hraw_eq ▸ h2⟩

/-- Gather `betaRaw` into a flat `lTot * N₂` table indexed by `t * N₂ + b`. -/
@[expose] def buildBetaTable (p : EvalParams) (betaRaw : List (BetaQuery × ℕ)) : List ℕ :=
  gatherByKey (p.lTot * p.N₂).size 0
    (betaRaw.map fun r => (r.1.t * p.N₂ + r.1.b, r.2)) (List.range (p.lTot * p.N₂))

/-- Group `betaRaw` by `(j, b)` into per-gate critical-bucket vectors. -/
@[expose] def buildBetaVecTable (p : EvalParams) (betaRaw : List (BetaQuery × ℕ)) : List (List ℕ) :=
  collectGrouped (p.M * p.N₂) p.K (betaRaw.map fun r => (r.1.j * p.N₂ + r.1.b, r.1.r, r.2))

/-- Group `sortedABkt` by `(a, j)` into per-gate bucket-index vectors. -/
@[expose] def buildBktVecTable (p : EvalParams) (sortedABkt : List (AItem × ℕ)) : List (List ℕ) :=
  collectGrouped (p.N₁ * p.M) p.K (sortedABkt.map fun r => (r.1.a * p.M + r.1.j, r.1.r, r.2))

/-- Flat `lTot * N₂` table of critical buckets `β_t(b)` for `x`. -/
@[expose] def betaTableOf (x : SymAndThrInstance) : List ℕ :=
  buildBetaTable (evalParamsOf x) (betaRawOf x)

/-- Flat `M * N₂` table of per-gate critical-bucket vectors for `x`. -/
@[expose] def betaVecTableOf (x : SymAndThrInstance) : List (List ℕ) :=
  buildBetaVecTable (evalParamsOf x) (betaRawOf x)

/-- Flat `N₁ * M` table of per-gate bucket-index vectors for `x`. -/
@[expose] def bktVecTableOf (x : SymAndThrInstance) : List (List ℕ) :=
  buildBktVecTable (evalParamsOf x) (sortedABktOf x)

theorem buildBetaTable_spec (x : SymAndThrInstance)
    (hvalid : ∀ g ∈ x.gates, ∀ L ∈ g, L.weights.length ≤ x.n) :
    betaTableOf x = (List.range ((evalParamsOf x).lTot * (evalParamsOf x).N₂)).map fun idx =>
      betaSpec (evalParamsOf x) (ltfMetaFrom 0 x.gates)
        (idx / (evalParamsOf x).N₂) (idx % (evalParamsOf x).N₂) := by
  let p := evalParamsOf x
  let ltfs := ltfMetaFrom 0 x.gates
  obtain ⟨hraw_mem, hraw_perm⟩ := buildBetaRaw_spec x hvalid
  have hnodup : (((betaRawOf x).map fun r => (r.1.t * p.N₂ + r.1.b, r.2)).map Prod.fst).Nodup := by
    rw [List.map_map]; exact hraw_perm.nodup_iff.mpr List.nodup_range
  dsimp only [betaTableOf, buildBetaTable]
  rw [gatherByKey_eq _ _ _ _ hnodup
    (fun q hq => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
      obtain ⟨ht, hb, _, _, _⟩ := hraw_mem r hr
      exact lt_of_lt_of_le (by nlinarith) (Nat.lt_size_self _).le)
    (fun q hq => lt_of_lt_of_le (List.mem_range.mp hq) (Nat.lt_size_self _).le)]
  refine List.map_congr_left fun idx hidx => ?_
  have hidx' := List.mem_range.mp hidx
  obtain ⟨r, hr, _, hkey⟩ := perm_filter_eq_singleton hraw_perm hidx'
  obtain ⟨_, hb, _, _, hval⟩ := hraw_mem r hr
  have hmem : (idx, r.2) ∈ (betaRawOf x).map fun r => (r.1.t * p.N₂ + r.1.b, r.2) :=
    List.mem_map.mpr ⟨r, hr, by rw [hkey]⟩
  rw [find?_eq_some_of_nodup_fst hnodup hmem]
  have hdiv : idx / (evalParamsOf x).N₂ = r.1.t := by rw [← hkey, mul_add_div_eq hb]
  have hmod : idx % (evalParamsOf x).N₂ = r.1.b := by rw [← hkey, mul_add_mod_eq hb]
  simp only [Option.elim_some, hval, hdiv, hmod]

private theorem collectGrouped_gateTable_filter_lt {α : Type*} (x : SymAndThrInstance)
    (H : ℕ) (mkGrp : ℕ → ℕ → ℕ) (jOf idxOf : ℕ → ℕ)
    (src : List α) (getT getJ getR getIdx getVal : α → ℕ) (specVal : ℕ → ℕ → ℕ)
    (hmk_eq : ∀ {j₁ j₂ idx₁ idx₂}, j₁ < x.gates.length → j₂ < x.gates.length →
      idx₁ < H → idx₂ < H → (mkGrp j₁ idx₁ = mkGrp j₂ idx₂ ↔ j₁ = j₂ ∧ idx₁ = idx₂))
    (hmem : ∀ u ∈ src, getT u < (evalParamsOf x).lTot ∧ getIdx u < H ∧
      getJ u = ((ltfMetaFrom 0 x.gates).getD (getT u) defaultLtfEntry).j ∧
      getR u = ((ltfMetaFrom 0 x.gates).getD (getT u) defaultLtfEntry).r ∧
      getVal u = specVal (getT u) (getIdx u))
    (hperm : (src.map fun u => getT u * H + getIdx u).Perm
      (List.range ((evalParamsOf x).lTot * H)))
    {g r₀ : ℕ} (hj : jOf g < x.gates.length) (hi : idxOf g < H)
    (hg_eq : g = mkGrp (jOf g) (idxOf g)) (hrg : r₀ < (x.gates.getD (jOf g) []).length) :
    ((src.map fun u => (mkGrp (getJ u) (getIdx u), getR u, getVal u)).filter
      fun p => p.1 == g && p.2.1 == r₀) =
    [(g, r₀, specVal (gateLtfOff x.gates (jOf g) + r₀) (idxOf g))] := by
  let p := evalParamsOf x
  let ltfs := ltfMetaFrom 0 x.gates
  have hmlen : ltfs.length = p.lTot :=
    (length_ltfMetaFrom 0 x.gates).trans (evalParams_lTot x).symm
  have hrg' : r₀ < x.gates[jOf g].length := by rwa [List.getD_eq_getElem _ _ hj] at hrg
  obtain ⟨ht_lt, hget_t⟩ := ltfMetaFrom_fwd x.gates 0 (jOf g) hj r₀ hrg'
  have hidx_l : (gateLtfOff x.gates (jOf g) + r₀) * H + idxOf g < p.lTot * H := by
    have : gateLtfOff x.gates (jOf g) + r₀ < p.lTot := hmlen ▸ ht_lt
    nlinarith
  obtain ⟨u, hu, hfilt, hkey⟩ := perm_filter_eq_singleton hperm hidx_l
  have hpred : (src.filter fun u => mkGrp (getJ u) (getIdx u) == g && getR u == r₀) =
      src.filter fun u =>
        getT u * H + getIdx u == (gateLtfOff x.gates (jOf g) + r₀) * H + idxOf g := by
    refine List.filter_congr fun u hu => ?_
    obtain ⟨hut, hui, huj, hur, _⟩ := hmem u hu
    have hutm : getT u < ltfs.length := hmlen.symm ▸ hut
    obtain ⟨_, hugj, _, _, hut_eq⟩ := ltfMetaFrom_rev x.gates 0 (getT u) hutm
    simp only [Nat.sub_zero] at hugj hut_eq
    rw [List.getD_eq_getElem _ _ hutm] at huj hur
    have hju : getJ u < x.gates.length := huj ▸ hugj
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, beq_iff_eq]
    conv_lhs => rw [hg_eq, hmk_eq hju hj hui hi]
    rw [pair_key_eq_iff hui hi]
    refine ⟨fun ⟨⟨hjeq, hieq⟩, hreq⟩ => ⟨by rw [hut_eq, ← huj, ← hur, hjeq, hreq], hieq⟩,
      fun ⟨hteq, hieq⟩ => ?_⟩
    have hlt_eq : ltfs[getT u]'hutm = ⟨jOf g, r₀, x.gates[jOf g][r₀]⟩ := by
      dsimp only [ltfs]
      simp only [hteq]
      simpa only [Nat.zero_add] using hget_t
    exact ⟨⟨by rw [huj, hlt_eq], hieq⟩, by rw [hur, hlt_eq]⟩
  rw [List.filter_map]
  change (src.filter fun u => mkGrp (getJ u) (getIdx u) == g && getR u == r₀).map _ = _
  rw [hpred, hfilt, List.map_singleton]
  obtain ⟨_, hui, _, _, huval⟩ := hmem u hu
  obtain ⟨hteq, hieq⟩ := (pair_key_eq_iff hui hi).mp hkey
  have hu_in : u ∈ src.filter fun u => mkGrp (getJ u) (getIdx u) == g && getR u == r₀ := by
    rw [hpred, hfilt]
    exact List.mem_singleton_self u
  obtain ⟨hg_u, hr_u⟩ := (Bool.and_eq_true _ _).mp (List.mem_filter.mp hu_in).2
  rw [beq_iff_eq.mp hg_u, beq_iff_eq.mp hr_u, huval, hteq, hieq]

/-- Shared specification for gathering `(t, idx) ↦ val` tables into `(j, idx) ↦ [val(j, r, idx)]`
vectors via `collectGrouped`. -/
private theorem collectGrouped_gateTable_spec {α : Type*} (x : SymAndThrInstance)
    (H N_grp : ℕ) (mkGrp : ℕ → ℕ → ℕ) (jOf idxOf : ℕ → ℕ)
    (src : List α) (getT getJ getR getIdx getVal : α → ℕ) (specVal : ℕ → ℕ → ℕ)
    (hj_lt : ∀ g < N_grp, jOf g < x.gates.length)
    (hidx_lt : ∀ g < N_grp, idxOf g < H)
    (hmk_lt : ∀ j < x.gates.length, ∀ idx < H, mkGrp j idx < N_grp)
    (hmk_inv : ∀ g < N_grp, mkGrp (jOf g) (idxOf g) = g)
    (hmk_eq : ∀ {j₁ j₂ idx₁ idx₂}, j₁ < x.gates.length → j₂ < x.gates.length →
      idx₁ < H → idx₂ < H → (mkGrp j₁ idx₁ = mkGrp j₂ idx₂ ↔ j₁ = j₂ ∧ idx₁ = idx₂))
    (hmem : ∀ u ∈ src, getT u < (evalParamsOf x).lTot ∧ getIdx u < H ∧
      getJ u = ((ltfMetaFrom 0 x.gates).getD (getT u) defaultLtfEntry).j ∧
      getR u = ((ltfMetaFrom 0 x.gates).getD (getT u) defaultLtfEntry).r ∧
      getVal u = specVal (getT u) (getIdx u))
    (hperm : (src.map fun u => getT u * H + getIdx u).Perm
      (List.range ((evalParamsOf x).lTot * H))) :
    collectGrouped N_grp (evalParamsOf x).K
      (src.map fun u => (mkGrp (getJ u) (getIdx u), getR u, getVal u)) =
    (List.range N_grp).map fun g =>
      (List.range (x.gates.getD (jOf g) []).length).map fun r =>
        specVal (gateLtfOff x.gates (jOf g) + r) (idxOf g) := by
  let p := evalParamsOf x
  let ltfs := ltfMetaFrom 0 x.gates
  have hK : p.K = x.maxFanIn := evalParams_K x
  have hmlen : ltfs.length = p.lTot :=
    (length_ltfMetaFrom 0 x.gates).trans (evalParams_lTot x).symm
  refine collectGrouped_spec N_grp p.K _ (fun g => (x.gates.getD (jOf g) []).length)
    (fun g r => specVal (gateLtfOff x.gates (jOf g) + r) (idxOf g))
    (fun g hg => by
      have hj := hj_lt g hg
      rw [hK, List.getD_eq_getElem _ _ hj]
      exact le_listMax (f := List.length) (List.getElem_mem hj))
    (fun g' r' v' hq => by
      obtain ⟨u, hu, heq⟩ := List.mem_map.mp hq
      rcases heq with ⟨rfl, rfl, rfl⟩
      obtain ⟨ht, hi, hj, hr, _⟩ := hmem u hu
      have htm : getT u < ltfs.length := hmlen.symm ▸ ht
      obtain ⟨_, hgj, hgr, _, _⟩ := ltfMetaFrom_rev x.gates 0 (getT u) htm
      simp only [Nat.sub_zero] at hgj hgr
      rw [List.getD_eq_getElem _ _ htm] at hj hr
      have hju : getJ u < x.gates.length := hj ▸ hgj
      have hg_lt := hmk_lt _ hju _ hi
      have hje : jOf (mkGrp (getJ u) (getIdx u)) = getJ u :=
        ((hmk_eq (hj_lt _ hg_lt) hju (hidx_lt _ hg_lt) hi).mp (hmk_inv _ hg_lt)).1
      refine ⟨hg_lt, ?_⟩
      rw [hje, List.getD_eq_getElem _ _ hju, hr]
      simpa [hj] using hgr)
    (fun g hg r₀ _ => ?_)
  rw [show _ = ((src.map fun u => (mkGrp (getJ u) (getIdx u), getR u, getVal u)).filter
      fun p => p.1 == g && p.2.1 == r₀) from List.filter_congr fun ⟨_, _, _⟩ _ => rfl]
  have hj := hj_lt g hg
  have hi := hidx_lt g hg
  have hg_eq := (hmk_inv g hg).symm
  by_cases hrg : r₀ < (x.gates.getD (jOf g) []).length
  · simp only [hrg, ↓reduceIte]
    exact collectGrouped_gateTable_filter_lt x H mkGrp jOf idxOf src
      getT getJ getR getIdx getVal specVal hmk_eq hmem hperm hj hi hg_eq hrg
  · simp only [hrg, ↓reduceIte]
    rw [List.filter_map, List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro u hu
    obtain ⟨hut, hui, huj, hur, _⟩ := hmem u hu
    have hutm : getT u < ltfs.length := hmlen.symm ▸ hut
    obtain ⟨_, hugj, hugr, _, _⟩ := ltfMetaFrom_rev x.gates 0 (getT u) hutm
    simp only [Nat.sub_zero] at hugj hugr
    rw [List.getD_eq_getElem _ _ hutm] at huj hur
    have hju : getJ u < x.gates.length := huj ▸ hugj
    simp only [Function.comp_apply, Bool.and_eq_true, beq_iff_eq]
    rw [hg_eq, hmk_eq hju hj hui hi]
    rintro ⟨⟨hjeq, _⟩, hreq⟩
    rw [List.getD_eq_getElem _ _ hj] at hrg
    have hugr' : (ltfs[getT u]'hutm).r < x.gates[jOf g].length := by
      have hje : (ltfs[getT u]'hutm).j = jOf g := by rw [← huj, hjeq]
      have hlen_eq : x.gates[jOf g].length =
          x.gates[(ltfMetaFrom 0 x.gates)[getT u].j].length := by
        rw [← List.getD_eq_getElem x.gates [] hj, ← List.getD_eq_getElem x.gates [] hugj]
        congr 2
        exact hje.symm
      dsimp only [ltfs]; omega
    exact hrg (hreq ▸ hur ▸ hugr')

theorem buildBetaVecTable_spec (x : SymAndThrInstance)
    (hvalid : ∀ g ∈ x.gates, ∀ L ∈ g, L.weights.length ≤ x.n) :
    betaVecTableOf x = (List.range ((evalParamsOf x).M * (evalParamsOf x).N₂)).map fun g =>
      (List.range (x.gates.getD (g / (evalParamsOf x).N₂) []).length).map fun r =>
        betaSpec (evalParamsOf x) (ltfMetaFrom 0 x.gates)
          (gateLtfOff x.gates (g / (evalParamsOf x).N₂) + r) (g % (evalParamsOf x).N₂) := by
  have hM := evalParams_M x
  have hN2_pos := evalParams_N2_pos x
  obtain ⟨hraw_mem, hraw_perm⟩ := buildBetaRaw_spec x hvalid
  exact collectGrouped_gateTable_spec x (evalParamsOf x).N₂
    ((evalParamsOf x).M * (evalParamsOf x).N₂) (fun j b => j * (evalParamsOf x).N₂ + b)
    (· / (evalParamsOf x).N₂) (· % (evalParamsOf x).N₂) (betaRawOf x)
    (fun u => u.1.t) (fun u => u.1.j) (fun u => u.1.r) (fun u => u.1.b) Prod.snd
    (betaSpec (evalParamsOf x) (ltfMetaFrom 0 x.gates))
    (fun g hg => hM ▸ Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm]))
    (fun g _ => Nat.mod_lt g hN2_pos)
    (fun j hj b hb => by rw [hM]; nlinarith)
    (fun g _ => div_mul_add_mod g _)
    (fun _ _ hb1 hb2 => pair_key_eq_iff hb1 hb2) hraw_mem hraw_perm

private theorem sortedABkt_mem_and_perm (x : SymAndThrInstance)
    (hvalid : ∀ g ∈ x.gates, ∀ L ∈ g, L.weights.length ≤ x.n) :
    let p := evalParamsOf x
    let ltfs := ltfMetaFrom 0 x.gates
    (∀ q ∈ sortedABktOf x, q.1.t < p.lTot ∧ q.1.a < p.N₁ ∧
      q.1.j = (ltfs.getD q.1.t defaultLtfEntry).j ∧
      q.1.r = (ltfs.getD q.1.t defaultLtfEntry).r ∧
      q.2 = bktOfA p ltfs q.1.t q.1.a) ∧
    ((sortedABktOf x).map fun q => q.1.t * p.N₁ + q.1.a).Perm (List.range (p.lTot * p.N₁)) := by
  intro p ltfs
  constructor
  · intro q hq
    rw [sortedABkt_eq_flatMap x hvalid, List.mem_flatMap] at hq
    obtain ⟨t, ht, hp⟩ := hq; have ht' := List.mem_range.mp ht
    obtain ⟨pos, hpos, rfl⟩ := List.mem_map.mp hp; have hpos' := List.mem_range.mp hpos
    obtain ⟨hgl, _, hgm, _⟩ := groupSortedA_spec x hvalid ht'
    have hpos_g : pos < (groupSortedA p ltfs t).length := by
      dsimp only [p, ltfs] at hpos' ⊢; omega
    have hgd := List.getD_eq_getElem (groupSortedA p ltfs t) defaultAItem hpos_g
    obtain ⟨h1, h2, h3, h4, _⟩ := hgm _ (List.getElem_mem hpos_g)
    have hpeq := (posOfA_spec x hvalid ht' h4).2 pos hpos_g rfl
    rw [hgd]
    refine ⟨by rw [h1]; exact ht', h4, by rw [h1]; exact h2, by rw [h1]; exact h3, ?_⟩
    dsimp only [bktOfA]; rw [h1, ← hpeq]
  · rw [sortedABkt_eq_flatMap x hvalid, List.map_flatMap, range_mul_eq_flatMap]
    refine perm_flatMap_congr fun t ht => ?_
    have ht' := List.mem_range.mp ht
    obtain ⟨hgl, hgp, hgm, _⟩ := groupSortedA_spec x hvalid ht'
    have hmap : ((List.range p.N₁).map fun pos =>
        ((groupSortedA p ltfs t).getD pos defaultAItem, pos / p.bucketSz)).map
        (fun q => q.1.t * p.N₁ + q.1.a) =
        ((groupSortedA p ltfs t).map AItem.a).map (fun a => t * p.N₁ + a) := by
      dsimp only [p, ltfs]
      refine List.ext_getElem (by simp [hgl]) fun pos h1 h2 => ?_
      have hpos' : pos < (evalParamsOf x).N₁ := by simpa using h1
      have hpos_g : pos < (groupSortedA (evalParamsOf x) (ltfMetaFrom 0 x.gates) t).length := by
        omega
      have hgd := List.getD_eq_getElem (groupSortedA (evalParamsOf x) (ltfMetaFrom 0 x.gates) t)
        defaultAItem hpos_g
      have hit_t := (hgm _ (List.getElem_mem hpos_g)).1
      simp only [List.getElem_map, List.getElem_range]
      rw [hgd, hit_t]
    rw [hmap]
    exact hgp.map (t * p.N₁ + ·)

theorem buildBktVecTable_spec (x : SymAndThrInstance)
    (hvalid : ∀ g ∈ x.gates, ∀ L ∈ g, L.weights.length ≤ x.n) :
    bktVecTableOf x = (List.range ((evalParamsOf x).N₁ * (evalParamsOf x).M)).map fun g =>
      (List.range (x.gates.getD (g % (evalParamsOf x).M) []).length).map fun r =>
        bktOfA (evalParamsOf x) (ltfMetaFrom 0 x.gates)
          (gateLtfOff x.gates (g % (evalParamsOf x).M) + r) (g / (evalParamsOf x).M) := by
  have hM := evalParams_M x
  obtain ⟨hsb_mem, hsb_perm⟩ := sortedABkt_mem_and_perm x hvalid
  exact collectGrouped_gateTable_spec x (evalParamsOf x).N₁
    ((evalParamsOf x).N₁ * (evalParamsOf x).M) (fun j a => a * (evalParamsOf x).M + j)
    (· % (evalParamsOf x).M) (· / (evalParamsOf x).M) (sortedABktOf x)
    (fun u => u.1.t) (fun u => u.1.j) (fun u => u.1.r) (fun u => u.1.a) Prod.snd
    (bktOfA (evalParamsOf x) (ltfMetaFrom 0 x.gates))
    (fun g hg => by
      have hMp : 0 < (evalParamsOf x).M :=
        Nat.pos_of_ne_zero fun h0 => by simp [h0] at hg
      exact hM ▸ Nat.mod_lt g hMp)
    (fun g hg => Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm]))
    (fun j hj a ha => by rw [hM]; nlinarith)
    (fun g _ => div_mul_add_mod g _)
    (fun hj1 hj2 _ _ => by rw [pair_key_eq_iff (hM.symm ▸ hj1) (hM.symm ▸ hj2), and_comm])
    hsb_mem hsb_perm

end Cslib.Circuits.Boolean.SymAnd.ThrEval
