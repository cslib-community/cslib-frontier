/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.ApproximateMembership.BloomFilter
public import CslibFrontier.Probability.LocalitySensitiveHash

import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.LocalitySensitiveHash.BitSampling
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Unbalanced fuzzy PSI from banded LSH and partitioned Bloom filters (ideal-OPRF hybrid)

Falzon, Athanasiou, Hetz, Koster and Markatou [FalzonAthanasiouHetzKosterMarkatou2026] build
unbalanced fuzzy private set intersection from a *fuzzy probabilistic data structure*: the server
hashes its large database `Y` with `L` bands of `k`-row locality-sensitive hashes (LSH), maps each
bucket through an oblivious pseudorandom function (OPRF), and stores the tokens in compact filters
sent to the client offline. Online, the client obtains the OPRF tokens of the buckets of each of
its points and declares a point a match when some band's filter accepts its token.

This file formalizes that data flow in an **ideal-OPRF hybrid**. It is original analysis after
[FalzonAthanasiouHetzKosterMarkatou2026], not a statement of that paper's theorems: each band's
OPRF is a uniformly random permutation of buckets handed to the client by the ideal functionality,
the server sees only the client's buckets blinded by uniform group elements, the compact filters
are partitioned Bloom filters with uniform hashes, and private information retrieval is omitted.
The execution `idealOPRFExecution` satisfies:

* **Correctness.** A client point near some `y ∈ Y` is missed with probability at most
  `(1 - p₁ ^ k) ^ L` (`idealOPRFExecution_false_negative_le`); a client point far from all of `Y`
  is accepted with probability at most `L * (|Y| * p₂ ^ k + (1 - (1 - 1 / m) ^ |Y|) ^ h)`
  (`idealOPRFExecution_false_positive_le`), for any `(p₁, p₂)`-sensitive LSH family.
* **Client privacy.** The server's view is exactly simulated from `Y` and the client set size
  (`idealOPRFExecution_serverView_eq_sim`).

The offline message is `L` filters of `h * m` bits and the online message is `n * L` group
elements; both sizes are fixed by the types of `ServerView`.

## Main definitions

* `ServerView`, `Execution`: the server's randomness, offline filters and online queries, and the
  client's match bits.
* `idealOPRFExecution`, `serverSim`: the execution distribution and the server-view simulator.

## References

* [F. Falzon, A. Athanasiou, L. Hetz, T. O. Koster and E. A. Markatou, *Fuzzy Private Set
  Intersection with Large Databases via Locality-Sensitive
  Hashing*][FalzonAthanasiouHetzKosterMarkatou2026]
-/

public section

namespace Cslib.Crypto.Protocols.LSHFilterFPSI

open Cslib.Probability Cslib.DataStructure.ApproximateMembership

/-- The server's view of `idealOPRFExecution`: its setup randomness, the offline filters it sends,
and the `n * L` blinded online queries it receives. -/
structure ServerView (ι β G : Type*) (k L h m n : ℕ) where
  /-- The row seeds of the `L` bands of `k`-row LSH. -/
  lshSeeds : Fin L → Fin k → ι
  /-- The `h` slice hashes of each band's partitioned Bloom filter. -/
  filterHashes : Fin L → Fin h → (Fin k → β) → Fin m
  /-- Each band's ideal OPRF: a permutation of buckets. -/
  oprfKeys : Fin L → Equiv.Perm (Fin k → β)
  /-- The offline filters sent to the client, one per band. -/
  filters : Fin L → PartitionedBloomFilter h m
  /-- The blinded online queries, one per client point and band. -/
  queries : Fin n → Fin L → G

/-- A run of `idealOPRFExecution`: the server's view and the client's match bit per point. -/
structure Execution (ι β G : Type*) (k L h m n : ℕ) where
  /-- The server's view. -/
  serverView : ServerView ι β G k L h m n
  /-- The client's match bit for each of its points. -/
  clientOutput : Fin n → Bool

variable {ι Point β G : Type*}

/-- The token of `z`'s band-`j` bucket under the view's LSH seeds and OPRF. -/
private def token {k L h m n : ℕ} (hash : ι → Point → β) (v : ServerView ι β G k L h m n)
    (j : Fin L) (z : Point) : Fin k → β :=
  v.oprfKeys j (andHash hash k (v.lshSeeds j) z)

/-- The offline filters: band `j` stores the OPRF tokens of the band-`j` buckets of `Y`. -/
private def buildFilters [DecidableEq β] {k L h m : ℕ} (hash : ι → Point → β) (Y : Finset Point)
    (seeds : Fin L → Fin k → ι) (keys : Fin L → Equiv.Perm (Fin k → β))
    (H : Fin L → Fin h → (Fin k → β) → Fin m) : Fin L → PartitionedBloomFilter h m :=
  fun j => PartitionedBloomFilter.build (H j) (Y.image fun y => keys j (andHash hash k (seeds j) y))

/-- The run determined by all sampled randomness. -/
private def mkExecution [DecidableEq β] [Add G] {k L h m n : ℕ} (hash : ι → Point → β)
    (encode : (Fin k → β) → G) (Y : Finset Point) (X : Fin n → Point)
    (seeds : Fin L → Fin k → ι) (keys : Fin L → Equiv.Perm (Fin k → β))
    (H : Fin L → Fin h → (Fin k → β) → Fin m) (blinds : Fin n → Fin L → G) :
    Execution ι β G k L h m n :=
  let v : ServerView ι β G k L h m n :=
    ⟨seeds, H, keys, buildFilters hash Y seeds keys H,
      fun i j => encode (andHash hash k (seeds j) (X i)) + blinds i j⟩
  ⟨v, fun i => decide (∃ j, PartitionedBloomFilter.query (H j) (v.filters j)
    (token hash v j (X i)) = true)⟩

/-- **Unbalanced fuzzy PSI in the ideal-OPRF hybrid.** The server holds `Y`, the client holds
`X : Fin n → Point`. Sample `L` bands of `k` LSH row seeds from `seed`, a uniform permutation of
buckets per band (the ideal OPRF) and uniform partitioned-Bloom-filter hashes per band. The server
sends one filter per band storing the OPRF tokens of its buckets of `Y`; for each point and band
the client sends its bucket blinded by a uniform element of `G`, receives the OPRF token, and
outputs `true` for `X i` when some band's filter accepts. -/
noncomputable def idealOPRFExecution [Fintype β] [DecidableEq β] [AddCommGroup G] [Fintype G]
    (seed : PMF ι) (hash : ι → Point → β) (k L h m n : ℕ) [NeZero m]
    (encode : (Fin k → β) → G) (Y : Finset Point) (X : Fin n → Point) :
    PMF (Execution ι β G k L h m n) :=
  (PMF.iid (PMF.iid seed k) L).bind fun seeds =>
    (PMF.iid (PMF.uniformOfFintype (Equiv.Perm (Fin k → β))) L).bind fun keys =>
      (PMF.iid (PMF.uniformOfFintype (Fin h → (Fin k → β) → Fin m)) L).bind fun H =>
        (PMF.uniformOfFintype (Fin n → Fin L → G)).map fun blinds =>
          mkExecution hash encode Y X seeds keys H blinds

/-- The server-view simulator: samples the server's randomness and filters for `Y` as in
`idealOPRFExecution`, and uniform online queries. It does not see the client's points. -/
noncomputable def serverSim [Fintype β] [DecidableEq β] [AddCommGroup G] [Fintype G]
    (seed : PMF ι) (hash : ι → Point → β) (k L h m n : ℕ) [NeZero m] (Y : Finset Point) :
    PMF (ServerView ι β G k L h m n) :=
  (PMF.iid (PMF.iid seed k) L).bind fun seeds =>
    (PMF.iid (PMF.uniformOfFintype (Equiv.Perm (Fin k → β))) L).bind fun keys =>
      (PMF.iid (PMF.uniformOfFintype (Fin h → (Fin k → β) → Fin m)) L).bind fun H =>
        (PMF.uniformOfFintype (Fin n → Fin L → G)).map fun queries =>
          ⟨seeds, H, keys, buildFilters hash Y seeds keys H, queries⟩

/-- **Client privacy (ideal-OPRF hybrid).** The server's view is distributed exactly as
`serverSim`, which sees only `Y` and the client set size `n`. -/
theorem idealOPRFExecution_serverView_eq_sim [Fintype β] [DecidableEq β] [AddCommGroup G]
    [Fintype G] (seed : PMF ι) (hash : ι → Point → β) (k L h m n : ℕ) [NeZero m]
    (encode : (Fin k → β) → G) (Y : Finset Point) (X : Fin n → Point) :
    (idealOPRFExecution seed hash k L h m n encode Y X).map Execution.serverView =
      serverSim seed hash k L h m n Y := by
  simp only [idealOPRFExecution, serverSim, mkExecution, PMF.map_bind, PMF.map_comp,
    Function.comp_def]
  refine congrArg _ (funext fun seeds => ?_)
  refine congrArg _ (funext fun keys => ?_)
  refine congrArg _ (funext fun H => ?_)
  relabel_uniform Equiv.addLeft fun i j => encode (andHash hash k (seeds j) (X i))

/-- A band in which `X i` shares its bucket with some `y ∈ Y` makes the client accept `X i`. -/
private theorem mkExecution_clientOutput [DecidableEq β] [Add G] {k L h m n : ℕ}
    (hash : ι → Point → β) (encode : (Fin k → β) → G) (Y : Finset Point) (X : Fin n → Point)
    (seeds : Fin L → Fin k → ι) (keys : Fin L → Equiv.Perm (Fin k → β))
    (H : Fin L → Fin h → (Fin k → β) → Fin m) (blinds : Fin n → Fin L → G) {i : Fin n}
    {y : Point} (hy : y ∈ Y) {j : Fin L}
    (hj : andHash hash k (seeds j) y = andHash hash k (seeds j) (X i)) :
    (mkExecution hash encode Y X seeds keys H blinds).clientOutput i = true :=
  decide_eq_true ⟨j, PartitionedBloomFilter.query_build_of_mem (H j)
    (Finset.mem_image.mpr ⟨y, hy, congrArg (keys j) hj⟩)⟩

/-- **False negatives.** If `X i` is near some `y ∈ Y`, the client outputs `false` for `X i` with
probability at most `(1 - p₁ ^ k) ^ L`: the filters have no false negatives, so a miss needs all
`L` bands to separate `y` from `X i`. -/
theorem idealOPRFExecution_false_negative_le [Fintype β] [DecidableEq β] [AddCommGroup G]
    [Fintype G] {seed : PMF ι} {hash : ι → Point → β} {near far : Point → Point → Prop}
    {p₁ p₂ : ℝ} (hLSH : IsLocalitySensitive (collisionProb seed hash) near far p₁ p₂)
    (hp₁ : 0 ≤ p₁) (k L h m n : ℕ) [NeZero m] (encode : (Fin k → β) → G) (Y : Finset Point)
    (X : Fin n → Point) {i : Fin n} {y : Point} (hy : y ∈ Y) (hnear : near y (X i)) :
    ((idealOPRFExecution seed hash k L h m n encode Y X).toOuterMeasure
      {e | e.clientOutput i = false}).toReal ≤ (1 - p₁ ^ k) ^ L := by
  let hit : Set (Fin L → Fin k → ι) :=
    {s | ∃ j, andHash hash k (s j) y = andHash hash k (s j) (X i)}
  let kernel : (Fin L → Fin k → ι) → PMF (Execution ι β G k L h m n) := fun s =>
    (PMF.iid (PMF.uniformOfFintype (Equiv.Perm (Fin k → β))) L).bind fun keys =>
      (PMF.iid (PMF.uniformOfFintype (Fin h → (Fin k → β) → Fin m)) L).bind fun H =>
        (PMF.uniformOfFintype (Fin n → Fin L → G)).map fun blinds =>
          mkExecution hash encode Y X s keys H blinds
  have hstep : ∀ s ∈ (PMF.iid (PMF.iid seed k) L).support, s ∈ hit →
      ((kernel s).toOuterMeasure {e | e.clientOutput i = false}).toReal ≤ 0 := by
    rintro s - ⟨j, hj⟩
    suffices h0 : (kernel s).toOuterMeasure {e | e.clientOutput i = false} = 0 by
      rw [h0, ENNReal.toReal_zero]
    refine le_antisymm ?_ zero_le
    refine PMF.toOuterMeasure_bind_le _ _ _ fun keys => ?_
    refine PMF.toOuterMeasure_bind_le _ _ _ fun H => ?_
    rw [PMF.toOuterMeasure_map_apply]
    have hempty : mkExecution hash encode Y X s keys H ⁻¹' {e | e.clientOutput i = false} = ∅ := by
      ext blinds
      simp [mkExecution_clientOutput hash encode Y X s keys H blinds hy hj]
    rw [hempty, MeasureTheory.measure_empty]
  have hfail := PMF.toOuterMeasure_bind_failure_toReal_le (PMF.iid (PMF.iid seed k) L) kernel hit
    {e | e.clientOutput i = false} le_rfl hstep
  have hmiss : ((PMF.iid (PMF.iid seed k) L).toOuterMeasure hitᶜ).toReal =
      (1 - collisionProb seed hash y (X i) ^ k) ^ L := by
    have hset : hitᶜ = {s | ∀ j, s j ∈
        {t : Fin k → ι | andHash hash k t y = andHash hash k t (X i)}ᶜ} := by
      ext s
      simp [hit]
    rw [hset, PMF.toOuterMeasure_iid_forall, ENNReal.toReal_pow, PMF.toOuterMeasure_toReal_compl,
      ← collisionProb_andHash]
    rfl
  rw [hmiss, add_zero] at hfail
  refine hfail.trans (pow_le_pow_left₀ ?_ ?_ L)
  · exact sub_nonneg.mpr (pow_le_one₀ (collisionProb_nonneg _ _ _ _) (collisionProb_le_one _ _ _ _))
  · exact sub_le_sub_left (pow_le_pow_left₀ hp₁ (hLSH.le_of_near _ _ hnear) k) 1

/-- Union bound over `Y` for one band's LSH: if `x` is far from every `y ∈ Y`, some `y ∈ Y` shares
`x`'s `k`-row bucket with probability at most `|Y| * p₂ ^ k`. -/
private theorem band_collision_le {seed : PMF ι} {hash : ι → Point → β}
    {near far : Point → Point → Prop} {p₁ p₂ : ℝ}
    (hLSH : IsLocalitySensitive (collisionProb seed hash) near far p₁ p₂) (k : ℕ)
    (Y : Finset Point) (x : Point) (hfar : ∀ y ∈ Y, far y x) :
    ((PMF.iid seed k).toOuterMeasure
      {s | ∃ y ∈ Y, andHash hash k s y = andHash hash k s x}).toReal ≤ (Y.card : ℝ) * p₂ ^ k := by
  have hU : {s : Fin k → ι | ∃ y ∈ Y, andHash hash k s y = andHash hash k s x} =
      ⋃ y ∈ Y, {s | andHash hash k s y = andHash hash k s x} := by
    ext s
    simp
  rw [hU]
  calc _ ≤ ∑ y ∈ Y, ((PMF.iid seed k).toOuterMeasure
          {s | andHash hash k s y = andHash hash k s x}).toReal :=
        PMF.toOuterMeasure_toReal_biUnion_finset_le _ Y _
    _ ≤ ∑ _y ∈ Y, p₂ ^ k := Finset.sum_le_sum fun y hy => by
        change collisionProb (PMF.iid seed k) (andHash hash k) y x ≤ p₂ ^ k
        rw [collisionProb_andHash]
        exact pow_le_pow_left₀ (collisionProb_nonneg _ _ _ _) (hLSH.le_of_far y x (hfar y hy)) k
    _ = (Y.card : ℝ) * p₂ ^ k := by simp

/-- One band's acceptance experiment for `x`: LSH seeds, OPRF, filter hashes, then the query. -/
private noncomputable def bandExperiment [Fintype β] [DecidableEq β] (seed : PMF ι)
    (hash : ι → Point → β) (k h m : ℕ) [NeZero m] (Y : Finset Point) (x : Point) : PMF Bool :=
  (PMF.iid seed k).bind fun s =>
    (PMF.uniformOfFintype (Equiv.Perm (Fin k → β))).bind fun π =>
      (PMF.uniformOfFintype (Fin h → (Fin k → β) → Fin m)).map fun H =>
        PartitionedBloomFilter.query H
          (PartitionedBloomFilter.build H (Y.image fun y => π (andHash hash k s y)))
          (π (andHash hash k s x))

/-- One band accepts `x` far from all of `Y` with probability at most
`|Y| * p₂ ^ k + (1 - (1 - 1 / m) ^ |Y|) ^ h`: either LSH collides, or the filter errs. -/
private theorem bandExperiment_le [Fintype β] [DecidableEq β] {seed : PMF ι}
    {hash : ι → Point → β} {near far : Point → Point → Prop} {p₁ p₂ : ℝ}
    (hLSH : IsLocalitySensitive (collisionProb seed hash) near far p₁ p₂) (k h m : ℕ) [NeZero m]
    (Y : Finset Point) (x : Point) (hfar : ∀ y ∈ Y, far y x) :
    ((bandExperiment seed hash k h m Y x).toOuterMeasure {b | b = true}).toReal ≤
      (Y.card : ℝ) * p₂ ^ k + (1 - (1 - 1 / (m : ℝ)) ^ Y.card) ^ h := by
  let sep : Set (Fin k → ι) := {s | ∀ y ∈ Y, andHash hash k s y ≠ andHash hash k s x}
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast (NeZero.one_le : 1 ≤ m)
  have h0 : 0 ≤ 1 - 1 / (m : ℝ) := sub_nonneg.mpr ((div_le_one (by linarith)).mpr hm)
  have h1 : 1 - 1 / (m : ℝ) ≤ 1 := by linarith [one_div_nonneg.mpr (zero_le_one.trans hm)]
  have herr : 0 ≤ (1 - (1 - 1 / (m : ℝ)) ^ Y.card) ^ h :=
    pow_nonneg (sub_nonneg.mpr (pow_le_one₀ h0 h1)) h
  have hfail := PMF.toOuterMeasure_bind_failure_toReal_le (PMF.iid seed k)
    (fun s => (PMF.uniformOfFintype (Equiv.Perm (Fin k → β))).bind fun π =>
      (PMF.uniformOfFintype (Fin h → (Fin k → β) → Fin m)).map fun H =>
        PartitionedBloomFilter.query H
          (PartitionedBloomFilter.build H (Y.image fun y => π (andHash hash k s y)))
          (π (andHash hash k s x))) sep {b | b = true} herr fun s _ hs => by
      refine ENNReal.toReal_le_of_le_ofReal herr (PMF.toOuterMeasure_bind_le _ _ _ fun π => ?_)
      have hb : π (andHash hash k s x) ∉ Y.image fun y => π (andHash hash k s y) := by
        rintro hmem
        obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hmem
        exact hs y hy (π.injective he)
      rw [PMF.toOuterMeasure_map_apply]
      exact ENNReal.le_ofReal_iff_toReal_le (PMF.toOuterMeasure_ne_top _ _) herr |>.mpr
        (PartitionedBloomFilter.fp_prob_le_of_card_le h m hb Finset.card_image_le)
  have hsepC : sepᶜ = {s | ∃ y ∈ Y, andHash hash k s y = andHash hash k s x} := by
    ext s
    simp [sep]
  rw [hsepC] at hfail
  change ((bandExperiment seed hash k h m Y x).toOuterMeasure _).toReal ≤ _ at hfail
  linarith [band_collision_le hLSH k Y x hfar]

/-- Band `j`'s acceptance of `X i` in `idealOPRFExecution` is distributed as `bandExperiment`. -/
private theorem bandHit_eq [Fintype β] [DecidableEq β] [AddCommGroup G] [Fintype G]
    (seed : PMF ι) (hash : ι → Point → β) (k L h m n : ℕ) [NeZero m]
    (encode : (Fin k → β) → G) (Y : Finset Point) (X : Fin n → Point) (i : Fin n) (j : Fin L) :
    (idealOPRFExecution seed hash k L h m n encode Y X).map (fun e =>
      PartitionedBloomFilter.query (e.serverView.filterHashes j) (e.serverView.filters j)
        (token hash e.serverView j (X i))) = bandExperiment seed hash k h m Y (X i) := by
  simp only [idealOPRFExecution, bandExperiment, mkExecution, buildFilters, token, PMF.map_bind,
    PMF.map_comp, Function.comp_def]
  conv_rhs => rw [← PMF.iid_map_eval (PMF.iid seed k) j, PMF.bind_map]
  refine congrArg ((PMF.iid (PMF.iid seed k) L).bind ·) (funext fun s => ?_)
  dsimp only [Function.comp_def]
  conv_rhs => rw [← PMF.iid_map_eval (PMF.uniformOfFintype (Equiv.Perm (Fin k → β))) j,
    PMF.bind_map]
  refine congrArg ((PMF.iid (PMF.uniformOfFintype (Equiv.Perm (Fin k → β))) L).bind ·)
    (funext fun π => ?_)
  dsimp only [Function.comp_def]
  conv_rhs => rw [← PMF.iid_map_eval (PMF.uniformOfFintype (Fin h → (Fin k → β) → Fin m)) j,
    PMF.map_comp]
  change (PMF.iid (PMF.uniformOfFintype (Fin h → (Fin k → β) → Fin m)) L).bind
    (fun H => (PMF.uniformOfFintype (Fin n → Fin L → G)).map (Function.const _
      (PartitionedBloomFilter.query (H j)
        (PartitionedBloomFilter.build (H j) (Y.image fun y => π j (andHash hash k (s j) y)))
        (π j (andHash hash k (s j) (X i)))))) = _
  simp_rw [PMF.map_const]
  rfl

/-- **False positives.** If `X i` is far from every `y ∈ Y`, the client outputs `true` for `X i`
with probability at most `L * (|Y| * p₂ ^ k + (1 - (1 - 1 / m) ^ |Y|) ^ h)`: a union bound over
bands, each failing by an LSH collision or a filter false positive. -/
theorem idealOPRFExecution_false_positive_le [Fintype β] [DecidableEq β] [AddCommGroup G]
    [Fintype G] {seed : PMF ι} {hash : ι → Point → β} {near far : Point → Point → Prop}
    {p₁ p₂ : ℝ} (hLSH : IsLocalitySensitive (collisionProb seed hash) near far p₁ p₂)
    (k L h m n : ℕ) [NeZero m] (encode : (Fin k → β) → G) (Y : Finset Point)
    (X : Fin n → Point) {i : Fin n} (hfar : ∀ y ∈ Y, far y (X i)) :
    ((idealOPRFExecution seed hash k L h m n encode Y X).toOuterMeasure
      {e | e.clientOutput i = true}).toReal ≤
      L * ((Y.card : ℝ) * p₂ ^ k + (1 - (1 - 1 / (m : ℝ)) ^ Y.card) ^ h) := by
  let μ := idealOPRFExecution seed hash k L h m n encode Y X
  let B : Fin L → Set (Execution ι β G k L h m n) := fun j =>
    {e | PartitionedBloomFilter.query (e.serverView.filterHashes j) (e.serverView.filters j)
      (token hash e.serverView j (X i)) = true}
  have hsub : (μ.toOuterMeasure {e | e.clientOutput i = true}).toReal ≤
      (μ.toOuterMeasure (⋃ j ∈ Finset.univ, B j)).toReal := by
    refine PMF.toOuterMeasure_toReal_mono_on_support μ fun e he hout => ?_
    supp_cases he [μ, idealOPRFExecution] with ⟨seeds, -, keys, -, H, -, blinds, rfl⟩
    obtain ⟨j, hj⟩ := of_decide_eq_true hout
    exact Set.mem_biUnion (Finset.mem_univ j) hj
  refine hsub.trans ((PMF.toOuterMeasure_toReal_biUnion_finset_le μ _ B).trans ?_)
  calc _ ≤ ∑ _j : Fin L, ((Y.card : ℝ) * p₂ ^ k + (1 - (1 - 1 / (m : ℝ)) ^ Y.card) ^ h) :=
        Finset.sum_le_sum fun j _ => ?_
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [show B j = (fun e : Execution ι β G k L h m n =>
      PartitionedBloomFilter.query (e.serverView.filterHashes j) (e.serverView.filters j)
        (token hash e.serverView j (X i))) ⁻¹' {b | b = true} from rfl,
    ← PMF.toOuterMeasure_map_apply, bandHit_eq]
  exact bandExperiment_le hLSH k h m Y (X i) hfar

/-- A Hamming instance on `Fin 8 → Bool` with bit-sampling LSH (`r₁ = 1`, `r₂ = 4`, so
`p₁ = 7 / 8`, `p₂ = 1 / 2`), `k = 3`, `L = 2`, `h = 2`, `m = 8`, and a server set of two points:
the false-positive bound is `1249 / 2048 < 1` for a client point at distance `≥ 4`. -/
private example :
    let hash : Fin 8 → (Fin 8 → Bool) → Bool := fun i z => z i
    let encode : (Fin 3 → Bool) → (Fin 3 → ZMod 2) := fun b j => if b j then 1 else 0
    let Y : Finset (Fin 8 → Bool) := {fun _ => false, fun i => decide (i.val < 2)}
    let X : Fin 1 → (Fin 8 → Bool) := ![fun i => decide (4 ≤ i.val)]
    ((idealOPRFExecution (PMF.uniformOfFintype (Fin 8)) hash 3 2 2 8 1 encode Y X).toOuterMeasure
      {e | e.clientOutput 0 = true}).toReal < 1 := by
  intro hash encode Y X
  have hLSH := isLocalitySensitive_bitSampling (n := Fin 8) (β := Bool) 1 4
  have hfar : ∀ y ∈ Y, (4 : ℝ) ≤ hammingDist y (X 0) := by
    simp only [Y, X, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    constructor <;> norm_num [hammingDist] <;> decide
  refine (idealOPRFExecution_false_positive_le hLSH 3 2 2 8 1 encode Y X hfar).trans_lt ?_
  rw [Finset.card_pair fun he => absurd (congrFun he 0) (by decide)]
  norm_num

end Cslib.Crypto.Protocols.LSHFilterFPSI
