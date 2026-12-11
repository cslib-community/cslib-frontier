/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Primitives.OKVS
public import CslibFrontier.Crypto.Protocols.StructureAwarePSI.SpatialHashing
public import CslibFrontier.Crypto.Protocols.VOLE.PSI
public import CslibFrontier.Probability.StatisticalDistance

import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance.Coupling
import CslibFrontier.Probability.Uniform.Translate

/-!
# Structure-Aware Private Set Intersection and Spatial Hashing

Structure-aware private set intersection (`sa-PSI`) and spatial hashing for fuzzy matching
([GarimellaRosulekSingh2022]), built directly over `Cslib.Crypto.OKVS` and
`Cslib.Crypto.Protocols.VOLE.PSI` ([GarimellaPinkasRosulekTrieuYanai2021];
[RindalSchoppmann2021]).

1. **Integer `L_∞`/`L_1` balls and `2δ`-separation.** Metric balls `ballLinf δ c`, `ballL1 δ c` on
   `Fin d → ℤ`, disjointness under strict `2δ`-separation `IsSeparated δ X`
   (`disjoint_balls_of_separated`, `disjoint_ballL1_of_separated`), and midpoint overlap at exact
   distance `2δ` (`exists_overlap_of_dist_eq_two_mul`).
2. **Spatial hashing with grid width `w = 2δ + 1`.** Zero bucket overflows on `2δ`-separated
   centers (`gridCell_injective_of_separated`) and `≤ 2 ^ d` query-cell cover completeness for
   both `L_∞` and `L_1` (`mem_cellCoverLinf_of_distLinf_le`, `mem_cellCoverLinf_of_distL1_le`,
   `card_cellCoverLinf_le`, `card_queryCells_le`).
3. **Structure-aware linear OKVS encoder (`StructureAwareEncoder`).** Encodes a constant vector `v`
   across pairwise disjoint key sets `S a` (`encodeConst_correct`, `encodeDist_uniform_on_union`),
   with an unconditional `indicatorEncoder` on finite domains and spatial-cell specialization
   (`spatialCellEncode_correct`, `spatialCellEncode_uniform`).
4. **`sa-PSI` over `VOLE.PSI`.** Over a shared `encodeDist` + batch VOLE execution law
   `saPSIExecDist`:
   * **Ball-level fuzzy PSI (`fuzzyInter δ X Y`):** zero false negatives (`saPSI_correct_subset`),
     false-positive bound `≤ n_X · n_Y / |F|` (`saPSI_falsePositive_le`), exact receiver privacy
     (`saPSI_receiver_private`), and semi-honest sender view/output simulation distance
     `≤ n_X · n_Y / |F|` (`saPSI_sender_sim_le`).
   * **Spatial-cell fuzzy PSI (`n_X` sender cells, `≤ n_Y · 2 ^ d` receiver queries):** zero
     false negatives against `fuzzyInter δ X Y ⊆ cellInter δ X Y` (`spatialSaPSI_correct_subset`),
     false-positive bounds (`spatialSaPSI_falsePositive_le`, `spatialSaPSI_falsePositive_le_pow`),
     exact receiver privacy (`spatialSaPSI_receiver_private`), and semi-honest sender simulation
     (`spatialSaPSI_sender_sim_le`).

## Scope and limitations

* Adversaries and simulators are in the semi-honest ideal-VOLE hybrid model over arbitrary raw field
  elements `F` using independent VOLE correlations per sender key, without asymptotic PPT runtime
  or malicious-security proofs.
* Spatial-cell mode targets the sound candidate intersection `cellInter δ X Y`, which contains
  `fuzzyInter δ X Y`; filtering candidates back to exact `fuzzyInter` takes place locally or via
  circuit-PSI.

## Main definitions

* `Cslib.Crypto.Protocols.StructureAwarePSI.distLinf`, `distL1`, `ballLinf`, `ballL1`,
  `IsSeparated`: integer `L_∞`/`L_1` metrics, balls, and strict `2δ`-separation.
* `Cslib.Crypto.Protocols.StructureAwarePSI.gridCell`, `cellCoverLinf`, `queryCells`: spatial
  hashing grid and `2 ^ d` cell cover.
* `Cslib.Crypto.Protocols.StructureAwarePSI.StructureAwareEncoder`,
  `StructureAwareEncoder.encodeConst`, `indicatorEncoder`: constant-value structure-aware OKVS.
* `Cslib.Crypto.Protocols.StructureAwarePSI.voleBatchDist`, `saPSIExecDist`, `fuzzyInter`,
  `cellInter`, `saPSIOutput`, `spatialSaPSIOutput`: shared execution laws and outputs.

## Main results

* `Cslib.Crypto.Protocols.StructureAwarePSI.disjoint_balls_of_separated`,
  `Cslib.Crypto.Protocols.StructureAwarePSI.exists_overlap_of_dist_eq_two_mul`: ball
  disjointness and `2δ` sharpness.
* `Cslib.Crypto.Protocols.StructureAwarePSI.gridCell_injective_of_separated`,
  `Cslib.Crypto.Protocols.StructureAwarePSI.card_cellCoverLinf_le`,
  `Cslib.Crypto.Protocols.StructureAwarePSI.card_queryCells_le`: spatial-hashing injectivity and
  `2 ^ d` query cover bounds.
* `Cslib.Crypto.Protocols.StructureAwarePSI.StructureAwareEncoder.encodeConst_correct`,
  `Cslib.Crypto.Protocols.StructureAwarePSI.StructureAwareEncoder.encodeDist_uniform_on_union`:
  correctness and obliviousness on disjoint structure sets.
* `Cslib.Crypto.Protocols.StructureAwarePSI.saPSI_correct_subset`,
  `Cslib.Crypto.Protocols.StructureAwarePSI.saPSI_falsePositive_le`,
  `Cslib.Crypto.Protocols.StructureAwarePSI.saPSI_receiver_private`,
  `Cslib.Crypto.Protocols.StructureAwarePSI.saPSI_sender_sim_le`: ball-level `sa-PSI` guarantees.
* `Cslib.Crypto.Protocols.StructureAwarePSI.spatialSaPSI_correct_subset`,
  `Cslib.Crypto.Protocols.StructureAwarePSI.spatialSaPSI_falsePositive_le_pow`,
  `Cslib.Crypto.Protocols.StructureAwarePSI.spatialSaPSI_receiver_private`,
  `Cslib.Crypto.Protocols.StructureAwarePSI.spatialSaPSI_sender_sim_le`: spatial-cell guarantees.

## References

* [G. Garimella, M. Rosulek, J. Singh, *Structure-Aware Private Set Intersection, with Applications
  to Fuzzy Matching*][GarimellaRosulekSingh2022]
* [G. Garimella, B. Pinkas, M. Rosulek, N. Trieu, A. Yanai, *Oblivious Key-Value Stores and
  Amplification for Private Set Intersection*][GarimellaPinkasRosulekTrieuYanai2021]
* [P. Rindal, P. Schoppmann, *VOLE-PSI: Fast OPRF and Circuit-PSI from
  Vector-OLE*][RindalSchoppmann2021]
-/

public section

open Matrix Cslib.Crypto.Protocols.VOLE Cslib.Crypto.Protocols.VOLE.PSI
  Cslib.Probability Cslib.Crypto.OKVS
open scoped ENNReal Cslib.Probability.PMF

namespace Cslib.Crypto.Protocols.StructureAwarePSI

/-! ### Structure-aware OKVS encoder -/

section StructureAwareOKVS

variable {K F : Type*} [Field F]

/-- Canonical enumeration of the elements of a finite set `s : Finset K`. -/
@[expose] noncomputable def finsetKeys (s : Finset K) : Fin s.card → K :=
  fun idx ↦ (s.equivFin.symm idx).val

/-- `finsetKeys s` is always injective. -/
theorem finsetKeys_injective (s : Finset K) : Function.Injective (finsetKeys s) :=
  fun _ _ h ↦ s.equivFin.symm.injective (Subtype.ext h)

/-- The image of `finsetKeys s` is `s`. -/
theorem image_finsetKeys [DecidableEq K] (s : Finset K) : Finset.univ.image (finsetKeys s) = s := by
  ext k
  simp only [Finset.mem_image, Finset.mem_univ, true_and, finsetKeys]
  exact ⟨fun ⟨idx, h⟩ ↦ h ▸ (s.equivFin.symm idx).property,
    fun hk ↦ ⟨s.equivFin ⟨k, hk⟩, by simp⟩⟩

/-- Every element of `s` appears in `finsetKeys s`. -/
theorem mem_finsetKeys_iff (s : Finset K) (k : K) :
    (∃ idx : Fin s.card, finsetKeys s idx = k) ↔ k ∈ s :=
  ⟨fun ⟨idx, h⟩ ↦ h ▸ (s.equivFin.symm idx).property,
    fun hk ↦ ⟨s.equivFin ⟨k, hk⟩, by simp [finsetKeys]⟩⟩

section DisjointFamily

variable [DecidableEq K]

/-- The union of a finite family of key sets `S : Fin nS → Finset K`. -/
@[expose] def unionFinset {nS : ℕ} (S : Fin nS → Finset K) : Finset K :=
  Finset.univ.biUnion S

/-- Canonical enumeration of the union `⋃ i, S i`. -/
@[expose] noncomputable def unionKeys {nS : ℕ} (S : Fin nS → Finset K) :
    Fin (unionFinset S).card → K :=
  finsetKeys (unionFinset S)

/-- `unionKeys S` is injective. -/
theorem unionKeys_injective {nS : ℕ} (S : Fin nS → Finset K) :
    Function.Injective (unionKeys S) :=
  finsetKeys_injective (unionFinset S)

/-- Expand per-set constant values `v : Fin nS → α` to the enumerated union `unionKeys S`. -/
@[expose] noncomputable def expandConst {α : Type*} {nS : ℕ} (S : Fin nS → Finset K)
    (v : Fin nS → α) : Fin (unionFinset S).card → α :=
  fun idx ↦ v (Finset.mem_biUnion.mp ((unionFinset S).equivFin.symm idx).property).choose

/-- When `S` is pairwise disjoint, `expandConst S v` evaluates to `v i` at every key in `S i`. -/
theorem expandConst_apply_of_mem {α : Type*} {nS : ℕ} {S : Fin nS → Finset K}
    (hdisj : Pairwise fun i j ↦ Disjoint (S i) (S j)) (v : Fin nS → α)
    {i : Fin nS} {idx : Fin (unionFinset S).card} (hk : unionKeys S idx ∈ S i) :
    expandConst S v idx = v i := by
  unfold expandConst
  set j := (Finset.mem_biUnion.mp ((unionFinset S).equivFin.symm idx).property).choose
  have hj : unionKeys S idx ∈ S j :=
    (Finset.mem_biUnion.mp ((unionFinset S).equivFin.symm idx).property).choose_spec.2
  exact congrArg v (by_contra fun hne ↦ Finset.disjoint_left.mp (hdisj hne) hj hk)

/-- A **structure-aware OKVS encoder** over pairwise disjoint sets `S : Fin nS → Finset K`: a
`LinearOKVS K F m` together with a right inverse `rightInv` of its row matrix on `⋃ i, S i`. -/
structure StructureAwareEncoder (K F : Type*) [Field F] [DecidableEq K]
    (m nS : ℕ) (S : Fin nS → Finset K) where
  /-- The underlying linear OKVS. -/
  okvs : LinearOKVS K F m
  /-- Right inverse of `okvs.rowMatrix (unionKeys S)`. -/
  rightInv : Matrix (Fin m) (Fin (unionFinset S).card) F
  /-- Right-inverse specification guaranteeing exact decoding on every key in `⋃ i, S i`. -/
  rightInv_spec : okvs.rowMatrix (unionKeys S) * rightInv = 1

namespace StructureAwareEncoder

variable {m nS : ℕ} {S : Fin nS → Finset K}

/-- Randomized affine-fiber encoding of per-set constant values `v : Fin nS → F` on `S`. -/
@[expose] noncomputable def encodeConst [Fintype F] (E : StructureAwareEncoder K F m nS S)
    (v : Fin nS → F) : PMF (Fin m → F) :=
  encodeDist (E.okvs.rowMatrix (unionKeys S)) E.rightInv (expandConst S v)

/-- **Correctness of constant-per-set structure-aware encoding**: when `S` is pairwise disjoint,
every store in the support of `E.encodeConst v` decodes to `v i` at every key `k ∈ S i`. -/
theorem encodeConst_correct [Fintype F] (E : StructureAwareEncoder K F m nS S)
    (hdisj : Pairwise fun i j ↦ Disjoint (S i) (S j)) (v : Fin nS → F)
    {P : Fin m → F} (hP : P ∈ (E.encodeConst v).support) {i : Fin nS} {k : K} (hk : k ∈ S i) :
    E.okvs.decode P k = v i := by
  obtain ⟨idx, hidx⟩ := (mem_finsetKeys_iff (unionFinset S) k).mpr
    (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hk⟩)
  have hidx' : unionKeys S idx = k := hidx
  rw [← hidx', encodeDist_correct E.okvs (unionKeys S) E.rightInv_spec (expandConst S v) P hP idx]
  exact expandConst_apply_of_mem hdisj v (hidx'.symm ▸ hk)

/-- **Perfect obliviousness on the union**: encoding uniform values on `unionKeys S` is uniform. -/
theorem encodeDist_uniform_on_union [Fintype F] (E : StructureAwareEncoder K F m nS S) :
    (PMF.uniformOfFintype (Fin (unionFinset S).card → F)).bind
        (encodeDist (E.okvs.rowMatrix (unionKeys S)) E.rightInv) =
      PMF.uniformOfFintype (Fin m → F) :=
  encodeDist_uniform_of_uniform_values (E.okvs.rowMatrix (unionKeys S)) E.rightInv

end StructureAwareEncoder

/-- Public indicator linear OKVS over a finite key universe `D : Finset K`. -/
@[expose] noncomputable def indicatorOKVS (D : Finset K) : LinearOKVS K F D.card where
  row k j := if finsetKeys D j = k then 1 else 0

/-- Any family `S : Fin nS → Finset K` contained in a finite key universe `D` admits a concrete
`StructureAwareEncoder` backed by `indicatorOKVS D`. -/
@[expose] noncomputable def indicatorEncoder {nS : ℕ} (D : Finset K) (S : Fin nS → Finset K)
    (hSD : unionFinset S ⊆ D) : StructureAwareEncoder K F D.card nS S where
  okvs := indicatorOKVS D
  rightInv := ((indicatorOKVS D).rowMatrix (unionKeys S))ᵀ
  rightInv_spec := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, LinearOKVS.rowMatrix_apply, indicatorOKVS,
      Matrix.one_apply]
    obtain ⟨idx, hidx⟩ := (mem_finsetKeys_iff D (unionKeys S i)).mpr
      (hSD ((unionFinset S).equivFin.symm i).property)
    rw [Finset.sum_eq_single idx]
    · by_cases hij : i = j
      · subst hij; simp [hidx]
      · have hne : unionKeys S i ≠ unionKeys S j := fun h ↦ hij (unionKeys_injective S h)
        simp [hidx, hne, hij]
    · intro k _ hki
      have hne : finsetKeys D k ≠ unionKeys S i := fun h ↦
        hki (finsetKeys_injective D (h.trans hidx.symm))
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ idx) h

/-- Decoding the deterministic store `rightInv *ᵥ expandConst S v` of `indicatorEncoder` at any
key outside `⋃ i, S i` yields `0`. -/
theorem indicatorEncoder_decode_zero_of_not_mem {nS : ℕ} (D : Finset K) (S : Fin nS → Finset K)
    (hSD : unionFinset S ⊆ D) (v : Fin nS → F) {k : K} (hk : k ∉ unionFinset S) :
    (indicatorEncoder (F := F) D S hSD).okvs.decode
        ((indicatorEncoder (F := F) D S hSD).rightInv *ᵥ expandConst S v) k = 0 := by
  dsimp only [LinearOKVS.decode]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  simp only [indicatorEncoder, indicatorOKVS, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    LinearOKVS.rowMatrix_apply]
  split_ifs with hjk
  · rw [one_mul]
    refine Finset.sum_eq_zero fun idx _ ↦ ?_
    have hne : finsetKeys D j ≠ unionKeys S idx := by
      rw [hjk]; intro heq; exact hk (heq ▸ ((unionFinset S).equivFin.symm idx).property)
    simp [hne]
  · simp

end DisjointFamily

/-- **Ball-level structure-aware OKVS correctness**: for `2δ`-separated centers `X`, any
`StructureAwareEncoder` on `fun i ↦ ballLinf δ (X i)` decodes to `v i` on `ballLinf δ (X i)`. -/
theorem ballEncoder_encodeConst_correct [Fintype F] {d m nX : ℕ} {δ : ℕ}
    {X : Fin nX → Fin d → ℤ} (hX : IsSeparated δ X)
    (E : StructureAwareEncoder (Fin d → ℤ) F m nX (fun i ↦ ballLinf δ (X i)))
    (v : Fin nX → F) {P : Fin m → F} (hP : P ∈ (E.encodeConst v).support)
    {i : Fin nX} {y : Fin d → ℤ} (hy : distLinf (X i) y ≤ δ) :
    E.okvs.decode P y = v i :=
  E.encodeConst_correct (disjoint_balls_of_separated hX) v hP
    (by rw [mem_ballLinf_iff, distLinf_comm]; exact hy)

/-- **Spatial-cell OKVS correctness**: encoding `v : Fin nX → F` on the `n_X` distinct grid cells
`gridCell (2 * δ + 1) (X i)` requires only `n_X` OKVS constraints. -/
theorem spatialCellEncode_correct [Fintype F] {d m nX : ℕ} {δ : ℕ}
    (O : LinearOKVS (Fin d → ℤ) F m) (X : Fin nX → Fin d → ℤ)
    {R : Matrix (Fin m) (Fin nX) F}
    (hR : O.rowMatrix (fun i ↦ gridCell (2 * δ + 1) (X i)) * R = 1)
    (v : Fin nX → F) {P : Fin m → F}
    (hP : P ∈ (encodeDist (O.rowMatrix (fun i ↦ gridCell (2 * δ + 1) (X i))) R v).support)
    (i : Fin nX) :
    O.decode P (gridCell (2 * δ + 1) (X i)) = v i :=
  encodeDist_correct O (fun j ↦ gridCell (2 * δ + 1) (X j)) hR v P hP i

/-- **Spatial-cell OKVS obliviousness**: encoding uniformly random per-cell values `v : Fin nX → F`
on `gridCell (2 * δ + 1) ∘ X` produces an exactly uniform store on `Fin m → F`. -/
theorem spatialCellEncode_uniform [Fintype F] {d m nX : ℕ} {δ : ℕ}
    (O : LinearOKVS (Fin d → ℤ) F m) (X : Fin nX → Fin d → ℤ)
    (R : Matrix (Fin m) (Fin nX) F) :
    (PMF.uniformOfFintype (Fin nX → F)).bind
        (encodeDist (O.rowMatrix (fun i ↦ gridCell (2 * δ + 1) (X i))) R) =
      PMF.uniformOfFintype (Fin m → F) :=
  encodeDist_uniform_of_uniform_values _ R

end StructureAwareOKVS

/-! ### 4. Structure-aware PSI (`sa-PSI`) over `VOLEPSI` -/

section SAPSI

variable {K K' F : Type*} [Field F]

/-! #### 4.1. Shared VOLE-batch primitives and simulation core -/

private theorem toReal_le_div_of_toOuterMeasure_le {G α : Type*} [Fintype G] [Nonempty G]
    (μ : PMF α) {s : Set α} {N : ℕ} (h : μ.toOuterMeasure s ≤ (N : ℝ≥0∞) / Fintype.card G) :
    (μ.toOuterMeasure s).toReal ≤ (N : ℝ) / Fintype.card G := by
  have hfin : (N : ℝ≥0∞) / Fintype.card G ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.natCast_ne_top N) (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  simpa [ENNReal.toReal_div] using ENNReal.toReal_mono hfin h

/-- Independent batch of `nX` ideal VOLE correlations of length `m` over `F`, each marginally
distributed as `voleIdealDist F m`. -/
@[expose] noncomputable def voleBatchDist (F : Type*) [Field F] [Fintype F] (m nX : ℕ) :
    PMF (Fin nX → VOLECorrelation F m) := do
  let u ← PMF.uniformOfFintype (Fin nX → Fin m → F)
  let v ← PMF.uniformOfFintype (Fin nX → Fin m → F)
  let delta ← PMF.uniformOfFintype (Fin nX → F)
  return fun a ↦ voleSample (u a) (v a) (delta a)

/-- Every tuple in the support of `voleBatchDist` consists of valid VOLE correlations. -/
theorem valid_of_mem_support_voleBatchDist [Fintype F] {m nX : ℕ}
    {cs : Fin nX → VOLECorrelation F m} (hcs : cs ∈ (voleBatchDist F m nX).support) (a : Fin nX) :
    (cs a).Valid := by
  simp only [voleBatchDist, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hcs
  obtain ⟨u, -, v, -, delta, -, rfl⟩ := hcs
  exact valid_voleSample (u a) (v a) (delta a)

private theorem uniformOfFintype_pi_bind_eval {α β : Type*} [Fintype α] [Nonempty α] {nX : ℕ}
    (a : Fin nX) (κ : α → PMF β) :
    (PMF.uniformOfFintype (Fin nX → α)).bind (fun f ↦ κ (f a)) =
      (PMF.uniformOfFintype α).bind κ := by
  rw [← Cslib.Probability.PMF.uniformOfFintype_pi_map_eval (π := fun _ : Fin nX ↦ α) a,
    PMF.bind_map]
  rfl

/-- Every coordinate marginal of `voleBatchDist F m nX` is exactly `voleIdealDist F m`. -/
theorem voleBatchDist_map_eval [Fintype F] {m nX : ℕ} (a : Fin nX) :
    (voleBatchDist F m nX).map (fun cs ↦ cs a) = voleIdealDist F m := by
  simp only [voleBatchDist, voleIdealDist, pmf_norm]
  refine (uniformOfFintype_pi_bind_eval a fun ua ↦
      (PMF.uniformOfFintype (Fin nX → Fin m → F)).bind fun v ↦
        (PMF.uniformOfFintype (Fin nX → F)).bind fun d ↦
          PMF.pure (voleSample ua (v a) (d a))).trans ?_
  refine congrArg _ (funext fun ua ↦ ?_)
  refine (uniformOfFintype_pi_bind_eval a fun va ↦
      (PMF.uniformOfFintype (Fin nX → F)).bind fun d ↦
        PMF.pure (voleSample ua va (d a))).trans ?_
  refine congrArg _ (funext fun va ↦ ?_)
  exact uniformOfFintype_pi_bind_eval a fun da ↦ PMF.pure (voleSample ua va da)

private theorem uniformOfFintype_bind_bind_pure (α β : Type*) [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] :
    ((PMF.uniformOfFintype α).bind fun a ↦ (PMF.uniformOfFintype β).bind fun b ↦
      PMF.pure (a, b)) = PMF.uniformOfFintype (α × β) := by
  rw [← PMF.uniformOfFintype_prod]; rfl

/-- **Exact batch receiver privacy (fixed store)**: under `voleBatchDist`, the sender's combined
view `fun a ↦ ((cs a).receiverView, voleReceiverMessage (cs a) P)` is exactly uniform. -/
theorem voleBatchDist_map_senderView [Fintype F] {m nX : ℕ} (P : Fin m → F) :
    (voleBatchDist F m nX).map
        (fun cs a ↦ ((cs a).receiverView, voleReceiverMessage (cs a) P)) =
      PMF.uniformOfFintype (Fin nX → (F × (Fin m → F)) × (Fin m → F)) := by
  set U := PMF.uniformOfFintype (Fin nX → Fin m → F)
  set D := PMF.uniformOfFintype (Fin nX → F)
  have h1 : (voleBatchDist F m nX).map
        (fun cs a ↦ ((cs a).receiverView, voleReceiverMessage (cs a) P)) =
      U.bind fun u ↦ D.bind fun Δ ↦ U.bind fun v ↦
        PMF.pure (fun a ↦ ((Δ a, fun i ↦ u a i * Δ a + v a i), P - u a)) := by
    simp only [voleBatchDist, pmf_norm]
    refine congrArg _ (funext fun u ↦ ?_); rw [PMF.bind_comm]; rfl
  have h2 : ∀ (u : Fin nX → Fin m → F) (Δ : Fin nX → F),
      (U.bind fun v ↦ PMF.pure (fun a ↦ ((Δ a, fun i ↦ u a i * Δ a + v a i), P - u a))) =
      U.bind fun v ↦ PMF.pure (fun a ↦ ((Δ a, v a), P - u a)) := fun u Δ ↦
    PMF.uniformOfFintype_bind_equiv (Equiv.addLeft fun a i ↦ u a i * Δ a)
      (fun v ↦ PMF.pure (fun a ↦ ((Δ a, v a), P - u a)))
  have h3 : (U.bind fun u ↦ D.bind fun Δ ↦ U.bind fun v ↦
        PMF.pure (fun a ↦ ((Δ a, v a), P - u a))) =
      U.bind fun u ↦ D.bind fun Δ ↦ U.bind fun v ↦ PMF.pure (fun a ↦ ((Δ a, v a), u a)) :=
    PMF.uniformOfFintype_bind_sub_left (fun _ ↦ P)
      (fun u ↦ D.bind fun Δ ↦ U.bind fun v ↦ PMF.pure (fun a ↦ ((Δ a, v a), u a)))
  rw [h1]; simp only [h2]; rw [h3]
  let e : ((Fin nX → F) × (Fin nX → Fin m → F)) × (Fin nX → Fin m → F) ≃
      (Fin nX → (F × (Fin m → F)) × (Fin m → F)) :=
    { toFun := fun ⟨⟨δ, u⟩, v⟩ a ↦ ((δ a, u a), v a)
      invFun := fun f ↦
        ((fun a ↦ let ((δ, _), _) := f a; δ, fun a ↦ let ((_, ua), _) := f a; ua),
         fun a ↦ let (_, va) := f a; va)
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [← PMF.uniformOfFintype_map_equiv e,
    ← uniformOfFintype_bind_bind_pure ((Fin nX → F) × (Fin nX → Fin m → F)) (Fin nX → Fin m → F),
    ← uniformOfFintype_bind_bind_pure (Fin nX → F) (Fin nX → Fin m → F)]
  simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, e]
  rw [PMF.bind_comm]; refine congrArg _ (funext fun Δ ↦ ?_); rw [PMF.bind_comm]; rfl

/-- Shared batch-VOLE execution distribution `(P, cs)` sampling `encodeDist` and `voleBatchDist`. -/
@[expose] noncomputable def saPSIExecDist [Fintype F] {m nQ : ℕ}
    (O : LinearOKVS K' F m) (H : K' → F) (keysY : Fin nQ → K') (R : Matrix (Fin m) (Fin nQ) F)
    (nX : ℕ) : PMF ((Fin m → F) × (Fin nX → VOLECorrelation F m)) :=
  (encodeDist (O.rowMatrix keysY) R (H ∘ keysY)).bind fun P ↦
    (voleBatchDist F m nX).map fun cs ↦ (P, cs)

/-- Every `(P, cs)` in the support of `saPSIExecDist` decodes to `H` on `keysY` and has valid VOLE
correlations. -/
theorem saPSIExecDist_support_spec [Fintype F] {m nQ nX : ℕ}
    {O : LinearOKVS K' F m} {H : K' → F} {keysY : Fin nQ → K'} {R : Matrix (Fin m) (Fin nQ) F}
    (hR : O.rowMatrix keysY * R = 1) {p : (Fin m → F) × (Fin nX → VOLECorrelation F m)}
    (hp : p ∈ (saPSIExecDist O H keysY R nX).support) :
    (∀ j, O.decode p.1 (keysY j) = H (keysY j)) ∧ ∀ a, (p.2 a).Valid := by
  simp only [saPSIExecDist, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hp
  obtain ⟨P, hP, cs, hcs, heq⟩ := hp
  cases heq
  exact ⟨encodeDist_correct O keysY hR (H ∘ keysY) P hP, valid_of_mem_support_voleBatchDist hcs⟩

/-- Generic union bound over `saPSIExecDist` for pairwise OPRF collisions at distinct OKVS rows. -/
private theorem saPSIExecDist_collision_union_le [Fintype F] {m nQ nX nB : ℕ}
    (O : LinearOKVS K' F m) (H : K' → F) (keysY : Fin nQ → K') (R : Matrix (Fin m) (Fin nQ) F)
    (x : Fin nX → K') (y : Fin nB → K') (Bad : Fin nX → Fin nB → Prop)
    (hrow : ∀ a b, Bad a b → O.row (x a) ≠ O.row (y b)) :
    (saPSIExecDist O H keysY R nX).toOuterMeasure
        {p | ∃ a b, Bad a b ∧ senderOPRF O H (p.2 a) p.1 (x a) = receiverOPRF O (p.2 a) (y b)} ≤
      ((nX * nB : ℕ) : ℝ≥0∞) / Fintype.card F := by
  refine Cslib.Probability.PMF.toOuterMeasure_bind_le _ _ _ fun P ↦ ?_
  rw [PMF.toOuterMeasure_map_apply]
  have hset : (fun cs : Fin nX → VOLECorrelation F m ↦ (P, cs)) ⁻¹'
      {p : (Fin m → F) × (Fin nX → VOLECorrelation F m) | ∃ a b, Bad a b ∧
        senderOPRF O H (p.2 a) p.1 (x a) = receiverOPRF O (p.2 a) (y b)} =
      ⋃ a : Fin nX, ⋃ b : Fin nB, {cs | Bad a b ∧
        senderOPRF O H (cs a) P (x a) = receiverOPRF O (cs a) (y b)} := by
    ext cs; simp
  rw [hset]
  calc _ ≤ ∑ a : Fin nX, (voleBatchDist F m nX).toOuterMeasure
        (⋃ b : Fin nB, {cs | Bad a b ∧
          senderOPRF O H (cs a) P (x a) = receiverOPRF O (cs a) (y b)}) :=
      MeasureTheory.measure_iUnion_fintype_le _ _
    _ ≤ ∑ _a : Fin nX, ∑ _b : Fin nB, (Fintype.card F : ℝ≥0∞)⁻¹ :=
      Finset.sum_le_sum fun a _ ↦
        (MeasureTheory.measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun b _ ↦ by
          by_cases hbad : Bad a b
          · have hcoll := voleIdealDist_senderOPRF_eq_receiverOPRF_prob (P := P) O H
              (Or.inr (hrow a b hbad))
            rw [← voleBatchDist_map_eval (F := F) (m := m) (nX := nX) a,
              PMF.toOuterMeasure_map_apply] at hcoll
            rw [← hcoll]
            exact (voleBatchDist F m nX).toOuterMeasure.mono fun cs hcs ↦ hcs.2
          · have hemp : {cs : Fin nX → VOLECorrelation F m | Bad a b ∧
                senderOPRF O H (cs a) P (x a) = receiverOPRF O (cs a) (y b)} = ∅ := by
              ext cs; simp [hbad]
            simp [hemp])
    _ = ((nX * nB : ℕ) : ℝ≥0∞) / Fintype.card F := by
      simp [Finset.sum_const, Finset.card_univ, div_eq_mul_inv, mul_assoc]

/-- Match-indicator oracle for the ideal simulator: keeps a key iff it lies in `image keysY`. -/
@[expose] def matchOption [DecidableEq K'] {nQ : ℕ} (keysY : Fin nQ → K') (k : K') : Option K' :=
  if k ∈ Finset.univ.image keysY then some k else none

/-- Simulated sender message vector built solely from `matchMap`, receiver VOLE vectors `v`, and
fresh independent uniform masks `r` on non-matches. -/
@[expose] def simSenderMsg {m nX : ℕ} (O : LinearOKVS K' F m) (matchMap : Fin nX → Option K')
    (v : Fin nX → Fin m → F) (r : Fin nX → F) : Fin nX → F :=
  fun a ↦ match matchMap a with
    | some k => O.decode (v a) k
    | none => r a

/-- Receiver's view type in batch VOLE-PSI: store `P`, VOLE shares `(u, v)`, and messages `msg`. -/
abbrev SaPSIReceiverView (F : Type*) (m nX : ℕ) :=
  (Fin m → F) × (Fin nX → (Fin m → F) × (Fin m → F)) × (Fin nX → F)

/-- Real receiver view distribution extracted from `saPSIExecDist`. -/
noncomputable def voleBatchRealViewDist [Fintype F] {m nX nQ : ℕ}
    (O : LinearOKVS K' F m) (H : K' → F) (keysX : Fin nX → K') (keysY : Fin nQ → K')
    (R : Matrix (Fin m) (Fin nQ) F) : PMF (SaPSIReceiverView F m nX) :=
  (saPSIExecDist O H keysY R nX).map fun p ↦
    (p.1, fun a ↦ (p.2 a).senderView, fun a ↦ senderOPRF O H (p.2 a) p.1 (keysX a))

/-- Ideal simulator for the receiver's view: uses only `(P, u, v)` and `matchMap` (erasing all
unmatched sender keys to `none`, where independent uniform masks are sampled). -/
noncomputable def voleBatchSimViewDist [Fintype F] {m nX nQ : ℕ}
    (O : LinearOKVS K' F m) (H : K' → F) (keysY : Fin nQ → K') (R : Matrix (Fin m) (Fin nQ) F)
    (matchMap : Fin nX → Option K') : PMF (SaPSIReceiverView F m nX) :=
  (encodeDist (O.rowMatrix keysY) R (H ∘ keysY)).bind fun P ↦
    (PMF.uniformOfFintype (Fin nX → Fin m → F)).bind fun u ↦
      (PMF.uniformOfFintype (Fin nX → Fin m → F)).bind fun v_vec ↦
        (PMF.uniformOfFintype (Fin nX → F)).map fun r ↦
          (P, fun a ↦ (u a, v_vec a), simSenderMsg O matchMap v_vec r)

/-- **Exact simulation of the receiver's view** (`dist = 0`) under `saPSIExecDist`. -/
theorem voleBatch_receiverView_eq_sim [Fintype F] [DecidableEq K'] {m nX nQ : ℕ}
    (O : LinearOKVS K' F m) (H : K' → F) (keysX : Fin nX → K') (keysY : Fin nQ → K')
    {R : Matrix (Fin m) (Fin nQ) F} (hR : O.rowMatrix keysY * R = 1)
    (hsep : ∀ P ∈ (encodeDist (O.rowMatrix keysY) R (H ∘ keysY)).support,
      ∀ a, keysX a ∉ Finset.univ.image keysY → O.decode P (keysX a) ≠ H (keysX a)) :
    voleBatchRealViewDist O H keysX keysY R =
      voleBatchSimViewDist O H keysY R (matchOption keysY ∘ keysX) := by
  unfold voleBatchRealViewDist voleBatchSimViewDist saPSIExecDist
  rw [PMF.map_bind]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun P hP ↦ ?_
  have hP_mem := encodeDist_correct O keysY hR (H ∘ keysY) P hP
  simp only [voleBatchDist, pmf_norm]
  refine congrArg _ (funext fun u ↦ congrArg _ (funext fun v ↦ ?_))
  let e : (Fin nX → F) ≃ (Fin nX → F) := Equiv.piCongrRight fun a ↦
    if h : keysX a ∈ Finset.univ.image keysY then Equiv.refl F
    else (Equiv.mulRight₀ (O.decode P (keysX a) - H (keysX a))
      (sub_ne_zero.mpr (hsep P hP a h))).trans (Equiv.addLeft (O.decode (v a) (keysX a)))
  conv_rhs => rw [← PMF.uniformOfFintype_map_equiv e, PMF.map_comp]
  simp only [PMF.map]
  refine congrArg _ (funext fun delta ↦ congrArg PMF.pure ?_)
  refine Prod.ext rfl (Prod.ext rfl (funext fun a ↦ ?_))
  simp only [Function.comp_apply, simSenderMsg, matchOption]
  by_cases ha : keysX a ∈ Finset.univ.image keysY
  · simp only [ha, ↓reduceIte]
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp ha
    rw [← hj]
    exact voleOPRF_eq_of_decode_eq O H (valid_voleSample (u a) (v a) (delta a)) (hP_mem j)
  · rw [senderOPRF_eq O H (valid_voleSample (u a) (v a) (delta a))]
    have ha' : ¬ ∃ j, keysY j = keysX a := by simpa using ha
    simp [ha, ha', e, receiverOPRF]

/-- Generic sender-simulation distance bound from view equality and output disagreement bound. -/
private theorem voleBatch_sender_sim_of_ne_le [Fintype F] [DecidableEq K'] [DecidableEq K]
    {m nX nQ nY : ℕ} {O : LinearOKVS K' F m} {H : K' → F} {keysX : Fin nX → K'}
    {keysY : Fin nQ → K'} {R : Matrix (Fin m) (Fin nQ) F}
    (hR : O.rowMatrix keysY * R = 1)
    (hsep : ∀ P ∈ (encodeDist (O.rowMatrix keysY) R (H ∘ keysY)).support,
      ∀ a, keysX a ∉ Finset.univ.image keysY → O.decode P (keysX a) ≠ H (keysX a))
    (Y : Fin nY → K) (outOfView : SaPSIReceiverView F m nX → Finset K) (ideal : Finset K)
    {B : ℝ}
    (hfp : ((saPSIExecDist O H keysY R nX).toOuterMeasure
        {p | outOfView (p.1, fun a ↦ (p.2 a).senderView,
          fun a ↦ senderOPRF O H (p.2 a) p.1 (keysX a)) ≠ ideal}).toReal ≤ B) :
    dist ((voleBatchRealViewDist O H keysX keysY R).map fun view ↦
          (view, fun b : Fin nY ↦ decide (Y b ∈ outOfView view)))
        ((voleBatchSimViewDist O H keysY R (matchOption keysY ∘ keysX)).map fun view ↦
          (view, fun b : Fin nY ↦ decide (Y b ∈ ideal))) ≤ B := by
  rw [← voleBatch_receiverView_eq_sim O H keysX keysY hR hsep]
  refine (Cslib.Probability.PMF.dist_map_map_le _ _ _).trans ?_
  have hmono : ((voleBatchRealViewDist O H keysX keysY R).toOuterMeasure
      {view | (fun view ↦ (view, fun b : Fin nY ↦ decide (Y b ∈ outOfView view))) view ≠
        (fun view ↦ (view, fun b : Fin nY ↦ decide (Y b ∈ ideal))) view}).toReal ≤
      ((saPSIExecDist O H keysY R nX).toOuterMeasure
        {p | outOfView (p.1, fun a ↦ (p.2 a).senderView,
          fun a ↦ senderOPRF O H (p.2 a) p.1 (keysX a)) ≠ ideal}).toReal := by
    rw [voleBatchRealViewDist, PMF.toOuterMeasure_map_apply]
    refine PMF.toOuterMeasure_toReal_mono _ fun p hp heq ↦ hp ?_
    dsimp only at heq ⊢
    rw [heq]
  exact hmono.trans hfp
/-! #### 4.2. Structured, fuzzy, and spatial-cell intersections -/

/-- The exact structured intersection of a receiver set `Y` with a sender family `S`. -/
@[expose] def structInter [DecidableEq K] {nX nY : ℕ}
    (S : Fin nX → Finset K) (Y : Fin nY → K) : Finset K :=
  (Finset.univ.image Y).filter fun y ↦ ∃ a : Fin nX, y ∈ S a

/-- The exact `L_∞` fuzzy intersection of a receiver point set `Y` with `δ`-balls around `X`. -/
@[expose] def fuzzyInter {d nX nY : ℕ} (δ : ℕ)
    (X : Fin nX → Fin d → ℤ) (Y : Fin nY → Fin d → ℤ) : Finset (Fin d → ℤ) :=
  (Finset.univ.image Y).filter fun y ↦ ∃ a : Fin nX, distLinf (X a) y ≤ δ

/-- `fuzzyInter δ X Y` is the structured intersection for `S a = ballLinf δ (X a)`. -/
theorem fuzzyInter_eq_structInter {d nX nY : ℕ} (δ : ℕ)
    (X : Fin nX → Fin d → ℤ) (Y : Fin nY → Fin d → ℤ) :
    fuzzyInter δ X Y = structInter (fun a ↦ ballLinf δ (X a)) Y := by
  ext y
  simp only [fuzzyInter, structInter, Finset.mem_filter, mem_ballLinf_iff, distLinf_comm]

/-- The spatial-cell candidate intersection: receiver points whose `cellCoverLinf δ y` contains
some sender center's grid cell `gridCell (2 * δ + 1) (X a)`. -/
@[expose] def cellInter {d nX nY : ℕ} (δ : ℕ)
    (X : Fin nX → Fin d → ℤ) (Y : Fin nY → Fin d → ℤ) : Finset (Fin d → ℤ) :=
  (Finset.univ.image Y).filter fun y ↦ ∃ a : Fin nX, gridCell (2 * δ + 1) (X a) ∈ cellCoverLinf δ y

/-- **Soundness of spatial-cell candidate filtering**: `fuzzyInter δ X Y ⊆ cellInter δ X Y`. -/
theorem fuzzyInter_subset_cellInter {d nX nY : ℕ} (δ : ℕ)
    (X : Fin nX → Fin d → ℤ) (Y : Fin nY → Fin d → ℤ) :
    fuzzyInter δ X Y ⊆ cellInter δ X Y := by
  intro y hy
  obtain ⟨hyY, a, ha⟩ := Finset.mem_filter.mp hy
  exact Finset.mem_filter.mpr ⟨hyY, a, mem_cellCoverLinf_of_distLinf_le ha⟩

/-! #### 4.3. Abstract `sa-PSI` via `StructureAwareEncoder` + `VOLEPSI` -/

section AbstractSAPSI

variable [DecidableEq K]

/-- Set of distinct receiver tags decoded from `P_S` on `Y`. -/
@[expose] def saPSITagSet [DecidableEq F] {mS nX nY : ℕ} {S : Fin nX → Finset K}
    (E : StructureAwareEncoder K F mS nX S) (P_S : Fin mS → F) (Y : Fin nY → K) : Finset F :=
  Finset.univ.image fun b ↦ E.okvs.decode P_S (Y b)

/-- Deduplicated receiver tag list, always injective and of size `≤ nY`. -/
@[expose] noncomputable def saPSITags [DecidableEq F] {mS nX nY : ℕ} {S : Fin nX → Finset K}
    (E : StructureAwareEncoder K F mS nX S) (P_S : Fin mS → F) (Y : Fin nY → K) :
    Fin (saPSITagSet E P_S Y).card → F :=
  finsetKeys (saPSITagSet E P_S Y)

/-- Receiver-side `sa-PSI` output from sender messages `msg` and receiver VOLE vectors `v_vec`. -/
@[expose] def saPSIOutputOfMsg [DecidableEq F] {m mS nX nY : ℕ} {S : Fin nX → Finset K}
    (O : LinearOKVS F F m) (E : StructureAwareEncoder K F mS nX S) (P_S : Fin mS → F)
    (v_vec : Fin nX → Fin m → F) (msg : Fin nX → F) (Y : Fin nY → K) : Finset K :=
  (Finset.univ.image Y).filter fun y ↦
    ∃ a : Fin nX, msg a = O.decode (v_vec a) (E.okvs.decode P_S y)

/-- Full `sa-PSI` output under batch VOLE correlations `cs` and receiver OKVS store `P`. -/
@[expose] def saPSIOutput [DecidableEq F] {m mS nX nY : ℕ} {S : Fin nX → Finset K}
    (O : LinearOKVS F F m) (H : F → F) (E : StructureAwareEncoder K F mS nX S)
    (P_S : Fin mS → F) (v : Fin nX → F)
    (cs : Fin nX → VOLECorrelation F m) (P : Fin m → F) (Y : Fin nY → K) : Finset K :=
  saPSIOutputOfMsg O E P_S (fun a ↦ (cs a).v) (fun a ↦ senderOPRF O H (cs a) P (v a)) Y

/-- **Abstract `sa-PSI` correctness (zero false negatives)** under `saPSIExecDist`. -/
theorem structInter_subset_saPSIOutput [Fintype F] [DecidableEq F] {m mS nX nY : ℕ}
    {S : Fin nX → Finset K} (hdisj : Pairwise fun i j ↦ Disjoint (S i) (S j))
    (O : LinearOKVS F F m) (H : F → F) (E : StructureAwareEncoder K F mS nX S)
    {P_S : Fin mS → F} {v : Fin nX → F} (hP_S : P_S ∈ (E.encodeConst v).support)
    (Y : Fin nY → K) {R : Matrix (Fin m) (Fin (saPSITagSet E P_S Y).card) F}
    (hR : O.rowMatrix (saPSITags E P_S Y) * R = 1)
    {p : (Fin m → F) × (Fin nX → VOLECorrelation F m)}
    (hp : p ∈ (saPSIExecDist O H (saPSITags E P_S Y) R nX).support) :
    structInter S Y ⊆ saPSIOutput O H E P_S v p.2 p.1 Y := by
  obtain ⟨hP, hvalid⟩ := saPSIExecDist_support_spec hR hp
  intro y hy
  obtain ⟨hyY, a, hya⟩ := Finset.mem_filter.mp hy
  obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hyY
  have hdec : E.okvs.decode P_S (Y b) = v a := E.encodeConst_correct hdisj v hP_S hya
  have hmem : v a ∈ saPSITagSet E P_S Y :=
    Finset.mem_image.mpr ⟨b, Finset.mem_univ b, hdec⟩
  obtain ⟨j, hj⟩ := (mem_finsetKeys_iff (saPSITagSet E P_S Y) (v a)).mpr hmem
  have hj' : saPSITags E P_S Y j = v a := hj
  refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨b, Finset.mem_univ b, rfl⟩, a, ?_⟩
  change senderOPRF O H (p.2 a) p.1 (v a) = receiverOPRF O (p.2 a) (E.okvs.decode P_S (Y b))
  rw [hdec, ← hj']
  exact voleOPRF_eq_of_decode_eq O H (hvalid a) (hP j)

/-- **Fuzzy `sa-PSI` correctness (zero false negatives)**: for `2δ`-separated centers `X`, every
sample `(P, cs)` from `saPSIExecDist` recovers a superset of `fuzzyInter δ X Y`. -/
theorem saPSI_correct_subset [Fintype F] [DecidableEq F] {d m mS nX nY : ℕ} {δ : ℕ}
    {X : Fin nX → Fin d → ℤ} (hX : IsSeparated δ X)
    (O : LinearOKVS F F m) (H : F → F)
    (E : StructureAwareEncoder (Fin d → ℤ) F mS nX (fun i ↦ ballLinf δ (X i)))
    {P_S : Fin mS → F} {v : Fin nX → F} (hP_S : P_S ∈ (E.encodeConst v).support)
    (Y : Fin nY → Fin d → ℤ) {R : Matrix (Fin m) (Fin (saPSITagSet E P_S Y).card) F}
    (hR : O.rowMatrix (saPSITags E P_S Y) * R = 1)
    {p : (Fin m → F) × (Fin nX → VOLECorrelation F m)}
    (hp : p ∈ (saPSIExecDist O H (saPSITags E P_S Y) R nX).support) :
    fuzzyInter δ X Y ⊆ saPSIOutput O H E P_S v p.2 p.1 Y := by
  rw [fuzzyInter_eq_structInter]
  exact structInter_subset_saPSIOutput (disjoint_balls_of_separated hX) O H E hP_S Y hR hp

/-- **Abstract `sa-PSI` false-positive bound** under `saPSIExecDist`:
`Pr[saPSIOutput ≠ structInter S Y] ≤ (n_X * n_Y : ℝ) / |F|`. -/
theorem structInter_saPSI_falsePositive_le [Fintype F] [DecidableEq F] {m mS nX nY : ℕ}
    {S : Fin nX → Finset K} (hdisj : Pairwise fun i j ↦ Disjoint (S i) (S j))
    (O : LinearOKVS F F m) (H : F → F) (E : StructureAwareEncoder K F mS nX S)
    {P_S : Fin mS → F} {v : Fin nX → F} (hP_S : P_S ∈ (E.encodeConst v).support)
    (Y : Fin nY → K) {R : Matrix (Fin m) (Fin (saPSITagSet E P_S Y).card) F}
    (hR : O.rowMatrix (saPSITags E P_S Y) * R = 1)
    (htag : ∀ b, (∀ a, Y b ∉ S a) → ∀ a, O.row (v a) ≠ O.row (E.okvs.decode P_S (Y b))) :
    ((saPSIExecDist O H (saPSITags E P_S Y) R nX).toOuterMeasure
        {p | saPSIOutput O H E P_S v p.2 p.1 Y ≠ structInter S Y}).toReal ≤
      (nX * nY : ℝ) / Fintype.card F := by
  have hmono := Cslib.Probability.PMF.toOuterMeasure_toReal_mono_on_support
    (saPSIExecDist O H (saPSITags E P_S Y) R nX)
    (s := {p | saPSIOutput O H E P_S v p.2 p.1 Y ≠ structInter S Y})
    (t := {p | ∃ a b, (∀ a', Y b ∉ S a') ∧
      senderOPRF O H (p.2 a) p.1 (v a) = receiverOPRF O (p.2 a) (E.okvs.decode P_S (Y b))})
    (fun p hp hne ↦ by
      have hinc := structInter_subset_saPSIOutput hdisj O H E hP_S Y hR hp
      obtain ⟨y, hy_out, hy_not⟩ := Finset.exists_of_ssubset (lt_of_le_of_ne hinc (Ne.symm hne))
      obtain ⟨hyY, a, hmatch⟩ := Finset.mem_filter.mp hy_out
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hyY
      exact ⟨a, b, fun a' h' ↦ hy_not (Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨b, Finset.mem_univ b, rfl⟩, a', h'⟩), hmatch⟩)
  have hle := toReal_le_div_of_toOuterMeasure_le _
    (saPSIExecDist_collision_union_le O H (saPSITags E P_S Y) R v
      (fun b ↦ E.okvs.decode P_S (Y b)) (fun _ b ↦ ∀ a', Y b ∉ S a') (fun a b hb ↦ htag b hb a))
  simpa [Nat.cast_mul] using hmono.trans hle

/-- **Fuzzy `sa-PSI` false-positive bound**: for `2δ`-separated centers `X`, under the shared
`saPSIExecDist` distribution, `Pr[saPSIOutput ≠ fuzzyInter δ X Y] ≤ (n_X * n_Y : ℝ) / |F|`. -/
theorem saPSI_falsePositive_le [Fintype F] [DecidableEq F] {d m mS nX nY : ℕ} {δ : ℕ}
    {X : Fin nX → Fin d → ℤ} (hX : IsSeparated δ X)
    (O : LinearOKVS F F m) (H : F → F)
    (E : StructureAwareEncoder (Fin d → ℤ) F mS nX (fun i ↦ ballLinf δ (X i)))
    {P_S : Fin mS → F} {v : Fin nX → F} (hP_S : P_S ∈ (E.encodeConst v).support)
    (Y : Fin nY → Fin d → ℤ) {R : Matrix (Fin m) (Fin (saPSITagSet E P_S Y).card) F}
    (hR : O.rowMatrix (saPSITags E P_S Y) * R = 1)
    (htag : ∀ b, (∀ a, δ < distLinf (X a) (Y b)) →
      ∀ a, O.row (v a) ≠ O.row (E.okvs.decode P_S (Y b))) :
    ((saPSIExecDist O H (saPSITags E P_S Y) R nX).toOuterMeasure
        {p | saPSIOutput O H E P_S v p.2 p.1 Y ≠ fuzzyInter δ X Y}).toReal ≤
      (nX * nY : ℝ) / Fintype.card F := by
  rw [fuzzyInter_eq_structInter]
  refine structInter_saPSI_falsePositive_le (disjoint_balls_of_separated hX) O H E hP_S Y hR ?_
  intro b hb a
  refine htag b (fun a' ↦ ?_) a
  have hnot := hb a'
  rw [mem_ballLinf_iff, distLinf_comm] at hnot
  omega

/-- **Direct bridge to `VOLEPSI.voleOPRF_falsePositive_le`**: for fixed `(u, w, P)`, over
`Δ ← PMF.uniformOfFintype F`, non-encoded sender tags collide with receiver tags with probability
at most `(n_X * n_Y : ℝ) / |F|`. -/
theorem saPSI_falsePositive_le_of_voleOPRF [Fintype F] {m mS nX nY : ℕ} {S : Fin nX → Finset K}
    (O : LinearOKVS F F m) (H : F → F) (E : StructureAwareEncoder K F mS nX S)
    (P_S : Fin mS → F) (v : Fin nX → F) (Y : Fin nY → K) (u w P : Fin m → F) :
    ((PMF.uniformOfFintype F).toOuterMeasure
        {Δ | ∃ a b, O.decode P (v a) ≠ H (v a) ∧
          senderOPRF O H (voleSample u w Δ) P (v a) =
            receiverOPRF O (voleSample u w Δ) (E.okvs.decode P_S (Y b))}).toReal ≤
      (nX * nY : ℝ) / Fintype.card F := by
  have h := voleOPRF_falsePositive_le O H u w P v (fun b ↦ E.okvs.decode P_S (Y b))
  have h' : (PMF.uniformOfFintype F).toOuterMeasure
      {Δ | ∃ a b, O.decode P (v a) ≠ H (v a) ∧
        senderOPRF O H (voleSample u w Δ) P (v a) =
          receiverOPRF O (voleSample u w Δ) (E.okvs.decode P_S (Y b))} ≤
      ((nX * nY : ℕ) : ℝ≥0∞) / Fintype.card F := by
    simpa [Nat.cast_mul] using h
  simpa [Nat.cast_mul] using toReal_le_div_of_toOuterMeasure_le (G := F) _ h'

/-- **Exact zero-error receiver privacy of `sa-PSI` (batch VOLE)** under `saPSIExecDist`. -/
theorem saPSI_receiver_private [Fintype F] [DecidableEq F] {m mS nX nY : ℕ} {S : Fin nX → Finset K}
    (O : LinearOKVS F F m) (H : F → F) (E : StructureAwareEncoder K F mS nX S)
    (P_S : Fin mS → F) (Y : Fin nY → K) (R : Matrix (Fin m) (Fin (saPSITagSet E P_S Y).card) F) :
    (saPSIExecDist O H (saPSITags E P_S Y) R nX).map
        (fun p a ↦ ((p.2 a).receiverView, voleReceiverMessage (p.2 a) p.1)) =
      PMF.uniformOfFintype (Fin nX → (F × (Fin m → F)) × (Fin m → F)) := by
  simp only [saPSIExecDist, PMF.map_bind, PMF.map_comp, Function.comp_def,
    voleBatchDist_map_senderView, PMF.bind_const]

/-- **Semi-honest sender simulation for `sa-PSI`**: joint `(view, output)` statistical distance
from the ideal simulator outputting `fuzzyInter δ X Y` and uniform masks on non-matches is at
most `(n_X * n_Y : ℝ) / |F|`. -/
theorem saPSI_sender_sim_le [Fintype F] [DecidableEq F] {d m mS nX nY : ℕ} {δ : ℕ}
    {X : Fin nX → Fin d → ℤ} (hX : IsSeparated δ X)
    (O : LinearOKVS F F m) (H : F → F)
    (E : StructureAwareEncoder (Fin d → ℤ) F mS nX (fun i ↦ ballLinf δ (X i)))
    {P_S : Fin mS → F} {v : Fin nX → F} (hP_S : P_S ∈ (E.encodeConst v).support)
    (Y : Fin nY → Fin d → ℤ) {R : Matrix (Fin m) (Fin (saPSITagSet E P_S Y).card) F}
    (hR : O.rowMatrix (saPSITags E P_S Y) * R = 1)
    (hsep : ∀ P ∈ (encodeDist (O.rowMatrix (saPSITags E P_S Y)) R
        (H ∘ saPSITags E P_S Y)).support,
      ∀ a, v a ∉ Finset.univ.image (saPSITags E P_S Y) → O.decode P (v a) ≠ H (v a))
    (htag : ∀ b, (∀ a, δ < distLinf (X a) (Y b)) →
      ∀ a, O.row (v a) ≠ O.row (E.okvs.decode P_S (Y b))) :
    dist ((voleBatchRealViewDist O H v (saPSITags E P_S Y) R).map fun view ↦
          let (_, shares, msgs) := view
          (view, fun b : Fin nY ↦
            decide (Y b ∈ saPSIOutputOfMsg O E P_S (fun a ↦ (shares a).2) msgs Y)))
        ((voleBatchSimViewDist O H (saPSITags E P_S Y) R
            (matchOption (saPSITags E P_S Y) ∘ v)).map
          fun view ↦ (view, fun b : Fin nY ↦ decide (Y b ∈ fuzzyInter δ X Y))) ≤
      (nX * nY : ℝ) / Fintype.card F :=
  voleBatch_sender_sim_of_ne_le hR hsep Y
    (fun view ↦
      let (_, shares, msgs) := view
      saPSIOutputOfMsg O E P_S (fun a ↦ (shares a).2) msgs Y)
    (fuzzyInter δ X Y) (saPSI_falsePositive_le hX O H E hP_S Y hR htag)

end AbstractSAPSI

/-! #### 4.4. Spatial-cell `sa-PSI` over `VOLEPSI` (`n_X` sender cells, `≤ 2^d · n_Y` queries) -/

section SpatialSAPSI

/-- Canonical enumeration of the receiver's spatial cell query set `queryCells δ Y`, of size at
most `n_Y * 2 ^ d`. -/
@[expose] noncomputable def spatialQueryKeys {d nY : ℕ} (δ : ℕ) (Y : Fin nY → Fin d → ℤ) :
    Fin (queryCells δ Y).card → Fin d → ℤ :=
  finsetKeys (queryCells δ Y)

/-- Receiver-side spatial-cell `sa-PSI` output from `n_X` cell-OPRF messages `msg`. -/
@[expose] def spatialSaPSIOutputOfMsg [DecidableEq F] {d m nX nY : ℕ}
    (O : LinearOKVS (Fin d → ℤ) F m) (δ : ℕ)
    (v_vec : Fin nX → Fin m → F) (msg : Fin nX → F) (Y : Fin nY → Fin d → ℤ) :
    Finset (Fin d → ℤ) :=
  (Finset.univ.image Y).filter fun y ↦
    ∃ a : Fin nX, ∃ q ∈ cellCoverLinf δ y, msg a = O.decode (v_vec a) q

/-- Full spatial-cell `sa-PSI` output: the sender evaluates ONLY `n_X` cell keys
`gridCell (2 * δ + 1) (X a)`, and the receiver checks its `≤ 2 ^ d` cell cover keys. -/
@[expose] def spatialSaPSIOutput [DecidableEq F] {d m nX nY : ℕ}
    (O : LinearOKVS (Fin d → ℤ) F m) (H : (Fin d → ℤ) → F) (δ : ℕ) (X : Fin nX → Fin d → ℤ)
    (cs : Fin nX → VOLECorrelation F m) (P : Fin m → F) (Y : Fin nY → Fin d → ℤ) :
    Finset (Fin d → ℤ) :=
  spatialSaPSIOutputOfMsg O δ (fun a ↦ (cs a).v)
    (fun a ↦ senderOPRF O H (cs a) P (gridCell (2 * δ + 1) (X a))) Y

/-- Every `(P, cs)` in the support of `saPSIExecDist` over `spatialQueryKeys δ Y` recovers a
superset of `cellInter δ X Y`. -/
theorem cellInter_subset_spatialSaPSIOutput [Fintype F] [DecidableEq F] {d m nX nY : ℕ} {δ : ℕ}
    (O : LinearOKVS (Fin d → ℤ) F m) (H : (Fin d → ℤ) → F)
    (X : Fin nX → Fin d → ℤ) (Y : Fin nY → Fin d → ℤ)
    {R : Matrix (Fin m) (Fin (queryCells δ Y).card) F}
    (hR : O.rowMatrix (spatialQueryKeys δ Y) * R = 1)
    {p : (Fin m → F) × (Fin nX → VOLECorrelation F m)}
    (hp : p ∈ (saPSIExecDist O H (spatialQueryKeys δ Y) R nX).support) :
    cellInter δ X Y ⊆ spatialSaPSIOutput O H δ X p.2 p.1 Y := by
  obtain ⟨hP, hvalid⟩ := saPSIExecDist_support_spec hR hp
  intro y hy
  obtain ⟨hyY, a, ha⟩ := Finset.mem_filter.mp hy
  obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hyY
  obtain ⟨j, hj⟩ := (mem_finsetKeys_iff (queryCells δ Y) _).mpr
    (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b, ha⟩)
  have hj' : spatialQueryKeys δ Y j = gridCell (2 * δ + 1) (X a) := hj
  refine Finset.mem_filter.mpr
    ⟨Finset.mem_image.mpr ⟨b, Finset.mem_univ b, rfl⟩, a, gridCell (2 * δ + 1) (X a), ha, ?_⟩
  change senderOPRF O H (p.2 a) p.1 (gridCell (2 * δ + 1) (X a)) =
    receiverOPRF O (p.2 a) (gridCell (2 * δ + 1) (X a))
  rw [← hj']
  exact voleOPRF_eq_of_decode_eq O H (hvalid a) (hP j)

/-- **Spatial-cell `sa-PSI` correctness (zero false negatives)**: `fuzzyInter δ X Y ⊆
spatialSaPSIOutput` on every execution in the support of `saPSIExecDist`. -/
theorem spatialSaPSI_correct_subset [Fintype F] [DecidableEq F] {d m nX nY : ℕ} {δ : ℕ}
    (O : LinearOKVS (Fin d → ℤ) F m) (H : (Fin d → ℤ) → F)
    (X : Fin nX → Fin d → ℤ) (Y : Fin nY → Fin d → ℤ)
    {R : Matrix (Fin m) (Fin (queryCells δ Y).card) F}
    (hR : O.rowMatrix (spatialQueryKeys δ Y) * R = 1)
    {p : (Fin m → F) × (Fin nX → VOLECorrelation F m)}
    (hp : p ∈ (saPSIExecDist O H (spatialQueryKeys δ Y) R nX).support) :
    fuzzyInter δ X Y ⊆ spatialSaPSIOutput O H δ X p.2 p.1 Y :=
  (fuzzyInter_subset_cellInter δ X Y).trans
    (cellInter_subset_spatialSaPSIOutput O H X Y hR hp)

/-- **Spatial-cell `sa-PSI` false-positive bound (exact query-count form)**:
`Pr[spatialSaPSIOutput ≠ cellInter δ X Y] ≤ (n_X * (queryCells δ Y).card : ℝ) / |F|`. -/
theorem spatialSaPSI_falsePositive_le [Fintype F] [DecidableEq F] {d m nX nY : ℕ} {δ : ℕ}
    (O : LinearOKVS (Fin d → ℤ) F m) (H : (Fin d → ℤ) → F)
    (X : Fin nX → Fin d → ℤ) (Y : Fin nY → Fin d → ℤ)
    {R : Matrix (Fin m) (Fin (queryCells δ Y).card) F}
    (hR : O.rowMatrix (spatialQueryKeys δ Y) * R = 1)
    (hrow : ∀ a q, q ∈ queryCells δ Y → gridCell (2 * δ + 1) (X a) ≠ q →
      O.row (gridCell (2 * δ + 1) (X a)) ≠ O.row q) :
    ((saPSIExecDist O H (spatialQueryKeys δ Y) R nX).toOuterMeasure
        {p | spatialSaPSIOutput O H δ X p.2 p.1 Y ≠ cellInter δ X Y}).toReal ≤
      (nX * (queryCells δ Y).card : ℝ) / Fintype.card F := by
  have hmono := Cslib.Probability.PMF.toOuterMeasure_toReal_mono_on_support
    (saPSIExecDist O H (spatialQueryKeys δ Y) R nX)
    (s := {p | spatialSaPSIOutput O H δ X p.2 p.1 Y ≠ cellInter δ X Y})
    (t := {p | ∃ a j, gridCell (2 * δ + 1) (X a) ≠ spatialQueryKeys δ Y j ∧
      senderOPRF O H (p.2 a) p.1 (gridCell (2 * δ + 1) (X a)) =
        receiverOPRF O (p.2 a) (spatialQueryKeys δ Y j)})
    (fun p hp hne ↦ by
      have hinc := cellInter_subset_spatialSaPSIOutput O H X Y hR hp
      obtain ⟨y, hy_out, hy_not⟩ := Finset.exists_of_ssubset (lt_of_le_of_ne hinc (Ne.symm hne))
      obtain ⟨hyY, a, q, hqy, hmatch⟩ := Finset.mem_filter.mp hy_out
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hyY
      obtain ⟨j, hj⟩ := (mem_finsetKeys_iff (queryCells δ Y) q).mpr
        (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b, hqy⟩)
      have hj' : spatialQueryKeys δ Y j = q := hj
      refine ⟨a, j, fun heq ↦ hy_not (Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨b, Finset.mem_univ b, rfl⟩, a, (heq.trans hj').symm ▸ hqy⟩), ?_⟩
      change senderOPRF O H (p.2 a) p.1 (gridCell (2 * δ + 1) (X a)) =
        O.decode (p.2 a).v (spatialQueryKeys δ Y j)
      rw [hj']
      exact hmatch)
  have hle := toReal_le_div_of_toOuterMeasure_le _ (saPSIExecDist_collision_union_le O H
    (spatialQueryKeys δ Y) R (fun a ↦ gridCell (2 * δ + 1) (X a)) (spatialQueryKeys δ Y)
    (fun a j ↦ gridCell (2 * δ + 1) (X a) ≠ spatialQueryKeys δ Y j)
    (fun a j hne ↦ hrow a _ ((queryCells δ Y).equivFin.symm j).property hne))
  simpa [Nat.cast_mul] using hmono.trans hle

/-- **Spatial-cell `sa-PSI` false-positive bound (`2^d` form)**:
`Pr[spatialSaPSIOutput ≠ cellInter δ X Y] ≤ (n_X * n_Y * 2 ^ d : ℝ) / |F|`. -/
theorem spatialSaPSI_falsePositive_le_pow [Fintype F] [DecidableEq F] {d m nX nY : ℕ} {δ : ℕ}
    (O : LinearOKVS (Fin d → ℤ) F m) (H : (Fin d → ℤ) → F)
    (X : Fin nX → Fin d → ℤ) (Y : Fin nY → Fin d → ℤ)
    {R : Matrix (Fin m) (Fin (queryCells δ Y).card) F}
    (hR : O.rowMatrix (spatialQueryKeys δ Y) * R = 1)
    (hrow : ∀ a q, q ∈ queryCells δ Y → gridCell (2 * δ + 1) (X a) ≠ q →
      O.row (gridCell (2 * δ + 1) (X a)) ≠ O.row q) :
    ((saPSIExecDist O H (spatialQueryKeys δ Y) R nX).toOuterMeasure
        {p | spatialSaPSIOutput O H δ X p.2 p.1 Y ≠ cellInter δ X Y}).toReal ≤
      (nX * nY * 2 ^ d : ℝ) / Fintype.card F := by
  refine (spatialSaPSI_falsePositive_le O H X Y hR hrow).trans ?_
  have hcard : ((queryCells δ Y).card : ℝ) ≤ (nY : ℝ) * (2 : ℝ) ^ d := by
    exact_mod_cast card_queryCells_le δ Y
  have hmul : (nX : ℝ) * ((queryCells δ Y).card : ℝ) ≤ (nX : ℝ) * (nY : ℝ) * (2 : ℝ) ^ d := by
    calc (nX : ℝ) * ((queryCells δ Y).card : ℝ)
        ≤ (nX : ℝ) * ((nY : ℝ) * (2 : ℝ) ^ d) := by gcongr
      _ = (nX : ℝ) * (nY : ℝ) * (2 : ℝ) ^ d := by ring
  exact div_le_div_of_nonneg_right hmul (Nat.cast_nonneg _)

/-- **Exact zero-error receiver privacy of spatial-cell `sa-PSI`** under `saPSIExecDist`. -/
theorem spatialSaPSI_receiver_private [Fintype F] {d m nX nY : ℕ} (δ : ℕ)
    (O : LinearOKVS (Fin d → ℤ) F m) (H : (Fin d → ℤ) → F) (Y : Fin nY → Fin d → ℤ)
    (R : Matrix (Fin m) (Fin (queryCells δ Y).card) F) :
    (saPSIExecDist O H (spatialQueryKeys δ Y) R nX).map
        (fun p a ↦ ((p.2 a).receiverView, voleReceiverMessage (p.2 a) p.1)) =
      PMF.uniformOfFintype (Fin nX → (F × (Fin m → F)) × (Fin m → F)) := by
  simp only [saPSIExecDist, PMF.map_bind, PMF.map_comp, Function.comp_def,
    voleBatchDist_map_senderView, PMF.bind_const]

/-- **Semi-honest sender simulation for spatial-cell `sa-PSI`**: joint `(view, output)` distance
against `cellInter δ X Y` is at most `(n_X * n_Y * 2 ^ d : ℝ) / |F|`. -/
theorem spatialSaPSI_sender_sim_le [Fintype F] [DecidableEq F] {d m nX nY : ℕ} (δ : ℕ)
    (O : LinearOKVS (Fin d → ℤ) F m) (H : (Fin d → ℤ) → F)
    (X : Fin nX → Fin d → ℤ) (Y : Fin nY → Fin d → ℤ)
    {R : Matrix (Fin m) (Fin (queryCells δ Y).card) F}
    (hR : O.rowMatrix (spatialQueryKeys δ Y) * R = 1)
    (hsep : ∀ P ∈ (encodeDist (O.rowMatrix (spatialQueryKeys δ Y)) R
        (H ∘ spatialQueryKeys δ Y)).support,
      ∀ a, gridCell (2 * δ + 1) (X a) ∉ Finset.univ.image (spatialQueryKeys δ Y) →
        O.decode P (gridCell (2 * δ + 1) (X a)) ≠ H (gridCell (2 * δ + 1) (X a)))
    (hrow : ∀ a q, q ∈ queryCells δ Y → gridCell (2 * δ + 1) (X a) ≠ q →
      O.row (gridCell (2 * δ + 1) (X a)) ≠ O.row q) :
    dist ((voleBatchRealViewDist O H (fun a ↦ gridCell (2 * δ + 1) (X a))
            (spatialQueryKeys δ Y) R).map fun view ↦
          let (_, shares, msgs) := view
          (view, fun b : Fin nY ↦
            decide (Y b ∈ spatialSaPSIOutputOfMsg O δ (fun a ↦ (shares a).2) msgs Y)))
        ((voleBatchSimViewDist O H (spatialQueryKeys δ Y) R
            (matchOption (spatialQueryKeys δ Y) ∘ fun a ↦ gridCell (2 * δ + 1) (X a))).map
          fun view ↦ (view, fun b : Fin nY ↦ decide (Y b ∈ cellInter δ X Y))) ≤
      (nX * nY * 2 ^ d : ℝ) / Fintype.card F :=
  voleBatch_sender_sim_of_ne_le hR hsep Y
    (fun view ↦
      let (_, shares, msgs) := view
      spatialSaPSIOutputOfMsg O δ (fun a ↦ (shares a).2) msgs Y)
    (cellInter δ X Y) (spatialSaPSI_falsePositive_le_pow O H X Y hR hrow)

end SpatialSAPSI

end SAPSI

end Cslib.Crypto.Protocols.StructureAwarePSI

