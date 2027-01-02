/-
Copyright (c) 2027 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.UniformLearning.MOSJuntaFinderTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.Ring

/-!
# End-to-end multi-tape Turing machine complexity of parametrized MOS `k`-junta learning

Composes the sample-chunking and relevant-coordinate-finder bounds from `MOSJuntaFinderTime`
with the generic `juntaTreeNodes` reduction from `JuntaReductionTime` to certify the
budget-parametrized Mossel–O'Donnell–Servedio exact `k`-junta learner
[O'Donnell, Theorem 6.36, p. 156][ODonnell2014].

The companion module `MOSUniform` computes valid integer budgets on-machine in polynomial time,
wraps `mosJuntaTreeNodes` into a uniform learner taking only `(n, k, r, rows)`, compiles the
output decision tree to a De Morgan circuit (`SampleCircuitLearner`, O'Donnell Definition 3.27),
and derives the `O(n ^ ((3/4) * k) * poly(n, log (1 / δ)))` asymptotic time bound.

## Main definitions

* `Cslib.MachineLearning.UniformLearning.MOSInput`, `.encMOSInput`: input record and encoding.
* `Cslib.MachineLearning.UniformLearning.mosJuntaTreeNodes`: breadth-first heap-encoded tree
  construction for the MOS `k`-junta learner.
* `Cslib.MachineLearning.UniformLearning.mosJuntaTime`: explicit native TM time and space bound.

## Main results

* `Cslib.MachineLearning.UniformLearning.mosJuntaLearner_eq_decodeHeapTree_mosJuntaTreeNodes`:
  identifies `mosJuntaLearner` with decoding the output of `mosJuntaTreeNodes`.
* `Cslib.MachineLearning.UniformLearning.computableInO_mosJuntaTreeNodes`: certifies
  `mosJuntaTreeNodes` in `ComputableInOWithOutput` with bound `mosJuntaTime D`.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*, §6.4, Theorem 6.36, p. 156][ODonnell2014]
-/

public section

namespace Cslib.MachineLearning.UniformLearning

open Turing.MultiTapeTM Complexity.XORSAT Encoding
open scoped Complexity.XORSAT.Dense
open Cslib.MachineLearning.PACLearning

/-! ### Input record and parametrized MOS learner -/

/-- Input record for the budget-parametrized MOS `k`-junta learner `mosJuntaTreeNodes`. -/
structure MOSInput where
  /-- Reduction configuration (with `param = m₁`, `constSamples = m₀`, `findSamples = m₁ + m₂`). -/
  cfg : JuntaConfig ℕ
  /-- Number of examples per heap node block (`N_node`). -/
  nodeSamples : ℕ
  /-- Flat list of labeled example rows. -/
  rows : Dense.System

/-- Encoding of `MOSInput`. -/
enc_structure encMOSInput : MOSInput where
  cfg : (encJuntaConfig ℕ encNat),
  nodeSamples : encNat,
  rows : Dense.encSystem

/-- End-to-end tree-node computation for the parametrized MOS `k`-junta learner: chunks `rows` into
`2 ^ (k + 1) - 1` heap blocks of size `nodeSamples` and runs `juntaTreeNodes mosRelevantFinder`. -/
@[expose] def mosJuntaTreeNodes (x : MOSInput) : List TreeEntry :=
  juntaTreeNodes mosRelevantFinder x.cfg (chunkBlocks x.cfg.juntaSize x.nodeSamples x.rows)

/-- `mosJuntaLearner` evaluates the decision tree decoded from `mosJuntaTreeNodes`. -/
theorem mosJuntaLearner_eq_decodeHeapTree_mosJuntaTreeNodes {n k m₀ m₁ m₂ N_node : ℕ}
    (e : PACLearning.LabeledSample (BitString n) Bool ((2 ^ (k + 1) - 1) * N_node)) :
    mosJuntaLearner n k m₀ m₁ m₂ N_node e =
      (decodeHeapTree n
        (mosJuntaTreeNodes ⟨⟨m₁, n, k, m₀, m₁ + m₂⟩, N_node, (sampleSystem e).rows⟩)
        k 1).eval :=
  rfl

/-- Explicit multi-tape Turing machine time and space bound for `mosJuntaTreeNodes`. -/
@[expose] def mosJuntaTime (D : ℕ) (x : MOSInput) : ℕ :=
  let m₁ := x.cfg.param
  let n := x.cfg.dim
  let k := x.cfg.juntaSize
  let m₀ := x.cfg.constSamples
  let M_find := x.cfg.findSamples
  let M₂ := (n + 1) ^ mosF2Degree k
  let W := n + k + m₀.size + m₁.size + M_find.size + x.nodeSamples.size +
    x.rows.length.size + Dense.maxRowWidth x.rows + 1
  let B₁ := m₁ * (n + 1) + (k + 1) * (n + 1) + 1
  2 ^ (D * (k + 1)) * ((encMOSInput x).length + (x.rows.length + 1) * W ^ D) +
  2 ^ (k + 1) *
    ((n + 1) ^ mosDegree k * B₁ ^ D +
     M₂ ^ 3 + M₂ ^ 2 * (M_find + n + 1) + M₂ * (M_find + 1) ^ 2 +
     M₂ * (M_find + 1) * W ^ D + (M_find + 1) ^ 2 * W)

/-! ### Private size and per-node complexity helpers -/

private theorem length_freeIndices_le (n : ℕ) (ρ : PathConstraint) :
    (freeIndices n ρ).length ≤ n := by
  unfold freeIndices
  exact (List.length_filter_le _ _).trans (by simp)

private theorem maxRowWidth_filterRestriction_le' (n : ℕ) (ρ : PathConstraint)
    (rows : Dense.System) :
    Dense.maxRowWidth (filterRestriction n ρ rows) ≤ n := by
  refine listMax_le fun r hr => ?_
  unfold filterRestriction at hr
  obtain ⟨e, _, he⟩ := List.mem_flatMap.mp hr
  split_ifs at he with h
  · simp only [List.mem_singleton] at he
    subst he
    simpa [dropByPath] using length_freeIndices_le n ρ
  · simp at he

/-- Encoding length bound for a dense system with bounded row count and row width. -/
theorem length_encSystem_le_of_len_width {rows : Dense.System} {m n : ℕ}
    (hlen : rows.length ≤ m) (hW : Dense.maxRowWidth rows ≤ n) :
    (Dense.encSystem rows).length ≤ 5 * m * (n + 1) := by
  have h1 : (Dense.encSystem rows).length ≤ m * (2 * (2 * n + 2) + 1) := by
    refine length_encList_le_mul Dense.encRow hlen fun r hr => ?_
    exact (Dense.length_encRow_le_of_mem hr).trans (by omega)
  calc (Dense.encSystem rows).length ≤ m * (2 * (2 * n + 2) + 1) := h1
    _ ≤ m * (5 * (n + 1)) := Nat.mul_le_mul_left m (by omega)
    _ = 5 * m * (n + 1) := by ring

private theorem maxRowWidth_take_le (m : ℕ) (rows : Dense.System) :
    Dense.maxRowWidth (rows.take m) ≤ Dense.maxRowWidth rows :=
  listMax_le fun _ hr => Dense.length_coeffs_le_maxRowWidth (List.mem_of_mem_take hr)

private theorem maxRowWidth_drop_le (m : ℕ) (rows : Dense.System) :
    Dense.maxRowWidth (rows.drop m) ≤ Dense.maxRowWidth rows :=
  listMax_le fun _ hr => Dense.length_coeffs_le_maxRowWidth (List.mem_of_mem_drop hr)

private theorem maxBlockLen_chunkBlocks_le (k N_node : ℕ) (rows : Dense.System) :
    maxBlockLen (chunkBlocks k N_node rows) ≤ rows.length := by
  refine listMax_le fun b hb => ?_
  obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hb
  simp only [List.length_take, List.length_drop]
  omega

private theorem maxBlockWidth_chunkBlocks_le (k N_node : ℕ) (rows : Dense.System) :
    maxBlockWidth (chunkBlocks k N_node rows) ≤ Dense.maxRowWidth rows := by
  refine listMax_le fun b hb => ?_
  obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hb
  refine listMax_le fun _ hr => ?_
  exact Dense.length_coeffs_le_maxRowWidth (List.mem_of_mem_drop (List.mem_of_mem_take hr))

private theorem length_encList_chunkBlocks_le (k N_node : ℕ) (rows : Dense.System) :
    (encList Dense.encSystem (chunkBlocks k N_node rows)).length ≤
      2 * (2 ^ (k + 1) * ((Dense.encSystem rows).length + 1)) := by
  have hlen : (chunkBlocks k N_node rows).length ≤ 2 ^ (k + 1) := by simp [chunkBlocks]
  have h1 : (encList Dense.encSystem (chunkBlocks k N_node rows)).length ≤
      2 ^ (k + 1) * (2 * (Dense.encSystem rows).length + 1) := by
    refine length_encList_le_mul Dense.encSystem hlen fun b hb => ?_
    obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hb
    exact (length_encList_take_le Dense.encRow _ _).trans (length_encList_drop_le Dense.encRow _ _)
  calc _ ≤ 2 ^ (k + 1) * (2 * (Dense.encSystem rows).length + 1) := h1
    _ ≤ 2 ^ (k + 1) * (2 * ((Dense.encSystem rows).length + 1)) :=
        Nat.mul_le_mul_left _ (by omega)
    _ = 2 * (2 ^ (k + 1) * ((Dense.encSystem rows).length + 1)) := by ring

private theorem mosJunta_findArg_enc_bounds (cfg : JuntaConfig ℕ) (ρ : PathConstraint)
    (B : Dense.System) :
    let m₁ := cfg.param
    let n := cfg.dim
    let k := cfg.juntaSize
    let M_find := cfg.findSamples
    let arg := juntaFindArg cfg ρ B
    let W_top := n + k + m₁.size + M_find.size + 1
    let B₁_top := m₁ * (n + 1) + (k + 1) * (n + 1) + 1
    (encMOSBranchInput ⟨arg.dim, arg.juntaSize, arg.rows.take m₁⟩).length +
      (arg.juntaSize + 1) * (arg.dim + 1) + 1 ≤ 10 * B₁_top ∧
    (encFindInput ℕ encNat arg).length ≤ 10 * ((M_find + 1) * W_top) := by
  rcases cfg with ⟨m₁, n, k, m₀, M_find⟩
  dsimp only [juntaFindArg]
  set n' := (freeIndices n ρ).length
  set k' := k - ρ.length
  set R := ((filterRestriction n ρ B).drop m₀).take M_find
  set W_top := n + k + m₁.size + M_find.size + 1
  set B₁_top := m₁ * (n + 1) + (k + 1) * (n + 1) + 1
  have hn' : n' ≤ n := length_freeIndices_le n ρ
  have hk' : k' ≤ k := Nat.sub_le _ _
  have hm : R.length ≤ M_find := List.length_take_le _ _
  have hRW : Dense.maxRowWidth R ≤ n :=
    (maxRowWidth_take_le _ _).trans
      ((maxRowWidth_drop_le _ _).trans (maxRowWidth_filterRestriction_le' n ρ B))
  have hRenc : (Dense.encSystem R).length ≤ 5 * M_find * (n + 1) :=
    length_encSystem_le_of_len_width hm hRW
  have htake_enc : (Dense.encSystem (R.take m₁)).length ≤ 5 * m₁ * (n + 1) :=
    length_encSystem_le_of_len_width (List.length_take_le _ _) ((maxRowWidth_take_le _ _).trans hRW)
  have hm1s : (encNat m₁).length = m₁.size := by rw [Encoding.encNat_apply, Nat.size_eq_bits_len]
  have hn1 : (encUnary n').length = n' := by simp [encUnary_apply]
  have hk1 : (encUnary k').length = k' := by simp [encUnary_apply]
  constructor
  · have hB1_enc : (encMOSBranchInput ⟨n', k', R.take m₁⟩).length ≤
        5 * m₁ * (n + 1) + 2 * n + 2 * k + 3 := by
      have h1 : (encMOSBranchInput ⟨n', k', R.take m₁⟩).length ≤
          2 * (encUnary n').length + 2 * (encUnary k').length +
            (Dense.encSystem (R.take m₁)).length + 2 := by
        enc_len [encMOSBranchInput_apply]
      omega
    have hkn : (k' + 1) * (n' + 1) ≤ (k + 1) * (n + 1) :=
      Nat.mul_le_mul (Nat.add_le_add_right hk' 1) (Nat.add_le_add_right hn' 1)
    have h2n : 2 * n ≤ 2 * ((k + 1) * (n + 1)) := by
      have : n ≤ (k + 1) * (n + 1) :=
        (Nat.le_succ n).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos k))
      omega
    have h2k : 2 * k ≤ 2 * ((k + 1) * (n + 1)) := by
      have : k ≤ (k + 1) * (n + 1) :=
        (Nat.le_succ k).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos n))
      omega
    have h5 : 5 * m₁ * (n + 1) = 5 * (m₁ * (n + 1)) := by ring
    dsimp only [B₁_top]
    omega
  · have h1 : (encFindInput ℕ encNat ⟨m₁, n', k', R⟩).length ≤
        2 * (encNat m₁).length + 2 * (encUnary n').length + 2 * (encUnary k').length +
          (Dense.encSystem R).length + 3 := by
      enc_len [encFindInput_apply]
    have hW1 : n + 1 ≤ W_top := by
      dsimp only [W_top]
      omega
    have hM5 : 5 * M_find * (n + 1) ≤ 5 * ((M_find + 1) * W_top) := by
      calc 5 * M_find * (n + 1) = 5 * (M_find * (n + 1)) := by ring
        _ ≤ 5 * ((M_find + 1) * W_top) :=
            Nat.mul_le_mul_left 5 (Nat.mul_le_mul (Nat.le_succ M_find) hW1)
    have hW2 : W_top ≤ (M_find + 1) * W_top := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have hhead : 2 * m₁.size + 2 * n' + 2 * k' + 3 ≤ 5 * W_top := by
      dsimp only [W_top]
      omega
    omega

private theorem mosJunta_findArg_bound (dFind : ℕ) (cfg : JuntaConfig ℕ) (ρ : PathConstraint)
    (B : Dense.System) :
    let m₁ := cfg.param
    let n := cfg.dim
    let k := cfg.juntaSize
    let M_find := cfg.findSamples
    let arg := juntaFindArg cfg ρ B
    let m := arg.rows.length
    let M₂ := (arg.dim + 1) ^ mosF2Degree arg.juntaSize
    let W' := arg.dim + arg.juntaSize + arg.param.size + m.size + Dense.maxRowWidth arg.rows + 1
    let M₂_top := (n + 1) ^ mosF2Degree k
    let W_top := n + k + m₁.size + M_find.size + 1
    let B₁_top := m₁ * (n + 1) + (k + 1) * (n + 1) + 1
    (encFindInput ℕ encNat arg).length * (m + 1) +
      (arg.dim + 1) ^ mosDegree arg.juntaSize *
        ((encMOSBranchInput ⟨arg.dim, arg.juntaSize, arg.rows.take arg.param⟩).length +
          (arg.juntaSize + 1) * (arg.dim + 1) + 1) ^ dFind +
      M₂ ^ 3 + M₂ ^ 2 * (m + arg.dim + 1) + M₂ * (m + 1) ^ 2 +
      M₂ * (m + 1) * W' ^ dFind ≤
    10 * 10 ^ dFind *
      ((n + 1) ^ mosDegree k * B₁_top ^ dFind +
       M₂_top ^ 3 + M₂_top ^ 2 * (M_find + n + 1) + M₂_top * (M_find + 1) ^ 2 +
       M₂_top * (M_find + 1) * W_top ^ dFind + (M_find + 1) ^ 2 * W_top) := by
  rcases cfg with ⟨m₁, n, k, m₀, M_find⟩
  dsimp only [juntaFindArg]
  set n' := (freeIndices n ρ).length
  set k' := k - ρ.length
  set R := ((filterRestriction n ρ B).drop m₀).take M_find
  set M₂ := (n' + 1) ^ mosF2Degree k'
  set M₂_top := (n + 1) ^ mosF2Degree k
  set W' := n' + k' + m₁.size + R.length.size + Dense.maxRowWidth R + 1
  set W_top := n + k + m₁.size + M_find.size + 1
  set B₁_top := m₁ * (n + 1) + (k + 1) * (n + 1) + 1
  have hn' : n' ≤ n := length_freeIndices_le n ρ
  have hk' : k' ≤ k := Nat.sub_le _ _
  have hm : R.length ≤ M_find := List.length_take_le _ _
  have hRW : Dense.maxRowWidth R ≤ n :=
    (maxRowWidth_take_le _ _).trans
      ((maxRowWidth_drop_le _ _).trans (maxRowWidth_filterRestriction_le' n ρ B))
  obtain ⟨hB1_le, hE_arg⟩ := mosJunta_findArg_enc_bounds ⟨m₁, n, k, m₀, M_find⟩ ρ B
  dsimp only [juntaFindArg] at hB1_le hE_arg
  have hM₂_le : M₂ ≤ M₂_top :=
    (Nat.pow_le_pow_left (Nat.add_le_add_right hn' 1) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos n) (mosF2Degree_mono hk'))
  have hDeg_le : (n' + 1) ^ mosDegree k' ≤ (n + 1) ^ mosDegree k :=
    (Nat.pow_le_pow_left (Nat.add_le_add_right hn' 1) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos n) (mosDegree_mono hk'))
  have hW'_le : W' ≤ 2 * W_top := by
    have hsz : R.length.size ≤ M_find.size := Nat.size_le_size hm
    dsimp only [W', W_top]
    omega
  have hB1_term : (n' + 1) ^ mosDegree k' *
      ((encMOSBranchInput ⟨n', k', R.take m₁⟩).length + (k' + 1) * (n' + 1) + 1) ^ dFind ≤
      10 ^ dFind * ((n + 1) ^ mosDegree k * B₁_top ^ dFind) := by
    have hp := (Nat.pow_le_pow_left hB1_le dFind).trans_eq (Nat.mul_pow _ _ _)
    calc _ ≤ (n + 1) ^ mosDegree k * (10 ^ dFind * B₁_top ^ dFind) := Nat.mul_le_mul hDeg_le hp
      _ = 10 ^ dFind * ((n + 1) ^ mosDegree k * B₁_top ^ dFind) := by ring
  have hEm_term : (encFindInput ℕ encNat ⟨m₁, n', k', R⟩).length * (R.length + 1) ≤
      10 * ((M_find + 1) ^ 2 * W_top) := by
    calc _ ≤ (10 * ((M_find + 1) * W_top)) * (M_find + 1) :=
          Nat.mul_le_mul hE_arg (Nat.add_le_add_right hm 1)
      _ = 10 * ((M_find + 1) ^ 2 * W_top) := by ring
  have hM3 : M₂ ^ 3 ≤ M₂_top ^ 3 := Nat.pow_le_pow_left hM₂_le 3
  have hM2 : M₂ ^ 2 * (R.length + n' + 1) ≤ M₂_top ^ 2 * (M_find + n + 1) :=
    Nat.mul_le_mul (Nat.pow_le_pow_left hM₂_le 2) (by omega)
  have hMm2 : M₂ * (R.length + 1) ^ 2 ≤ M₂_top * (M_find + 1) ^ 2 :=
    Nat.mul_le_mul hM₂_le (Nat.pow_le_pow_left (Nat.add_le_add_right hm 1) 2)
  have hMW : M₂ * (R.length + 1) * W' ^ dFind ≤
      10 ^ dFind * (M₂_top * (M_find + 1) * W_top ^ dFind) := by
    have hp : W' ^ dFind ≤ 10 ^ dFind * W_top ^ dFind :=
      (Nat.pow_le_pow_left (by omega : W' ≤ 10 * W_top) dFind).trans_eq (Nat.mul_pow _ _ _)
    calc _ ≤ M₂_top * (M_find + 1) * (10 ^ dFind * W_top ^ dFind) :=
          Nat.mul_le_mul (Nat.mul_le_mul hM₂_le (Nat.add_le_add_right hm 1)) hp
      _ = 10 ^ dFind * (M₂_top * (M_find + 1) * W_top ^ dFind) := by ring
  have h10d : 1 ≤ 10 ^ dFind := Nat.one_le_pow _ _ (by decide)
  have hfin (A B C1 C2 C3 C4 C5 C6 : ℕ) (h10 : 1 ≤ B)
      (h : A ≤ B * C1 + C2 + C3 + C4 + B * C5 + 10 * C6) :
      A ≤ 10 * B * (C1 + C2 + C3 + C4 + C5 + C6) := by
    have hring : 10 * B * (C1 + C2 + C3 + C4 + C5 + C6) =
        10 * (B * C1) + (10 * B) * C2 + (10 * B) * C3 + (10 * B) * C4 +
        10 * (B * C5) + B * (10 * C6) := by ring
    have ha : C2 ≤ (10 * B) * C2 := Nat.le_mul_of_pos_left _ (by omega)
    have hb : C3 ≤ (10 * B) * C3 := Nat.le_mul_of_pos_left _ (by omega)
    have hc : C4 ≤ (10 * B) * C4 := Nat.le_mul_of_pos_left _ (by omega)
    have hd : 10 * C6 ≤ B * (10 * C6) := Nat.le_mul_of_pos_left _ (by omega)
    rw [hring]
    omega
  exact hfin _ (10 ^ dFind) _ _ _ _ _ _ h10d (by omega)

private theorem computableInO_mosCfgBlks :
    ∃ dChk : ℕ, ComputableInOWithOutput
      (fun x : MOSInput =>
        TreeNodesInput.mk x.cfg (chunkBlocks x.cfg.juntaSize x.nodeSamples x.rows))
      encMOSInput (encTreeNodesInput ℕ encNat)
      (fun x =>
        let E := (encMOSInput x).length
        let Wc := x.cfg.juntaSize + x.nodeSamples.size + x.rows.length.size +
          Dense.maxRowWidth x.rows + 1
        2 ^ (max dChk 2 * (x.cfg.juntaSize + 1)) * (E + (x.rows.length + 1) * Wc ^ dChk))
      (fun x =>
        let E := (encMOSInput x).length
        let Wc := x.cfg.juntaSize + x.nodeSamples.size + x.rows.length.size +
          Dense.maxRowWidth x.rows + 1
        2 ^ (max dChk 2 * (x.cfg.juntaSize + 1)) * (E + (x.rows.length + 1) * Wc ^ dChk)) := by
  obtain ⟨dChk, hChk⟩ := computableInO_chunkBlocks
  have hk_cfg := (encJuntaConfig_juntaSize_inO ℕ encNat).comp_linear encMOSInput_cfg_inO
  have hchkIn := encChunkInput_mk_inO hk_cfg encMOSInput_nodeSamples_inO encMOSInput_rows_inO
  have hblks := hChk.comp hchkIn
  have hpair := encTreeNodesInput_mk_inO ℕ encNat encMOSInput_cfg_inO hblks
  refine ⟨dChk, hpair.mono 40 (fun x => ?_) (fun x => ?_)⟩
  all_goals
    rcases x with ⟨⟨m₁, n, k, m₀, M_find⟩, N_node, rows⟩
    dsimp only [Function.comp_apply]
    set x₀ : MOSInput := ⟨⟨m₁, n, k, m₀, M_find⟩, N_node, rows⟩
    set E := (encMOSInput x₀).length
    set Wc := k + N_node.size + rows.length.size + Dense.maxRowWidth rows + 1
    set D0 := max dChk 2
    set Q := 2 ^ (D0 * (k + 1)) * (E + (rows.length + 1) * Wc ^ dChk)
    have hD0_ge : dChk ≤ D0 := le_max_left _ _
    have hD0_2 : 2 ≤ D0 := le_max_right _ _
    have h2k_pos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
    have h2D0_pos : 1 ≤ 2 ^ (D0 * (k + 1)) := Nat.one_le_two_pow
    have hWc_pos : 1 ≤ Wc ^ dChk := Nat.one_le_pow _ _ (by dsimp only [Wc]; omega)
    have hpos_rhs : 1 ≤ (rows.length + 1) * Wc ^ dChk := Nat.mul_pos (Nat.succ_pos _) hWc_pos
    have h2_dChk : 2 ^ (dChk * (k + 1)) ≤ 2 ^ (D0 * (k + 1)) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hD0_ge)
    have h2_2 : 2 ^ (2 * (k + 1)) ≤ 2 ^ (D0 * (k + 1)) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hD0_2)
    have h2_1 : 2 ^ (k + 1) ≤ 2 ^ (D0 * (k + 1)) :=
      Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left (k + 1) (by omega : 0 < D0))
    have hQ_ge_2D0 : 2 ^ (D0 * (k + 1)) ≤ Q := Nat.le_mul_of_pos_right _ (by omega)
    have hQ_ge_E : E ≤ Q := (Nat.le_add_right E _).trans (Nat.le_mul_of_pos_left _ h2D0_pos)
    have hrowsL : (Dense.encSystem rows).length ≤ E := encMOSInput_rows_length_le x₀
    have hNL : (encNat N_node).length ≤ E := encMOSInput_nodeSamples_length_le x₀
    have hkL : (encUnary k).length ≤ E :=
      (encJuntaConfig_juntaSize_length_le ℕ encNat x₀.cfg).trans (encMOSInput_cfg_length_le x₀)
    have hInL : (encChunkInput ⟨k, N_node, rows⟩).length ≤ 5 * E + 3 := by
      have h1 : (encChunkInput ⟨k, N_node, rows⟩).length ≤
          2 * (encUnary k).length + 2 * (encNat N_node).length +
            (Dense.encSystem rows).length + 3 := by
        enc_len [encChunkInput_apply]
      omega
    have hE1 : E + 1 ≤ 2 * (E + (rows.length + 1) * Wc ^ dChk) := by omega
    have h2E : 2 ^ (2 * (k + 1)) * ((Dense.encSystem rows).length + 1) ≤ 2 * Q := by
      calc _ ≤ 2 ^ (D0 * (k + 1)) * (E + 1) := Nat.mul_le_mul h2_2 (by omega)
        _ ≤ 2 ^ (D0 * (k + 1)) * (2 * (E + (rows.length + 1) * Wc ^ dChk)) :=
            Nat.mul_le_mul_left _ hE1
        _ = 2 * Q := by
            dsimp only [Q]
            ring
    have h1E : 2 ^ (k + 1) * ((Dense.encSystem rows).length + 1) ≤ 2 * Q :=
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
        (by omega : k + 1 ≤ 2 * (k + 1)))).trans h2E
    have h1W : 2 ^ (k + 1) * (rows.length + 1) * Wc ^ dChk ≤ Q := by
      calc _ = 2 ^ (k + 1) * ((rows.length + 1) * Wc ^ dChk) := by ring
        _ ≤ 2 ^ (D0 * (k + 1)) * ((rows.length + 1) * Wc ^ dChk) := Nat.mul_le_mul_right _ h2_1
        _ ≤ Q := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    have hW_only : (rows.length + 1) * Wc ^ dChk ≤ Q :=
      (Nat.le_mul_of_pos_left _ h2k_pos).trans (by rw [← mul_assoc]; exact h1W)
    omega

private theorem mosJuntaTreeNodes_combine (t1 t2 t3 t4 c1 c2 q1 q2 : ℕ)
    (h1 : t1 ≤ q1) (h2 : t2 ≤ 10 * q1) (h3 : t3 ≤ q1)
    (h4 : t4 ≤ 11 * q1 + c2 * q1 + c1 * q2) :
    t1 + (t2 + t3 + t4) ≤ (200 * (c1 + c2 + 10)) * (q1 + q2 + 1) := by
  have hr : (200 * (c1 + c2 + 10)) * (q1 + q2 + 1) =
      (200 * c1) * q1 + (200 * c2) * q1 + 2000 * q1 +
      (200 * c1) * q2 + (200 * c2) * q2 + 2000 * q2 +
      (200 * c1 + 200 * c2 + 2000) := by ring
  have ha : 23 * q1 ≤ 2000 * q1 := Nat.mul_le_mul_right _ (by decide)
  have hb : c2 * q1 ≤ (200 * c2) * q1 := Nat.mul_le_mul_right _ (by omega)
  have hc : c1 * q2 ≤ (200 * c1) * q2 := Nat.mul_le_mul_right _ (by omega)
  rw [hr]
  omega

private theorem mosJuntaTreeNodes_Q1_bounds {dChk dTree D : ℕ}
    (hD_chk : max dChk 2 ≤ D) (hD_2tree : 2 * dTree ≤ D) (x : MOSInput) :
    let m₁ := x.cfg.param
    let n := x.cfg.dim
    let k := x.cfg.juntaSize
    let m₀ := x.cfg.constSamples
    let M_find := x.cfg.findSamples
    let N_node := x.nodeSamples
    let rows := x.rows
    let E := (encMOSInput x).length
    let blks := chunkBlocks k N_node rows
    let tn : TreeNodesInput ℕ := ⟨x.cfg, blks⟩
    let W := n + k + m₀.size + m₁.size + M_find.size + N_node.size +
      rows.length.size + Dense.maxRowWidth rows + 1
    let Q1 := 2 ^ (D * (k + 1)) * (E + (rows.length + 1) * W ^ D)
    2 ^ (max dChk 2 * (k + 1)) *
        (E + (rows.length + 1) *
          (k + N_node.size + rows.length.size + Dense.maxRowWidth rows + 1) ^ dChk) ≤ Q1 ∧
    ((blks.length + 1) * (n.size + 1)) ^ dTree ≤ Q1 ∧
    (blks.length + 1) * ((blks.length + 1) * (k + 1) * (n.size + 1)) ≤ Q1 ∧
    (blks.length + 1) * ((maxBlockLen blks + 1) * treeNodesWidth tn ^ dTree) ≤ 3 ^ D * Q1 ∧
    (blks.length + 1) * (encTreeNodesInput ℕ encNat tn).length ≤ 10 * Q1 := by
  rcases x with ⟨⟨m₁, n, k, m₀, M_find⟩, N_node, rows⟩
  dsimp only [treeNodesWidth]
  set x₀ : MOSInput := ⟨⟨m₁, n, k, m₀, M_find⟩, N_node, rows⟩
  set E := (encMOSInput x₀).length
  set W := n + k + m₀.size + m₁.size + M_find.size + N_node.size +
    rows.length.size + Dense.maxRowWidth rows + 1
  set blks := chunkBlocks k N_node rows
  set Q1 := 2 ^ (D * (k + 1)) * (E + (rows.length + 1) * W ^ D)
  have hD_ge_chk : dChk ≤ D := (le_max_left dChk 2).trans hD_chk
  have hD_ge_2 : 2 ≤ D := (le_max_right dChk 2).trans hD_chk
  have hD_ge_tree : dTree ≤ D := by omega
  have hW_pos : 1 ≤ W := by
    dsimp only [W]
    omega
  have hnsz_le : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  have hnsz_W : n.size + 1 ≤ W := by
    dsimp only [W]
    omega
  have hk_W : k + 1 ≤ W := by
    dsimp only [W]
    omega
  have hrowsL : (Dense.encSystem rows).length ≤ E := encMOSInput_rows_length_le x₀
  have hcfgL : (encJuntaConfig ℕ encNat x₀.cfg).length ≤ E := encMOSInput_cfg_length_le x₀
  have hblks_len1 : blks.length + 1 ≤ 2 ^ (k + 1) := by
    have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
    have : blks.length = 2 ^ (k + 1) - 1 := by simp [blks, chunkBlocks]
    omega
  have hblks_enc : (encList Dense.encSystem blks).length ≤ 2 * (2 ^ (k + 1) * (E + 1)) :=
    (length_encList_chunkBlocks_le k N_node rows).trans
      (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (Nat.add_le_add_right hrowsL 1)))
  have hcfgBlks : (encTreeNodesInput ℕ encNat ⟨x₀.cfg, blks⟩).length ≤
      2 * E + 2 * (2 ^ (k + 1) * (E + 1)) + 1 := by
    rw [encTreeNodesInput_apply, length_encProd]
    dsimp only
    omega
  have h2_2 : 2 ^ (2 * (k + 1)) ≤ 2 ^ (D * (k + 1)) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hD_ge_2)
  have h2_1 : 2 ^ (k + 1) ≤ 2 ^ (D * (k + 1)) :=
    Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left (k + 1) (by omega : 0 < D))
  have h2E_Q1 : 2 ^ (2 * (k + 1)) * (E + 1) ≤ 2 * Q1 := by
    have h2 : E + 1 ≤ 2 * (E + (rows.length + 1) * W ^ D) := by
      have : 1 ≤ (rows.length + 1) * W ^ D :=
        Nat.mul_pos (Nat.succ_pos _) (Nat.one_le_pow _ _ hW_pos)
      omega
    calc _ ≤ 2 ^ (D * (k + 1)) * (E + 1) := Nat.mul_le_mul_right _ h2_2
      _ ≤ 2 ^ (D * (k + 1)) * (2 * (E + (rows.length + 1) * W ^ D)) := Nat.mul_le_mul_left _ h2
      _ = 2 * Q1 := by
          dsimp only [Q1]
          rw [mul_left_comm]
  have h1E_Q1 : 2 ^ (k + 1) * (E + 1) ≤ 2 * Q1 :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
      (by omega : k + 1 ≤ 2 * (k + 1)))).trans h2E_Q1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hchk_W : k + N_node.size + rows.length.size + Dense.maxRowWidth rows + 1 ≤ W := by
      dsimp only [W]
      omega
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hD_chk))
      (Nat.add_le_add_left (Nat.mul_le_mul_left _
        ((Nat.pow_le_pow_left hchk_W dChk).trans (Nat.pow_le_pow_right hW_pos hD_ge_chk))) E)
  · calc _ ≤ (2 ^ (k + 1) * W) ^ dTree :=
          Nat.pow_le_pow_left (Nat.mul_le_mul hblks_len1 hnsz_W) _
      _ = 2 ^ (dTree * (k + 1)) * W ^ dTree := by rw [Nat.mul_pow, ← pow_mul, mul_comm (k + 1)]
      _ ≤ 2 ^ (D * (k + 1)) * ((rows.length + 1) * W ^ D) :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hD_ge_tree))
            ((Nat.pow_le_pow_right hW_pos hD_ge_tree).trans
              (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
      _ ≤ Q1 := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  · have hW2 : W * W ≤ W ^ D := by
      rw [← sq]
      exact Nat.pow_le_pow_right hW_pos hD_ge_2
    calc _ ≤ 2 ^ (k + 1) * (2 ^ (k + 1) * W * W) :=
          Nat.mul_le_mul hblks_len1 (Nat.mul_le_mul (Nat.mul_le_mul hblks_len1 hk_W) hnsz_W)
      _ = 2 ^ (2 * (k + 1)) * (W * W) := by
          rw [two_mul, pow_add]
          ring
      _ ≤ 2 ^ (D * (k + 1)) * ((rows.length + 1) * W ^ D) :=
          Nat.mul_le_mul h2_2 (hW2.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
      _ ≤ Q1 := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  · have hml : maxBlockLen blks ≤ rows.length := maxBlockLen_chunkBlocks_le k N_node rows
    have hmw : maxBlockWidth blks ≤ Dense.maxRowWidth rows :=
      maxBlockWidth_chunkBlocks_le k N_node rows
    have hmsz : (maxBlockLen blks).size ≤ rows.length.size := Nat.size_le_size hml
    have hkn : k * (n.size + 1) ≤ W ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul (Nat.le_of_succ_le hk_W) hnsz_W
    have hW_sq : W ≤ W ^ 2 := Nat.le_self_pow (by decide) W
    have hbase : n + k + m₀.size + M_find.size + (maxBlockLen blks).size +
        maxBlockWidth blks + k * (n.size + 1) + 1 ≤ 3 * W ^ 2 := by
      dsimp only [W] at hW_sq hkn ⊢
      omega
    have hpow : (n + k + m₀.size + M_find.size + (maxBlockLen blks).size +
        maxBlockWidth blks + k * (n.size + 1) + 1) ^ dTree ≤ 3 ^ D * W ^ D := by
      calc _ ≤ (3 * W ^ 2) ^ dTree := Nat.pow_le_pow_left hbase dTree
        _ = 3 ^ dTree * W ^ (2 * dTree) := by rw [Nat.mul_pow, ← pow_mul]
        _ ≤ 3 ^ D * W ^ D :=
            Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hD_ge_tree)
              (Nat.pow_le_pow_right hW_pos hD_2tree)
    calc _ ≤ 2 ^ (D * (k + 1)) * ((rows.length + 1) * (3 ^ D * W ^ D)) :=
          Nat.mul_le_mul (hblks_len1.trans h2_1) (Nat.mul_le_mul (Nat.add_le_add_right hml 1) hpow)
      _ = 3 ^ D * (2 ^ (D * (k + 1)) * ((rows.length + 1) * W ^ D)) := by ring
      _ ≤ 3 ^ D * Q1 := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
  · have h1 : (blks.length + 1) * (2 * E + 2 * (2 ^ (k + 1) * (E + 1)) + 1) ≤
        2 ^ (k + 1) * (3 * (E + 1) + 2 * (2 ^ (k + 1) * (E + 1))) :=
      Nat.mul_le_mul hblks_len1 (by omega)
    have h2 : 2 ^ (k + 1) * (3 * (E + 1) + 2 * (2 ^ (k + 1) * (E + 1))) =
        3 * (2 ^ (k + 1) * (E + 1)) + 2 * (2 ^ (2 * (k + 1)) * (E + 1)) := by
      rw [two_mul, pow_add]
      ring
    have h3 := Nat.mul_le_mul_left (blks.length + 1) hcfgBlks
    dsimp only [x₀] at h3
    rw [h2] at h1
    omega

private theorem mosJuntaTreeNodes_parts_bound {dChk dFind dTree D : ℕ}
    (hD_chk : max dChk 2 ≤ D) (hD_find : dFind ≤ D) (hD_2tree : 2 * dTree ≤ D) (x : MOSInput) :
    let m₁ := x.cfg.param
    let n := x.cfg.dim
    let k := x.cfg.juntaSize
    let M_find := x.cfg.findSamples
    let N_node := x.nodeSamples
    let rows := x.rows
    let E := (encMOSInput x).length
    let blks := chunkBlocks k N_node rows
    let tn : TreeNodesInput ℕ := ⟨x.cfg, blks⟩
    let midL := (encTreeNodesInput ℕ encNat tn).length
    let tCfg := 2 ^ (max dChk 2 * (k + 1)) *
      (E + (rows.length + 1) *
        (k + N_node.size + rows.length.size + Dense.maxRowWidth rows + 1) ^ dChk)
    let tLeaf := ((blks.length + 1) * (n.size + 1)) ^ dTree
    let tA2 := (blks.length + 1) * (k + 1) * (n.size + 1)
    let tA3 := (maxBlockLen blks + 1) * treeNodesWidth tn ^ dTree
    let M₂ := (n + 1) ^ mosF2Degree k
    let Wf := n + k + m₁.size + M_find.size + 1
    let B₁ := m₁ * (n + 1) + (k + 1) * (n + 1) + 1
    let tA4 := 20 * 10 ^ dFind *
      ((n + 1) ^ mosDegree k * B₁ ^ dFind +
       M₂ ^ 3 + M₂ ^ 2 * (M_find + n + 1) + M₂ * (M_find + 1) ^ 2 +
       M₂ * (M_find + 1) * Wf ^ dFind + (M_find + 1) ^ 2 * Wf)
    let C_out := 200 * (20 * 10 ^ dFind + 3 ^ D + 10)
    tCfg + (midL + tLeaf + (blks.length + 1) * (midL + tA2 + tA3 + tA4)) ≤
      C_out * (mosJuntaTime D x + 1) ∧
    tCfg + (midL + tLeaf + tA2 + tA3 + tA4) ≤ C_out * (mosJuntaTime D x + 1) := by
  obtain ⟨htCfg_Q1, hRevT, hTreeM, hTreeY, hblks_E⟩ :=
    mosJuntaTreeNodes_Q1_bounds hD_chk hD_2tree x
  rcases x with ⟨⟨m₁, n, k, m₀, M_find⟩, N_node, rows⟩
  dsimp only [mosJuntaTime, treeNodesWidth] at htCfg_Q1 hRevT hTreeM hTreeY hblks_E ⊢
  set x₀ : MOSInput := ⟨⟨m₁, n, k, m₀, M_find⟩, N_node, rows⟩
  set E := (encMOSInput x₀).length
  set M₂ := (n + 1) ^ mosF2Degree k
  set W := n + k + m₀.size + m₁.size + M_find.size + N_node.size +
    rows.length.size + Dense.maxRowWidth rows + 1
  set B₁ := m₁ * (n + 1) + (k + 1) * (n + 1) + 1
  set blks := chunkBlocks k N_node rows
  set Q1 := 2 ^ (D * (k + 1)) * (E + (rows.length + 1) * W ^ D)
  set Q2 := 2 ^ (k + 1) * ((n + 1) ^ mosDegree k * B₁ ^ D + M₂ ^ 3 +
    M₂ ^ 2 * (M_find + n + 1) + M₂ * (M_find + 1) ^ 2 +
    M₂ * (M_find + 1) * W ^ D + (M_find + 1) ^ 2 * W)
  have hW_pos : 1 ≤ W := by dsimp only [W]; omega
  have hB1_pos : 1 ≤ B₁ := by dsimp only [B₁]; omega
  have hblks_len1 : blks.length + 1 ≤ 2 ^ (k + 1) := by
    have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
    have : blks.length = 2 ^ (k + 1) - 1 := by simp [blks, chunkBlocks]
    omega
  have hTb_le : (blks.length + 1) *
      (20 * 10 ^ dFind *
        ((n + 1) ^ mosDegree k * B₁ ^ dFind +
         M₂ ^ 3 + M₂ ^ 2 * (M_find + n + 1) + M₂ * (M_find + 1) ^ 2 +
         M₂ * (M_find + 1) * (n + k + m₁.size + M_find.size + 1) ^ dFind +
         (M_find + 1) ^ 2 * (n + k + m₁.size + M_find.size + 1))) ≤
      (20 * 10 ^ dFind) * Q2 := by
    have h1 := Nat.mul_le_mul_left ((n + 1) ^ mosDegree k)
      (Nat.pow_le_pow_right hB1_pos hD_find)
    have hW_find : n + k + m₁.size + M_find.size + 1 ≤ W := by dsimp only [W]; omega
    have h2 := Nat.mul_le_mul_left (M₂ * (M_find + 1))
      ((Nat.pow_le_pow_left hW_find dFind).trans (Nat.pow_le_pow_right hW_pos hD_find))
    have h3 := Nat.mul_le_mul_left ((M_find + 1) ^ 2) hW_find
    calc _ ≤ 2 ^ (k + 1) * (20 * 10 ^ dFind * ((n + 1) ^ mosDegree k * B₁ ^ D + M₂ ^ 3 +
          M₂ ^ 2 * (M_find + n + 1) + M₂ * (M_find + 1) ^ 2 +
          M₂ * (M_find + 1) * W ^ D + (M_find + 1) ^ 2 * W)) :=
          Nat.mul_le_mul hblks_len1 (Nat.mul_le_mul_left _ (by omega))
      _ = (20 * 10 ^ dFind) * Q2 := by dsimp only [Q2]; rw [mul_left_comm]
  have hmidL_Q1 := (Nat.le_mul_of_pos_left _ (Nat.succ_pos blks.length)).trans hblks_E
  set A1 := (encTreeNodesInput ℕ encNat ⟨x₀.cfg, blks⟩).length
  set A2 := (blks.length + 1) * (k + 1) * (n.size + 1)
  set A3 := (maxBlockLen blks + 1) *
    (n + k + m₀.size + M_find.size + (maxBlockLen blks).size +
      maxBlockWidth blks + k * (n.size + 1) + 1) ^ dTree
  set A4 := 20 * 10 ^ dFind *
    ((n + 1) ^ mosDegree k * B₁ ^ dFind +
     M₂ ^ 3 + M₂ ^ 2 * (M_find + n + 1) + M₂ * (M_find + 1) ^ 2 +
     M₂ * (M_find + 1) * (n + k + m₁.size + M_find.size + 1) ^ dFind +
     (M_find + 1) ^ 2 * (n + k + m₁.size + M_find.size + 1))
  have hstep_le : (blks.length + 1) * (A1 + A2 + A3 + A4) ≤
      11 * Q1 + 3 ^ D * Q1 + (20 * 10 ^ dFind) * Q2 := by
    have hdist : (blks.length + 1) * (A1 + A2 + A3 + A4) =
        (blks.length + 1) * A1 + (blks.length + 1) * A2 +
        (blks.length + 1) * A3 + (blks.length + 1) * A4 := by ring
    rw [hdist]
    omega
  have hA2_Q1 : A2 ≤ Q1 := (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans hTreeM
  have hA3_Q1 : A3 ≤ 3 ^ D * Q1 := (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans hTreeY
  have hA4_Q2 : A4 ≤ (20 * 10 ^ dFind) * Q2 :=
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans hTb_le
  refine ⟨mosJuntaTreeNodes_combine _ _ _ _ (20 * 10 ^ dFind) (3 ^ D) Q1 Q2
      htCfg_Q1 hmidL_Q1 hRevT hstep_le, ?_⟩
  have hassoc : ∀ a b c d e f : ℕ, a + (b + c + d + e + f) = a + (b + c + (d + e + f)) := by
    intros
    omega
  rw [hassoc]
  exact mosJuntaTreeNodes_combine _ _ _ _ (20 * 10 ^ dFind) (3 ^ D) Q1 Q2
    htCfg_Q1 hmidL_Q1 hRevT (by omega)

/-- **End-to-end native multi-tape Turing machine complexity of `mosJuntaTreeNodes`**
[O'Donnell, Theorem 6.36, p. 156][ODonnell2014]. -/
theorem computableInO_mosJuntaTreeNodes :
    ∃ D : ℕ, ComputableInOWithOutput mosJuntaTreeNodes encMOSInput (encList encTreeEntry)
      (mosJuntaTime D) (mosJuntaTime D) := by
  obtain ⟨dChk, hCfgBlks⟩ := computableInO_mosCfgBlks
  obtain ⟨dFind, hFind⟩ := computableInO_mosRelevantFinder
  let T_b : TreeNodesInput ℕ → ℕ := fun x =>
    let m₁ := x.cfg.param
    let n := x.cfg.dim
    let k := x.cfg.juntaSize
    let M_find := x.cfg.findSamples
    let M₂ := (n + 1) ^ mosF2Degree k
    let W := n + k + m₁.size + M_find.size + 1
    let B₁ := m₁ * (n + 1) + (k + 1) * (n + 1) + 1
    20 * 10 ^ dFind *
      ((n + 1) ^ mosDegree k * B₁ ^ dFind +
       M₂ ^ 3 + M₂ ^ 2 * (M_find + n + 1) + M₂ * (M_find + 1) ^ 2 +
       M₂ * (M_find + 1) * W ^ dFind + (M_find + 1) ^ 2 * W)
  have hT_le : ∀ (x : TreeNodesInput ℕ) ρ B, B ∈ x.blocks → ρ.length ≤ x.cfg.juntaSize →
      (∀ p ∈ ρ, p.coord < x.cfg.dim) →
      (let q := juntaFindArg x.cfg ρ B
       let m := q.rows.length
       let M₂ := (q.dim + 1) ^ mosF2Degree q.juntaSize
       let W := q.dim + q.juntaSize + q.param.size + m.size + Dense.maxRowWidth q.rows + 1
       (encFindInput ℕ encNat q).length * (m + 1) +
       (q.dim + 1) ^ mosDegree q.juntaSize *
         ((encMOSBranchInput ⟨q.dim, q.juntaSize, q.rows.take q.param⟩).length +
           (q.juntaSize + 1) * (q.dim + 1) + 1) ^ dFind +
       M₂ ^ 3 + M₂ ^ 2 * (m + q.dim + 1) + M₂ * (m + 1) ^ 2 + M₂ * (m + 1) * W ^ dFind) ≤
      T_b x := fun x ρ B _ _ _ =>
    (mosJunta_findArg_bound dFind x.cfg ρ B).trans
      (Nat.mul_le_mul_right _ (by omega : 10 * 10 ^ dFind ≤ 20 * 10 ^ dFind))
  have hS_le : ∀ (x : TreeNodesInput ℕ) ρ B, B ∈ x.blocks → ρ.length ≤ x.cfg.juntaSize →
      (∀ p ∈ ρ, p.coord < x.cfg.dim) →
      (let q := juntaFindArg x.cfg ρ B
       let m := q.rows.length
       let M₂ := (q.dim + 1) ^ mosF2Degree q.juntaSize
       let W := q.dim + q.juntaSize + q.param.size + m.size + Dense.maxRowWidth q.rows + 1
       (encFindInput ℕ encNat q).length +
       (q.dim + 1) ^ mosDegree q.juntaSize *
         ((encMOSBranchInput ⟨q.dim, q.juntaSize, q.rows.take q.param⟩).length +
           (q.juntaSize + 1) * (q.dim + 1) + 1) ^ dFind +
       M₂ ^ 2 + M₂ * (m + 1) + (m + 1) * W ^ dFind + M₂ * W ^ dFind) ≤
      T_b x := by
    intro x ρ B _ _ _
    have hbase := mosJunta_findArg_bound dFind x.cfg ρ B
    set q := juntaFindArg x.cfg ρ B
    set m := q.rows.length
    set M₂ := (q.dim + 1) ^ mosF2Degree q.juntaSize
    set W := q.dim + q.juntaSize + q.param.size + m.size + Dense.maxRowWidth q.rows + 1
    have hM₂_pos : 1 ≤ M₂ := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have h1 : (encFindInput ℕ encNat q).length ≤ (encFindInput ℕ encNat q).length * (m + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have h2 : M₂ ^ 2 ≤ M₂ ^ 3 := Nat.pow_le_pow_right hM₂_pos (by decide)
    have h3 : M₂ * (m + 1) ≤ M₂ * (m + 1) ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)
    have h4 : (m + 1) * W ^ dFind ≤ M₂ * (m + 1) * W ^ dFind := by
      have := Nat.le_mul_of_pos_left ((m + 1) * W ^ dFind) hM₂_pos
      have hr : M₂ * ((m + 1) * W ^ dFind) = M₂ * (m + 1) * W ^ dFind := by ring
      omega
    have h5 : M₂ * W ^ dFind ≤ M₂ * (m + 1) * W ^ dFind :=
      (Nat.le_mul_of_pos_right (M₂ * W ^ dFind) (Nat.succ_pos m)).trans_eq
        (by rw [Nat.succ_eq_add_one]; ring)
    have h2x : (encFindInput ℕ encNat q).length +
        (q.dim + 1) ^ mosDegree q.juntaSize *
          ((encMOSBranchInput ⟨q.dim, q.juntaSize, q.rows.take q.param⟩).length +
            (q.juntaSize + 1) * (q.dim + 1) + 1) ^ dFind +
        M₂ ^ 2 + M₂ * (m + 1) + (m + 1) * W ^ dFind + M₂ * W ^ dFind ≤
        2 * ((encFindInput ℕ encNat q).length * (m + 1) +
          (q.dim + 1) ^ mosDegree q.juntaSize *
            ((encMOSBranchInput ⟨q.dim, q.juntaSize, q.rows.take q.param⟩).length +
              (q.juntaSize + 1) * (q.dim + 1) + 1) ^ dFind +
          M₂ ^ 3 + M₂ ^ 2 * (m + q.dim + 1) + M₂ * (m + 1) ^ 2 + M₂ * (m + 1) * W ^ dFind) := by
      omega
    dsimp only [T_b]
    calc _ ≤ 2 * (10 * 10 ^ dFind * _) := h2x.trans (Nat.mul_le_mul_left 2 hbase)
      _ = 20 * 10 ^ dFind * _ := by ring
  obtain ⟨dTree, hTree⟩ := computableInO_juntaTreeNodes hFind mosRelevantFinder_lt hT_le hS_le
  have hfull := hTree.comp hCfgBlks
  let D := max (max dChk dFind) (2 * dTree) + 4
  let C_out := 200 * (20 * 10 ^ dFind + 3 ^ D + 10)
  refine ⟨D, (hfull.of_enc_eq fun _ => rfl).mono C_out
    (fun x => (mosJuntaTreeNodes_parts_bound (by omega) (by omega) (by omega) x).1)
    (fun x => (mosJuntaTreeNodes_parts_bound (by omega) (by omega) (by omega) x).2)⟩

end Cslib.MachineLearning.UniformLearning
