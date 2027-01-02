/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.UniformLearning.MOSJuntaFinderTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# End-to-end multi-tape Turing machine complexity of the MOS `k`-junta learner

Composes the sample-chunking and relevant-coordinate-finder bounds from `MOSJuntaFinderTime`
with the generic `juntaTreeNodes` reduction from `JuntaReductionTime` to certify the full
Mossel–O'Donnell–Servedio exact `k`-junta learner [O'Donnell, Theorem 6.36, p. 156][ODonnell2014]:

* `mosJuntaTreeNodes` and `mosJuntaLearner_eq_decodeHeapTree_mosJuntaTreeNodes`:
  identifies the decision tree produced by `mosJuntaLearner` with the output of `mosJuntaTreeNodes`.
* `computableInO_mosJuntaTreeNodes`: certifies `mosJuntaTreeNodes` in `ComputableInOWithOutput`
  on a native multi-tape Turing machine with explicit time and space bound `mosJuntaTime D`.
* `mosJuntaLearner_canonical_learns`: instantiates `mosJuntaLearner_learns` at the canonical
  sample sizes `mosM₀`, `mosM₁`, `mosM₂`, `mosNNode`.
* `mosJuntaTime_le_of_log_bound`: proves that for every `c ≥ 1`, whenever `n ≥ 1`, `2 ^ k ≤ n ^ c`,
  and `0 < δ ≤ 1`, the native multi-tape Turing machine running time at the canonical sample sizes
  is `O(n ^ ((3/4) * k) * (n + log (1 / δ) + 1) ^ E)`.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*, §6.5, Theorem 6.36, p. 156][ODonnell2014]
-/

public section

namespace Cslib.MachineLearning.UniformLearning

open Turing.MultiTapeTM Complexity.XORSAT Encoding
open scoped Complexity.XORSAT.Dense
open Cslib.MachineLearning.PACLearning

/-! ### Section 1: End-to-end `mosJuntaTreeNodes` and native TM bound -/

/-- Encoding for the end-to-end MOS `k`-junta learner input
`((m₁, n, k, m₀, M_find), (N_node, rows))`. -/
abbrev encMOSIn : ((ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × Dense.System)) ↪ List Bool :=
  encProd (encCfg encNat) (encProd encNat Dense.encSystem)

/-- End-to-end tree-node computation for the MOS `k`-junta learner: chunks `rows` into
`2 ^ (k + 1) - 1` heap blocks of size `N_node` and runs `juntaTreeNodes mosRelevantFinder`. -/
@[expose] def mosJuntaTreeNodes (x : (ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × Dense.System)) :
    List TreeEntry :=
  juntaTreeNodes mosRelevantFinder x.1 (chunkBlocks x.1.2.2.1 x.2.1 x.2.2)

/-- `mosJuntaLearner` evaluates the decision tree decoded from `mosJuntaTreeNodes`. -/
theorem mosJuntaLearner_eq_decodeHeapTree_mosJuntaTreeNodes {n k m₀ m₁ m₂ N_node : ℕ}
    (e : PACLearning.LabeledSample (BitString n) Bool ((2 ^ (k + 1) - 1) * N_node)) :
    mosJuntaLearner n k m₀ m₁ m₂ N_node e =
      (decodeHeapTree n
        (mosJuntaTreeNodes ((m₁, n, k, m₀, m₁ + m₂), (N_node, (sampleSystem e).rows)))
        k 1).eval :=
  rfl

/-- Explicit multi-tape Turing machine time and space bound for `mosJuntaTreeNodes`. -/
@[expose] def mosJuntaTime (D : ℕ) (x : (ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × Dense.System)) : ℕ :=
  let ((m₁, n, k, m₀, M_find), (N_node, rows)) := x
  let M₂ := (n + 1) ^ mosF2Degree k
  let W := n + k + m₀.size + m₁.size + M_find.size + N_node.size +
    rows.length.size + Dense.maxRowWidth rows + 1
  let B₁ := m₁ * (n + 1) + (k + 1) * (n + 1) + 1
  2 ^ (D * (k + 1)) * ((encMOSIn x).length + (rows.length + 1) * W ^ D) +
  2 ^ (k + 1) *
    ((n + 1) ^ mosDegree k * B₁ ^ D +
     M₂ ^ 3 + M₂ ^ 2 * (M_find + n + 1) + M₂ * (M_find + 1) ^ 2 +
     M₂ * (M_find + 1) * W ^ D + (M_find + 1) ^ 2 * W)

private theorem length_fst_le_encProd {α β : Type} (e₁ : α ↪ List Bool) (e₂ : β ↪ List Bool)
    (a : α) (b : β) : (e₁ a).length ≤ (encProd e₁ e₂ (a, b)).length := by
  rw [length_encProd]; dsimp only; omega

private theorem length_snd_le_encProd {α β : Type} (e₁ : α ↪ List Bool) (e₂ : β ↪ List Bool)
    (a : α) (b : β) : (e₂ b).length ≤ (encProd e₁ e₂ (a, b)).length := by
  rw [length_encProd]; dsimp only; omega

private theorem length_encList_le_mul {α : Type} (enc : α ↪ List Bool) {l : List α} {m b : ℕ}
    (hlen : l.length ≤ m) (helem : ∀ x ∈ l, (enc x).length ≤ b) :
    (encList enc l).length ≤ m * (2 * b + 1) := by
  induction l generalizing m with
  | nil => simp
  | cons a t ih =>
    cases m with
    | zero => simp at hlen
    | succ m =>
      have ha : (enc a).length ≤ b := helem a List.mem_cons_self
      have ht : (encList enc t).length ≤ m * (2 * b + 1) :=
        ih (by simpa using hlen) fun x hx => helem x (List.mem_cons_of_mem a hx)
      rw [encList_cons, List.length_append, length_delimit]
      calc 2 * (enc a).length + 1 + (encList enc t).length
          ≤ (2 * b + 1) + m * (2 * b + 1) := by omega
        _ = (m + 1) * (2 * b + 1) := by ring

private theorem length_encList_drop_le {α : Type} (enc : α ↪ List Bool) (k : ℕ) (l : List α) :
    (encList enc (l.drop k)).length ≤ (encList enc l).length := by
  induction l generalizing k with
  | nil => simp
  | cons a t ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [List.drop_succ_cons, encList_cons, List.length_append]
      exact (ih k).trans (Nat.le_add_left _ _)

private theorem length_encList_take_le {α : Type} (enc : α ↪ List Bool) (k : ℕ) (l : List α) :
    (encList enc (l.take k)).length ≤ (encList enc l).length := by
  induction l generalizing k with
  | nil => simp
  | cons a t ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [List.take_succ_cons, encList_cons, List.length_append]
      exact Nat.add_le_add_left (ih k) _

private theorem maxRowWidth_le_of_forall {rows : Dense.System} {w : ℕ}
    (h : ∀ r ∈ rows, r.coeffs.length ≤ w) : Dense.maxRowWidth rows ≤ w := by
  have hfold : ∀ (acc : ℕ) (l : Dense.System),
      acc ≤ w → (∀ r ∈ l, r.coeffs.length ≤ w) →
      l.foldl (fun a r => max a r.coeffs.length) acc ≤ w := by
    intro acc l hacc hl
    induction l generalizing acc with
    | nil => exact hacc
    | cons r t ih =>
      exact ih (max acc r.coeffs.length) (max_le hacc (hl r List.mem_cons_self))
        fun r' hr' => hl r' (List.mem_cons_of_mem r hr')
  exact hfold 0 rows (Nat.zero_le w) h

private theorem length_freeIndices_le (n : ℕ) (ρ : PathConstraint) :
    (freeIndices n ρ).length ≤ n := by
  unfold freeIndices
  exact (List.length_filter_le _ _).trans (by simp)

private theorem maxRowWidth_filterRestriction_le' (n : ℕ) (ρ : PathConstraint)
    (rows : Dense.System) :
    Dense.maxRowWidth (filterRestriction n ρ rows) ≤ n := by
  refine maxRowWidth_le_of_forall fun r hr => ?_
  unfold filterRestriction at hr
  obtain ⟨e, _, he⟩ := List.mem_flatMap.mp hr
  split_ifs at he with h
  · simp only [List.mem_singleton] at he
    subst he
    simpa [dropByPath] using length_freeIndices_le n ρ
  · simp at he

private theorem length_encSystem_le_of_len_width {rows : Dense.System} {m n : ℕ}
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
  maxRowWidth_le_of_forall fun _ hr =>
    Dense.length_coeffs_le_maxRowWidth (List.mem_of_mem_take hr)

private theorem maxRowWidth_drop_le (m : ℕ) (rows : Dense.System) :
    Dense.maxRowWidth (rows.drop m) ≤ Dense.maxRowWidth rows :=
  maxRowWidth_le_of_forall fun _ hr =>
    Dense.length_coeffs_le_maxRowWidth (List.mem_of_mem_drop hr)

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
  refine maxRowWidth_le_of_forall fun _ hr => ?_
  exact Dense.length_coeffs_le_maxRowWidth (List.mem_of_mem_drop (List.mem_of_mem_take hr))

private theorem length_encList_chunkBlocks_le (k N_node : ℕ) (rows : Dense.System) :
    (encList Dense.encSystem (chunkBlocks k N_node rows)).length ≤
      2 * (2 ^ (k + 1) * ((Dense.encSystem rows).length + 1)) := by
  have hlen : (chunkBlocks k N_node rows).length ≤ 2 ^ (k + 1) := by
    simp [chunkBlocks]
  have h1 : (encList Dense.encSystem (chunkBlocks k N_node rows)).length ≤
      2 ^ (k + 1) * (2 * (Dense.encSystem rows).length + 1) := by
    refine length_encList_le_mul Dense.encSystem hlen fun b hb => ?_
    obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hb
    exact (length_encList_take_le Dense.encRow _ _).trans (length_encList_drop_le Dense.encRow _ _)
  calc _ ≤ 2 ^ (k + 1) * (2 * (Dense.encSystem rows).length + 1) := h1
    _ ≤ 2 ^ (k + 1) * (2 * ((Dense.encSystem rows).length + 1)) :=
        Nat.mul_le_mul_left _ (by omega)
    _ = 2 * (2 ^ (k + 1) * ((Dense.encSystem rows).length + 1)) := by ring

private theorem mosJunta_findArg_bound (dFind : ℕ) (cfg : ℕ × ℕ × ℕ × ℕ × ℕ) (ρ : PathConstraint)
    (B : Dense.System) :
    let (m₁, n, k, _, M_find) := cfg
    let arg := juntaFindArg cfg ρ B
    let m := arg.2.2.2.length
    let M₂ := (arg.2.1 + 1) ^ mosF2Degree arg.2.2.1
    let W' := arg.2.1 + arg.2.2.1 + arg.1.size + m.size + Dense.maxRowWidth arg.2.2.2 + 1
    let M₂_top := (n + 1) ^ mosF2Degree k
    let W_top := n + k + m₁.size + M_find.size + 1
    let B₁_top := m₁ * (n + 1) + (k + 1) * (n + 1) + 1
    (encFindInput encNat arg).length * (m + 1) +
      (arg.2.1 + 1) ^ mosDegree arg.2.2.1 *
        ((encBranchIn (arg.2.1, arg.2.2.1, arg.2.2.2.take arg.1)).length +
          (arg.2.2.1 + 1) * (arg.2.1 + 1) + 1) ^ dFind +
      M₂ ^ 3 + M₂ ^ 2 * (m + arg.2.1 + 1) + M₂ * (m + 1) ^ 2 +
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
  have hRenc : (Dense.encSystem R).length ≤ 5 * M_find * (n + 1) :=
    length_encSystem_le_of_len_width hm hRW
  have htake_len : (R.take m₁).length ≤ m₁ := List.length_take_le _ _
  have htake_W : Dense.maxRowWidth (R.take m₁) ≤ n := (maxRowWidth_take_le _ _).trans hRW
  have htake_enc : (Dense.encSystem (R.take m₁)).length ≤ 5 * m₁ * (n + 1) :=
    length_encSystem_le_of_len_width htake_len htake_W
  have hM₂_le : M₂ ≤ M₂_top :=
    (Nat.pow_le_pow_left (Nat.add_le_add_right hn' 1) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos n) (mosF2Degree_mono hk'))
  have hDeg_le : (n' + 1) ^ mosDegree k' ≤ (n + 1) ^ mosDegree k :=
    (Nat.pow_le_pow_left (Nat.add_le_add_right hn' 1) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos n) (mosDegree_mono hk'))
  have hW'_le : W' ≤ 2 * W_top := by
    have hsz : R.length.size ≤ M_find.size := Nat.size_le_size hm
    dsimp only [W', W_top]; omega
  have hB1_enc : (encBranchIn (n', k', R.take m₁)).length ≤
      5 * m₁ * (n + 1) + 2 * n + 2 * k + 3 := by
    have h1 := length_encProd encUnary (encProd encUnary Dense.encSystem) (n', k', R.take m₁)
    have h2 := length_encProd encUnary Dense.encSystem (k', R.take m₁)
    have hn1 : (encUnary n').length = n' := by simp [encUnary_apply]
    have hk1 : (encUnary k').length = k' := by simp [encUnary_apply]
    dsimp only [encBranchIn] at h1 h2 ⊢; omega
  have hB1_le : (encBranchIn (n', k', R.take m₁)).length + (k' + 1) * (n' + 1) + 1 ≤
      10 * B₁_top := by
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
    dsimp only [B₁_top]; omega
  have hB1_term : (n' + 1) ^ mosDegree k' *
      ((encBranchIn (n', k', R.take m₁)).length + (k' + 1) * (n' + 1) + 1) ^ dFind ≤
      10 ^ dFind * ((n + 1) ^ mosDegree k * B₁_top ^ dFind) := by
    have hp := (Nat.pow_le_pow_left hB1_le dFind).trans_eq (Nat.mul_pow _ _ _)
    calc _ ≤ (n + 1) ^ mosDegree k * (10 ^ dFind * B₁_top ^ dFind) :=
          Nat.mul_le_mul hDeg_le hp
      _ = 10 ^ dFind * ((n + 1) ^ mosDegree k * B₁_top ^ dFind) := by ring
  have hE_arg : (encFindInput encNat (m₁, n', k', R)).length ≤ 10 * ((M_find + 1) * W_top) := by
    have h1 := length_encProd encNat (encProd encUnary (encProd encUnary Dense.encSystem))
      (m₁, n', k', R)
    have h2 := length_encProd encUnary (encProd encUnary Dense.encSystem) (n', k', R)
    have h3 := length_encProd encUnary Dense.encSystem (k', R)
    dsimp only at h1 h2 h3
    have hm1s : (encNat m₁).length = m₁.size := by rw [Encoding.encNat_apply, Nat.size_eq_bits_len]
    have hn1 : (encUnary n').length = n' := by simp [encUnary_apply]
    have hk1 : (encUnary k').length = k' := by simp [encUnary_apply]
    have hW1 : n + 1 ≤ W_top := by dsimp only [W_top]; omega
    have hM5 : 5 * M_find * (n + 1) ≤ 5 * ((M_find + 1) * W_top) := by
      calc 5 * M_find * (n + 1) = 5 * (M_find * (n + 1)) := by ring
        _ ≤ 5 * ((M_find + 1) * W_top) :=
            Nat.mul_le_mul_left 5 (Nat.mul_le_mul (Nat.le_succ M_find) hW1)
    have hW2 : W_top ≤ (M_find + 1) * W_top := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have hhead : 2 * m₁.size + 2 * n' + 2 * k' + 3 ≤ 5 * W_top := by dsimp only [W_top]; omega
    dsimp only [encFindInput] at h1 ⊢
    omega
  have hEm_term : (encFindInput encNat (m₁, n', k', R)).length * (R.length + 1) ≤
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
    rw [hring]; omega
  exact hfin _ (10 ^ dFind) _ _ _ _ _ _ h10d (by omega)

private theorem computableInO_mosCfgBlks :
    ∃ dChk : ℕ, ComputableInOWithOutput
      (fun x : (ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × Dense.System) =>
        (x.1, chunkBlocks x.1.2.2.1 x.2.1 x.2.2))
      encMOSIn (encProd (encCfg encNat) (encList Dense.encSystem))
      (fun x =>
        let ((_, _, k, _, _), (N_node, rows)) := x
        let E := (encMOSIn x).length
        let Wc := k + N_node.size + rows.length.size + Dense.maxRowWidth rows + 1
        2 ^ (max dChk 2 * (k + 1)) * (E + (rows.length + 1) * Wc ^ dChk))
      (fun x =>
        let ((_, _, k, _, _), (N_node, rows)) := x
        let E := (encMOSIn x).length
        let Wc := k + N_node.size + rows.length.size + Dense.maxRowWidth rows + 1
        2 ^ (max dChk 2 * (k + 1)) * (E + (rows.length + 1) * Wc ^ dChk)) := by
  obtain ⟨dChk, hChk⟩ := computableInO_chunkBlocks
  have hcfg := ComputableInOWithOutput.fst (encCfg encNat) (encProd encNat Dense.encSystem)
  have hnr := ComputableInOWithOutput.snd (encCfg encNat) (encProd encNat Dense.encSystem)
  have hk_cfg := (ComputableInOWithOutput.fst encUnary (encProd encNat encNat)).comp_linear
    ((ComputableInOWithOutput.snd encUnary (encProd encUnary (encProd encNat encNat))).comp_linear
      ((ComputableInOWithOutput.snd encNat
        (encProd encUnary (encProd encUnary (encProd encNat encNat)))).comp_linear hcfg))
  have hblks := hChk.comp (hk_cfg.prod hnr)
  have hpair := hcfg.prod hblks
  refine ⟨dChk, hpair.mono 40 (fun x => ?_) (fun x => ?_)⟩
  all_goals
    rcases x with ⟨⟨m₁, n, k, m₀, M_find⟩, ⟨N_node, rows⟩⟩
    dsimp only [Function.comp_apply, encMOSIn, encCfg]
    set E := (encProd (encProd encNat (encProd encUnary (encProd encUnary (encProd encNat encNat))))
      (encProd encNat Dense.encSystem) ((m₁, n, k, m₀, M_find), N_node, rows)).length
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
    have hrowsL : (Dense.encSystem rows).length ≤ E :=
      (length_snd_le_encProd encNat Dense.encSystem N_node rows).trans
        (length_snd_le_encProd _ _ _ _)
    have hnrL : (encProd encNat Dense.encSystem (N_node, rows)).length ≤ E :=
      length_snd_le_encProd _ _ _ _
    have hkL : (encUnary k).length ≤ E :=
      (length_fst_le_encProd encUnary (encProd encNat encNat) k (m₀, M_find)).trans
        ((length_snd_le_encProd encUnary _ n _).trans
          ((length_snd_le_encProd encNat _ m₁ _).trans (length_fst_le_encProd _ _ _ _)))
    have hInL : (encProd encUnary (encProd encNat Dense.encSystem) (k, N_node, rows)).length ≤
        3 * E + 1 := by
      rw [length_encProd]; dsimp only; omega
    have hE1 : E + 1 ≤ 2 * (E + (rows.length + 1) * Wc ^ dChk) := by omega
    have h2E : 2 ^ (2 * (k + 1)) * ((Dense.encSystem rows).length + 1) ≤ 2 * Q := by
      calc _ ≤ 2 ^ (D0 * (k + 1)) * (E + 1) := Nat.mul_le_mul h2_2 (by omega)
        _ ≤ 2 ^ (D0 * (k + 1)) * (2 * (E + (rows.length + 1) * Wc ^ dChk)) :=
            Nat.mul_le_mul_left _ hE1
        _ = 2 * Q := by dsimp only [Q]; ring
    have h1E : 2 ^ (k + 1) * ((Dense.encSystem rows).length + 1) ≤ 2 * Q :=
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
        (by omega : k + 1 ≤ 2 * (k + 1)))).trans h2E
    have h1W : 2 ^ (k + 1) * (rows.length + 1) * Wc ^ dChk ≤ Q := by
      calc _ = 2 ^ (k + 1) * ((rows.length + 1) * Wc ^ dChk) := by ring
        _ ≤ 2 ^ (D0 * (k + 1)) * ((rows.length + 1) * Wc ^ dChk) :=
            Nat.mul_le_mul_right _ h2_1
        _ ≤ Q := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    have hW_only : (rows.length + 1) * Wc ^ dChk ≤ Q :=
      (Nat.le_mul_of_pos_left _ h2k_pos).trans (by rw [← mul_assoc]; exact h1W)
    have hcfgL : (encProd encNat (encProd encUnary (encProd encUnary (encProd encNat encNat)))
        (m₁, n, k, m₀, M_find)).length ≤ E := length_fst_le_encProd _ _ _ _
    have hblks_L : (encList Dense.encSystem (chunkBlocks k N_node rows)).length ≤ 4 * Q := by
      calc _ ≤ 2 * (2 ^ (k + 1) * ((Dense.encSystem rows).length + 1)) :=
            length_encList_chunkBlocks_le k N_node rows
        _ ≤ 2 * (2 * Q) := Nat.mul_le_mul_left 2 h1E
        _ = 4 * Q := by ring
    have hcomp_s1 : (encProd encUnary (encProd encUnary (encProd encNat encNat))
        (n, k, m₀, M_find)).length ≤ E :=
      (length_snd_le_encProd encNat _ m₁ _).trans hcfgL
    have hcomp_s2 : (encProd encUnary (encProd encNat encNat) (k, m₀, M_find)).length ≤ E :=
      (length_snd_le_encProd encUnary _ n _).trans hcomp_s1
    omega

/-- **End-to-end native multi-tape Turing machine complexity of `mosJuntaTreeNodes`**
[O'Donnell, Theorem 6.36, p. 156][ODonnell2014]. -/
theorem computableInO_mosJuntaTreeNodes :
    ∃ D : ℕ, ComputableInOWithOutput mosJuntaTreeNodes encMOSIn (encList encTreeEntry)
      (mosJuntaTime D) (mosJuntaTime D) := by
  obtain ⟨dChk, hCfgBlks⟩ := computableInO_mosCfgBlks
  obtain ⟨dFind, hFind⟩ := computableInO_mosRelevantFinder
  let T_b : (ℕ × ℕ × ℕ × ℕ × ℕ) × List Dense.System → ℕ := fun x =>
    let (m₁, n, k, _, M_find) := x.1
    let M₂ := (n + 1) ^ mosF2Degree k
    let W := n + k + m₁.size + M_find.size + 1
    let B₁ := m₁ * (n + 1) + (k + 1) * (n + 1) + 1
    20 * 10 ^ dFind *
      ((n + 1) ^ mosDegree k * B₁ ^ dFind +
       M₂ ^ 3 + M₂ ^ 2 * (M_find + n + 1) + M₂ * (M_find + 1) ^ 2 +
       M₂ * (M_find + 1) * W ^ dFind + (M_find + 1) ^ 2 * W)
  have hT_le : ∀ cfg blocks ρ B, B ∈ blocks → ρ.length ≤ cfg.2.2.1 →
      (∀ p ∈ ρ, p.1 < cfg.2.1) →
      (let q := juntaFindArg cfg ρ B
       let (m₁, n, k, rows) := q
       let m := rows.length
       let M₂ := (n + 1) ^ mosF2Degree k
       let W := n + k + m₁.size + m.size + Dense.maxRowWidth rows + 1
       (encFindInput encNat q).length * (m + 1) +
       (n + 1) ^ mosDegree k *
         ((encBranchIn (n, k, rows.take m₁)).length + (k + 1) * (n + 1) + 1) ^ dFind +
       M₂ ^ 3 + M₂ ^ 2 * (m + n + 1) + M₂ * (m + 1) ^ 2 + M₂ * (m + 1) * W ^ dFind) ≤
      T_b (cfg, blocks) := by
    intro cfg blocks ρ B _ _ _
    have h := mosJunta_findArg_bound dFind cfg ρ B
    dsimp only [T_b] at h ⊢
    exact h.trans (Nat.mul_le_mul_right _ (by omega : 10 * 10 ^ dFind ≤ 20 * 10 ^ dFind))
  have hS_le : ∀ cfg blocks ρ B, B ∈ blocks → ρ.length ≤ cfg.2.2.1 →
      (∀ p ∈ ρ, p.1 < cfg.2.1) →
      (let q := juntaFindArg cfg ρ B
       let (m₁, n, k, rows) := q
       let m := rows.length
       let M₂ := (n + 1) ^ mosF2Degree k
       let W := n + k + m₁.size + m.size + Dense.maxRowWidth rows + 1
       (encFindInput encNat q).length +
       (n + 1) ^ mosDegree k *
         ((encBranchIn (n, k, rows.take m₁)).length + (k + 1) * (n + 1) + 1) ^ dFind +
       M₂ ^ 2 + M₂ * (m + 1) + (m + 1) * W ^ dFind + M₂ * W ^ dFind) ≤
      T_b (cfg, blocks) := by
    intro cfg blocks ρ B _ _ _
    have hbase := mosJunta_findArg_bound dFind cfg ρ B
    set q := juntaFindArg cfg ρ B
    rcases q with ⟨m₁, n, k, rows⟩
    dsimp only at hbase ⊢
    set m := rows.length
    set M₂ := (n + 1) ^ mosF2Degree k
    set W := n + k + m₁.size + m.size + Dense.maxRowWidth rows + 1
    have hM₂_pos : 1 ≤ M₂ := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have h1 : (encFindInput encNat (m₁, n, k, rows)).length ≤
        (encFindInput encNat (m₁, n, k, rows)).length * (m + 1) :=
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
    have h2x : (encFindInput encNat (m₁, n, k, rows)).length +
        (n + 1) ^ mosDegree k *
          ((encBranchIn (n, k, rows.take m₁)).length + (k + 1) * (n + 1) + 1) ^ dFind +
        M₂ ^ 2 + M₂ * (m + 1) + (m + 1) * W ^ dFind + M₂ * W ^ dFind ≤
        2 * ((encFindInput encNat (m₁, n, k, rows)).length * (m + 1) +
          (n + 1) ^ mosDegree k *
            ((encBranchIn (n, k, rows.take m₁)).length + (k + 1) * (n + 1) + 1) ^ dFind +
          M₂ ^ 3 + M₂ ^ 2 * (m + n + 1) + M₂ * (m + 1) ^ 2 + M₂ * (m + 1) * W ^ dFind) := by
      omega
    dsimp only [T_b]
    calc _ ≤ 2 * (10 * 10 ^ dFind * _) := h2x.trans (Nat.mul_le_mul_left 2 hbase)
      _ = 20 * 10 ^ dFind * _ := by ring
  obtain ⟨dTree, hTree⟩ := computableInO_juntaTreeNodes hFind mosRelevantFinder_lt hT_le hS_le
  have hfull := hTree.comp hCfgBlks
  obtain ⟨D, hD_eq⟩ : ∃ D, D = max (max dChk dFind) (2 * dTree) + 4 := ⟨_, rfl⟩
  have hD_ge_chk : dChk ≤ D := by omega
  have hD_ge_max : max dChk 2 ≤ D := by omega
  have hD_ge_find : dFind ≤ D := by omega
  have hD_ge_2tree : 2 * dTree ≤ D := by omega
  have hD_ge_tree : dTree ≤ D := by omega
  let C_out := 200 * (20 * 10 ^ dFind + 3 ^ D + 10)
  have hparts : ∀ (m₁ n k m₀ M_find N_node : ℕ) (rows : Dense.System),
      let x := ((m₁, n, k, m₀, M_find), (N_node, rows))
      let E := (encMOSIn x).length
      let blks := chunkBlocks k N_node rows
      let midL := (encProd (encCfg encNat) (encList Dense.encSystem)
        ((m₁, n, k, m₀, M_find), blks)).length
      let tCfg := 2 ^ (max dChk 2 * (k + 1)) *
        (E + (rows.length + 1) *
          (k + N_node.size + rows.length.size + Dense.maxRowWidth rows + 1) ^ dChk)
      let tLeaf := ((blks.length + 1) * (n.size + 1)) ^ dTree
      let tA2 := (blks.length + 1) * (k + 1) * (n.size + 1)
      let tA3 := (maxBlockLen blks + 1) *
        (n + k + m₀.size + M_find.size + (maxBlockLen blks).size +
          maxBlockWidth blks + k * (n.size + 1) + 1) ^ dTree
      let tA4 := T_b ((m₁, n, k, m₀, M_find), blks)
      tCfg + (midL + tLeaf + (blks.length + 1) * (midL + tA2 + tA3 + tA4)) ≤
        C_out * (mosJuntaTime D x + 1) ∧
      tCfg + (midL + tLeaf + tA2 + tA3 + tA4) ≤ C_out * (mosJuntaTime D x + 1) := by
    intro m₁ n k m₀ M_find N_node rows
    dsimp only [mosJuntaTime, encMOSIn, T_b, C_out]
    set E := (encProd (encCfg encNat) (encProd encNat Dense.encSystem)
      ((m₁, n, k, m₀, M_find), N_node, rows)).length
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
    have hnsz_le : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
    have hrowsL : (Dense.encSystem rows).length ≤ E :=
      (length_snd_le_encProd encNat Dense.encSystem N_node rows).trans
        (length_snd_le_encProd (encCfg encNat) (encProd encNat Dense.encSystem) _ _)
    have hcfgL : (encCfg encNat (m₁, n, k, m₀, M_find)).length ≤ E :=
      length_fst_le_encProd (encCfg encNat) (encProd encNat Dense.encSystem) _ _
    have hblks_len : blks.length = 2 ^ (k + 1) - 1 := by simp [blks, chunkBlocks]
    have hblks_len1 : blks.length + 1 ≤ 2 ^ (k + 1) := by
      have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
      rw [hblks_len]; omega
    have hblks_enc : (encList Dense.encSystem blks).length ≤ 2 * (2 ^ (k + 1) * (E + 1)) :=
      (length_encList_chunkBlocks_le k N_node rows).trans
        (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (Nat.add_le_add_right hrowsL 1)))
    have hcfgBlks : (encProd (encCfg encNat) (encList Dense.encSystem)
        ((m₁, n, k, m₀, M_find), blks)).length ≤ 2 * E + 2 * (2 ^ (k + 1) * (E + 1)) + 1 := by
      rw [length_encProd]; dsimp only; omega
    have h2_max : 2 ^ (max dChk 2 * (k + 1)) ≤ 2 ^ (D * (k + 1)) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hD_ge_max)
    have h2_2 : 2 ^ (2 * (k + 1)) ≤ 2 ^ (D * (k + 1)) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega : 2 ≤ D))
    have h2_1 : 2 ^ (k + 1) ≤ 2 ^ (D * (k + 1)) :=
      Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left (k + 1) (by omega : 0 < D))
    have h2_dTree : 2 ^ (dTree * (k + 1)) ≤ 2 ^ (D * (k + 1)) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hD_ge_tree)
    have h2E_Q1 : 2 ^ (2 * (k + 1)) * (E + 1) ≤ 2 * Q1 := by
      have h1 : 2 ^ (2 * (k + 1)) * (E + 1) ≤ 2 ^ (D * (k + 1)) * (E + 1) :=
        Nat.mul_le_mul_right _ h2_2
      have h2 : E + 1 ≤ 2 * (E + (rows.length + 1) * W ^ D) := by
        have : 1 ≤ (rows.length + 1) * W ^ D :=
          Nat.mul_pos (Nat.succ_pos _) (Nat.one_le_pow _ _ hW_pos)
        omega
      calc _ ≤ 2 ^ (D * (k + 1)) * (2 * (E + (rows.length + 1) * W ^ D)) :=
            h1.trans (Nat.mul_le_mul_left _ h2)
        _ = 2 * Q1 := by dsimp only [Q1]; rw [mul_left_comm]
    have h1E_Q1 : 2 ^ (k + 1) * (E + 1) ≤ 2 * Q1 :=
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
        (by omega : k + 1 ≤ 2 * (k + 1)))).trans h2E_Q1
    have htCfg_Q1 : 2 ^ (max dChk 2 * (k + 1)) *
        (E + (rows.length + 1) *
          (k + N_node.size + rows.length.size + Dense.maxRowWidth rows + 1) ^ dChk) ≤ Q1 := by
      have hp : (k + N_node.size + rows.length.size + Dense.maxRowWidth rows + 1) ^ dChk ≤ W ^ D :=
        (Nat.pow_le_pow_left (by dsimp only [W]; omega) dChk).trans
          (Nat.pow_le_pow_right hW_pos hD_ge_chk)
      exact Nat.mul_le_mul h2_max (Nat.add_le_add_left (Nat.mul_le_mul_left _ hp) E)
    have hRevT : ((blks.length + 1) * (n.size + 1)) ^ dTree ≤ Q1 := by
      have hnsz : n.size + 1 ≤ W := by dsimp only [W]; omega
      calc _ ≤ (2 ^ (k + 1) * W) ^ dTree := Nat.pow_le_pow_left (Nat.mul_le_mul hblks_len1 hnsz) _
        _ = 2 ^ (dTree * (k + 1)) * W ^ dTree := by rw [Nat.mul_pow, ← pow_mul, mul_comm (k + 1)]
        _ ≤ 2 ^ (D * (k + 1)) * ((rows.length + 1) * W ^ D) :=
            Nat.mul_le_mul h2_dTree
              ((Nat.pow_le_pow_right hW_pos hD_ge_tree).trans
                (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
        _ ≤ Q1 := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    have hTreeM : (blks.length + 1) * ((blks.length + 1) * (k + 1) * (n.size + 1)) ≤ Q1 := by
      have hnsz : n.size + 1 ≤ W := by dsimp only [W]; omega
      have hk1 : k + 1 ≤ W := by dsimp only [W]; omega
      have hW2 : W * W ≤ W ^ D := by
        rw [← sq]; exact Nat.pow_le_pow_right hW_pos (by omega : 2 ≤ D)
      calc _ ≤ 2 ^ (k + 1) * (2 ^ (k + 1) * W * W) :=
            Nat.mul_le_mul hblks_len1 (Nat.mul_le_mul (Nat.mul_le_mul hblks_len1 hk1) hnsz)
        _ = 2 ^ (2 * (k + 1)) * (W * W) := by rw [two_mul, pow_add]; ring
        _ ≤ 2 ^ (D * (k + 1)) * ((rows.length + 1) * W ^ D) :=
            Nat.mul_le_mul h2_2 (hW2.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
        _ ≤ Q1 := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    have hTreeY : (blks.length + 1) * ((maxBlockLen blks + 1) *
        (n + k + m₀.size + M_find.size + (maxBlockLen blks).size +
          maxBlockWidth blks + k * (n.size + 1) + 1) ^ dTree) ≤ 3 ^ D * Q1 := by
      have hml : maxBlockLen blks ≤ rows.length := maxBlockLen_chunkBlocks_le k N_node rows
      have hmw : maxBlockWidth blks ≤ Dense.maxRowWidth rows :=
        maxBlockWidth_chunkBlocks_le k N_node rows
      have hmsz : (maxBlockLen blks).size ≤ rows.length.size := Nat.size_le_size hml
      have hkn : k * (n.size + 1) ≤ W ^ 2 := by
        have hkW : k ≤ W := by dsimp only [W]; omega
        have hnW : n.size + 1 ≤ W := by dsimp only [W]; omega
        rw [sq]; exact Nat.mul_le_mul hkW hnW
      have hW_sq : W ≤ W ^ 2 := Nat.le_self_pow (by decide) W
      have hbase1 : n + k + m₀.size + M_find.size + (maxBlockLen blks).size +
          maxBlockWidth blks + 1 ≤ 2 * W := by dsimp only [W]; omega
      have hbase : n + k + m₀.size + M_find.size + (maxBlockLen blks).size +
          maxBlockWidth blks + k * (n.size + 1) + 1 ≤ 3 * W ^ 2 := by omega
      have hpow : (n + k + m₀.size + M_find.size + (maxBlockLen blks).size +
          maxBlockWidth blks + k * (n.size + 1) + 1) ^ dTree ≤ 3 ^ D * W ^ D := by
        calc _ ≤ (3 * W ^ 2) ^ dTree := Nat.pow_le_pow_left hbase dTree
          _ = 3 ^ dTree * W ^ (2 * dTree) := by rw [Nat.mul_pow, ← pow_mul]
          _ ≤ 3 ^ D * W ^ D :=
              Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hD_ge_tree)
                (Nat.pow_le_pow_right hW_pos hD_ge_2tree)
      calc _ ≤ 2 ^ (D * (k + 1)) * ((rows.length + 1) * (3 ^ D * W ^ D)) :=
            Nat.mul_le_mul (hblks_len1.trans h2_1)
              (Nat.mul_le_mul (Nat.add_le_add_right hml 1) hpow)
        _ = 3 ^ D * (2 ^ (D * (k + 1)) * ((rows.length + 1) * W ^ D)) := by ring
        _ ≤ 3 ^ D * Q1 := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
    have hTb_le : (blks.length + 1) *
        (20 * 10 ^ dFind *
          ((n + 1) ^ mosDegree k * B₁ ^ dFind +
           M₂ ^ 3 + M₂ ^ 2 * (M_find + n + 1) + M₂ * (M_find + 1) ^ 2 +
           M₂ * (M_find + 1) * (n + k + m₁.size + M_find.size + 1) ^ dFind +
           (M_find + 1) ^ 2 * (n + k + m₁.size + M_find.size + 1))) ≤
        (20 * 10 ^ dFind) * Q2 := by
      have hB1p : B₁ ^ dFind ≤ B₁ ^ D := Nat.pow_le_pow_right hB1_pos hD_ge_find
      have hWp : (n + k + m₁.size + M_find.size + 1) ^ dFind ≤ W ^ D :=
        (Nat.pow_le_pow_left (by dsimp only [W]; omega) dFind).trans
          (Nat.pow_le_pow_right hW_pos hD_ge_find)
      have hW1 : n + k + m₁.size + M_find.size + 1 ≤ W := by dsimp only [W]; omega
      have hinner : (n + 1) ^ mosDegree k * B₁ ^ dFind +
          M₂ ^ 3 + M₂ ^ 2 * (M_find + n + 1) + M₂ * (M_find + 1) ^ 2 +
          M₂ * (M_find + 1) * (n + k + m₁.size + M_find.size + 1) ^ dFind +
          (M_find + 1) ^ 2 * (n + k + m₁.size + M_find.size + 1) ≤
          (n + 1) ^ mosDegree k * B₁ ^ D + M₂ ^ 3 + M₂ ^ 2 * (M_find + n + 1) +
          M₂ * (M_find + 1) ^ 2 + M₂ * (M_find + 1) * W ^ D + (M_find + 1) ^ 2 * W := by
        have h1 := Nat.mul_le_mul_left ((n + 1) ^ mosDegree k) hB1p
        have h2 := Nat.mul_le_mul_left (M₂ * (M_find + 1)) hWp
        have h3 := Nat.mul_le_mul_left ((M_find + 1) ^ 2) hW1
        omega
      calc _ ≤ 2 ^ (k + 1) * (20 * 10 ^ dFind * _) :=
            Nat.mul_le_mul hblks_len1 (Nat.mul_le_mul_left _ hinner)
        _ = (20 * 10 ^ dFind) * Q2 := by dsimp only [Q2]; rw [mul_left_comm]
    have hblks_E : (blks.length + 1) *
        (encProd (encCfg encNat) (encList Dense.encSystem)
          ((m₁, n, k, m₀, M_find), blks)).length ≤ 10 * Q1 := by
      have h1 : (blks.length + 1) * (2 * E + 2 * (2 ^ (k + 1) * (E + 1)) + 1) ≤
          2 ^ (k + 1) * (3 * (E + 1) + 2 * (2 ^ (k + 1) * (E + 1))) :=
        Nat.mul_le_mul hblks_len1 (by omega)
      have h2 : 2 ^ (k + 1) * (3 * (E + 1) + 2 * (2 ^ (k + 1) * (E + 1))) =
          3 * (2 ^ (k + 1) * (E + 1)) + 2 * (2 ^ (2 * (k + 1)) * (E + 1)) := by
        rw [two_mul, pow_add]; ring
      have h3 := Nat.mul_le_mul_left (blks.length + 1) hcfgBlks
      rw [h2] at h1; omega
    have hmidL_Q1 : (encProd (encCfg encNat) (encList Dense.encSystem)
        ((m₁, n, k, m₀, M_find), blks)).length ≤ 10 * Q1 :=
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans hblks_E
    set A1 := (encProd (encCfg encNat) (encList Dense.encSystem)
      ((m₁, n, k, m₀, M_find), blks)).length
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
      have hsum4 (x1 x2 x3 x4 y1 y2 y3 : ℕ) (h1 : x1 ≤ 10 * y1) (h2 : x2 ≤ y1)
          (h3 : x3 ≤ y2) (h4 : x4 ≤ y3) : x1 + x2 + x3 + x4 ≤ 11 * y1 + y2 + y3 := by omega
      exact hsum4 _ _ _ _ _ _ _ hblks_E hTreeM hTreeY hTb_le
    have hA2_Q1 : A2 ≤ Q1 := (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans hTreeM
    have hA3_Q1 : A3 ≤ 3 ^ D * Q1 := (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans hTreeY
    have hA4_Q2 : A4 ≤ (20 * 10 ^ dFind) * Q2 :=
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans hTb_le
    have hcombine (t1 t2 t3 t4 c1 c2 q1 q2 : ℕ)
        (h1 : t1 ≤ q1) (h2 : t2 ≤ 10 * q1) (h3 : t3 ≤ q1) (h4 : t4 ≤ 11 * q1 + c2 * q1 + c1 * q2) :
        t1 + (t2 + t3 + t4) ≤ (200 * (c1 + c2 + 10)) * (q1 + q2 + 1) := by
      have hr : (200 * (c1 + c2 + 10)) * (q1 + q2 + 1) =
          (200 * c1) * q1 + (200 * c2) * q1 + 2000 * q1 +
          (200 * c1) * q2 + (200 * c2) * q2 + 2000 * q2 +
          (200 * c1 + 200 * c2 + 2000) := by ring
      have ha : 23 * q1 ≤ 2000 * q1 := Nat.mul_le_mul_right _ (by decide)
      have hb : c2 * q1 ≤ (200 * c2) * q1 := Nat.mul_le_mul_right _ (by omega)
      have hc : c1 * q2 ≤ (200 * c1) * q2 := Nat.mul_le_mul_right _ (by omega)
      rw [hr]; omega
    have hcombineS (t1 t2 t3 a2 a3 a4 c1 c2 q1 q2 : ℕ)
        (h1 : t1 ≤ q1) (h2 : t2 ≤ 10 * q1) (h3 : t3 ≤ q1)
        (ha2 : a2 ≤ q1) (ha3 : a3 ≤ c2 * q1) (ha4 : a4 ≤ c1 * q2) :
        t1 + (t2 + t3 + a2 + a3 + a4) ≤ (200 * (c1 + c2 + 10)) * (q1 + q2 + 1) := by
      have hr : t1 + (t2 + t3 + a2 + a3 + a4) = t1 + (t2 + t3 + (a2 + a3 + a4)) := by omega
      rw [hr]
      exact hcombine t1 t2 t3 (a2 + a3 + a4) c1 c2 q1 q2 h1 h2 h3 (by omega)
    exact ⟨hcombine _ _ _ _ (20 * 10 ^ dFind) (3 ^ D) Q1 Q2 htCfg_Q1 hmidL_Q1 hRevT hstep_le,
      hcombineS _ _ _ _ _ _ (20 * 10 ^ dFind) (3 ^ D) Q1 Q2 htCfg_Q1 hmidL_Q1 hRevT
        hA2_Q1 hA3_Q1 hA4_Q2⟩
  refine ⟨D, (hfull.of_enc_eq fun _ => rfl).mono C_out (fun x => ?_) (fun x => ?_)⟩
  · rcases x with ⟨⟨m₁, n, k, m₀, M_find⟩, ⟨N_node, rows⟩⟩
    exact (hparts m₁ n k m₀ M_find N_node rows).1
  · rcases x with ⟨⟨m₁, n, k, m₀, M_find⟩, ⟨N_node, rows⟩⟩
    exact (hparts m₁ n k m₀ M_find N_node rows).2

/-! ### Section 2: Canonical sample sizes and `n ^ ((3/4) * k) * poly(n, log (1/δ))` bound -/

/-- Canonical constant-test sample size per node for Theorem 6.36. -/
noncomputable def mosM₀ (k : ℕ) (δ : ℝ) : ℕ :=
  Nat.ceil ((2 : ℝ) ^ k * Real.log (6 * (2 : ℝ) ^ (k + 1) / δ)) + 1

/-- Canonical Branch-1 (Fourier) sample size per node for Theorem 6.36. -/
noncomputable def mosM₁ (n k : ℕ) (δ : ℝ) : ℕ :=
  Nat.ceil (2 * (4 : ℝ) ^ k *
    ((mosDegree k : ℝ) * Real.log (n + 1 : ℝ) + Real.log (12 * (2 : ℝ) ^ (k + 1) / δ))) + 1

/-- Canonical Branch-2 (`𝔽₂`-polynomial) sample size per node for Theorem 6.36. -/
noncomputable def mosM₂ (n k : ℕ) (δ : ℝ) : ℕ :=
  Nat.ceil (2 * (2 : ℝ) ^ mosF2Degree k *
    ((n : ℝ) ^ mosF2Degree k + Real.log (6 * (2 : ℝ) ^ (k + 1) / δ))) + 1

/-- Canonical per-node block sample size for Theorem 6.36. -/
noncomputable def mosNNode (n k : ℕ) (δ : ℝ) : ℕ :=
  max (2 * 2 ^ k * (mosM₀ k δ + (mosM₁ n k δ + mosM₂ n k δ)))
    (Nat.ceil (2 * (4 : ℝ) ^ k * Real.log (3 * (2 : ℝ) ^ (k + 1) / δ))) + 1

/-- **Theorem 6.36 exact learning guarantee at canonical sample sizes**
[O'Donnell, Theorem 6.36, p. 156][ODonnell2014]. -/
theorem mosJuntaLearner_canonical_learns (n k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Learns (mosJuntaLearner n k (mosM₀ k δ) (mosM₁ n k δ) (mosM₂ n k δ) (mosNNode n k δ))
      (juntaClass n k) 0 δ := by
  refine mosJuntaLearner_learns hδ (by unfold mosM₀; omega) ?_ (by unfold mosM₁; omega) ?_ ?_
    (by unfold mosNNode; omega) ?_ ?_
  · unfold mosM₀
    have h := Nat.le_ceil ((2 : ℝ) ^ k * Real.log (6 * (2 : ℝ) ^ (k + 1) / δ))
    push_cast at h ⊢; linarith
  · unfold mosM₁
    have h := Nat.le_ceil (2 * (4 : ℝ) ^ k *
      ((mosDegree k : ℝ) * Real.log (n + 1 : ℝ) + Real.log (12 * (2 : ℝ) ^ (k + 1) / δ)))
    push_cast at h ⊢; linarith
  · unfold mosM₂
    have h := Nat.le_ceil (2 * (2 : ℝ) ^ mosF2Degree k *
      ((n : ℝ) ^ mosF2Degree k + Real.log (6 * (2 : ℝ) ^ (k + 1) / δ)))
    push_cast at h ⊢; linarith
  · exact (le_max_left _ _).trans (Nat.le_succ _)
  · unfold mosNNode
    have h1 := Nat.le_ceil (2 * (4 : ℝ) ^ k * Real.log (3 * (2 : ℝ) ^ (k + 1) / δ))
    have h2 : (Nat.ceil (2 * (4 : ℝ) ^ k * Real.log (3 * (2 : ℝ) ^ (k + 1) / δ)) : ℝ) ≤
        ((max (2 * 2 ^ k * (mosM₀ k δ + (mosM₁ n k δ + mosM₂ n k δ)))
          (Nat.ceil (2 * (4 : ℝ) ^ k * Real.log (3 * (2 : ℝ) ^ (k + 1) / δ))) : ℕ) : ℝ) := by
      exact_mod_cast le_max_right _ _
    push_cast at h1 h2 ⊢; linarith

private theorem nat_ceil_add_one_le {x B : ℝ} (hx : x ≤ B) (hB : 0 ≤ B) :
    ((Nat.ceil x + 1 : ℕ) : ℝ) ≤ B + 2 := by
  have h1 : (Nat.ceil x : ℝ) ≤ B + 1 := by
    by_cases h0 : x ≤ 0
    · rw [Nat.ceil_eq_zero.mpr h0]; simp; linarith
    · push Not at h0
      have := Nat.ceil_lt_add_one h0.le
      linarith
  push_cast; linarith

private theorem log_mul_two_pow_div_le {a : ℝ} (ha : 1 ≤ a) (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Real.log (a * (2 : ℝ) ^ (k + 1) / δ) ≤ a + (k + 1 : ℝ) + Real.log (1 / δ) := by
  have hpos1 : (0 : ℝ) < a * (2 : ℝ) ^ (k + 1) := by positivity
  rw [show a * (2 : ℝ) ^ (k + 1) / δ = a * (2 : ℝ) ^ (k + 1) * (1 / δ) by ring]
  rw [Real.log_mul hpos1.ne' (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow]
  have hlog_a : Real.log a ≤ a := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hlog_2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have hmul : ((k + 1 : ℕ) : ℝ) * Real.log 2 ≤ ((k + 1 : ℕ) : ℝ) * 1 :=
    mul_le_mul_of_nonneg_left hlog_2 (Nat.cast_nonneg _)
  push_cast at hmul ⊢
  linarith

private theorem nat_size_le_two_mul {m : ℕ} {A : ℝ} {e : ℕ} (hA : 2 ≤ A)
    (hm : (m : ℝ) ≤ A ^ e) : (m.size : ℝ) ≤ 2 * (e : ℝ) * A + 1 := by
  have hlt : m < 2 ^ (e * Nat.ceil A + 1) := by
    have hA2 : A ≤ (2 : ℝ) ^ Nat.ceil A := by
      have h1 : A ≤ (Nat.ceil A : ℝ) := Nat.le_ceil A
      have h2 : (Nat.ceil A : ℝ) ≤ (2 : ℝ) ^ Nat.ceil A := by
        exact_mod_cast (Nat.lt_two_pow_self (n := Nat.ceil A)).le
      linarith
    have hpow : A ^ e ≤ (2 : ℝ) ^ (e * Nat.ceil A) := by
      calc A ^ e ≤ ((2 : ℝ) ^ Nat.ceil A) ^ e := pow_le_pow_left₀ (by linarith) hA2 e
        _ = (2 : ℝ) ^ (e * Nat.ceil A) := by rw [← pow_mul, mul_comm]
    have hltR : (m : ℝ) < (2 : ℝ) ^ (e * Nat.ceil A + 1) := by
      have h1 : (2 : ℝ) ^ (e * Nat.ceil A) < (2 : ℝ) ^ (e * Nat.ceil A + 1) := by
        rw [pow_succ]; linarith [show (0 : ℝ) < (2 : ℝ) ^ (e * Nat.ceil A) by positivity]
      linarith
    exact_mod_cast hltR
  have hsz : m.size ≤ e * Nat.ceil A + 1 := Nat.size_le.mpr hlt
  have hceil : (Nat.ceil A : ℝ) ≤ 2 * A := by
    have := (Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ A)).le
    linarith
  have hszR : (m.size : ℝ) ≤ (e : ℝ) * (Nat.ceil A : ℝ) + 1 := by exact_mod_cast hsz
  have h1 : (e : ℝ) * (Nat.ceil A : ℝ) ≤ (e : ℝ) * (2 * A) :=
    mul_le_mul_of_nonneg_left hceil (Nat.cast_nonneg _)
  linarith

private theorem mos_sample_bounds {c n k : ℕ} {δ : ℝ}
    (hc : 1 ≤ c) (hn : 1 ≤ n) (hk_log : 2 ^ k ≤ n ^ c) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    let L : ℝ := (n : ℝ) + Real.log (1 / δ) + 1
    let Q : ℝ := (n : ℝ) ^ mosF2Degree k
    (mosM₀ k δ : ℝ) ≤ 20 * L ^ (2 * c + 1) ∧
    (mosM₁ n k δ : ℝ) ≤ 50 * L ^ (3 * c + 2) ∧
    (mosM₂ n k δ : ℝ) ≤ 40 * Q * L ^ (2 * c + 1) ∧
    ((mosM₁ n k δ + mosM₂ n k δ : ℕ) : ℝ) + 1 ≤ 100 * Q * L ^ (3 * c + 2) ∧
    (mosNNode n k δ : ℝ) ≤ 300 * Q * L ^ (4 * c + 2) := by
  intro L Q
  have hlog_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ).mpr hδ1)
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hL_ge2 : (2 : ℝ) ≤ L := by dsimp only [L]; linarith
  have hL_pos : (0 : ℝ) < L := by linarith
  have hn_le_L : (n : ℝ) ≤ L := by dsimp only [L]; linarith
  have h1_le_L : (1 : ℝ) ≤ L := by linarith
  have h2k_le_nc : (2 : ℝ) ^ k ≤ (n : ℝ) ^ c := by exact_mod_cast hk_log
  have h2k_le_L : (2 : ℝ) ^ k ≤ L ^ c :=
    h2k_le_nc.trans (pow_le_pow_left₀ (by linarith) hn_le_L c)
  have hk_le_L : (k : ℝ) ≤ L ^ c :=
    (by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le : (k : ℝ) ≤ (2 : ℝ) ^ k).trans h2k_le_L
  have h4k_le : (4 : ℝ) ^ k ≤ L ^ (2 * c) := by
    have h4 : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h4, mul_comm 2 c, pow_mul]
    exact pow_le_pow_left₀ (by positivity) h2k_le_L 2
  have hQ_ge1 : (1 : ℝ) ≤ Q := one_le_pow₀ hnR
  have hm₀_le : (mosM₀ k δ : ℝ) ≤ 20 * L ^ (2 * c + 1) := by
    unfold mosM₀
    have hlog := log_mul_two_pow_div_le (a := 6) (by norm_num) k hδ
    have harg : (2 : ℝ) ^ k * Real.log (6 * (2 : ℝ) ^ (k + 1) / δ) ≤ 10 * L ^ (2 * c + 1) := by
      have h1 : Real.log (6 * (2 : ℝ) ^ (k + 1) / δ) ≤ 10 * L ^ (c + 1) := by
        have hL1 : (1 : ℝ) ≤ L ^ c := one_le_pow₀ h1_le_L
        have hL2 : L ≤ L ^ (c + 1) := by
          rw [pow_succ]; exact le_mul_of_one_le_left hL_pos.le hL1
        have hLc : L ^ c ≤ L ^ (c + 1) := pow_le_pow_right₀ h1_le_L (Nat.le_succ c)
        dsimp only [L] at hlog hL2 ⊢; linarith
      calc _ ≤ L ^ c * (10 * L ^ (c + 1)) := by
            by_cases hnn : 0 ≤ Real.log (6 * (2 : ℝ) ^ (k + 1) / δ)
            · exact mul_le_mul h2k_le_L h1 hnn (by positivity)
            · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge hnn)).trans
                (by positivity)
        _ = 10 * (L ^ c * L ^ (c + 1)) := by ring
        _ = 10 * L ^ (2 * c + 1) := by rw [← pow_add, show c + (c + 1) = 2 * c + 1 by omega]
    have h2 := nat_ceil_add_one_le harg (by positivity)
    have hL2 : (1 : ℝ) ≤ L ^ (2 * c + 1) := one_le_pow₀ h1_le_L
    linarith
  have hm₁_le : (mosM₁ n k δ : ℝ) ≤ 50 * L ^ (3 * c + 2) := by
    unfold mosM₁
    have hlog := log_mul_two_pow_div_le (a := 12) (by norm_num) k hδ
    have hlogn : Real.log (n + 1 : ℝ) ≤ L :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by dsimp only [L]; linarith)
    have hdeg_le : (mosDegree k : ℝ) ≤ L ^ c :=
      (Nat.cast_le.mpr (Nat.sub_le _ _)).trans hk_le_L
    have hinner : (mosDegree k : ℝ) * Real.log (n + 1 : ℝ) +
        Real.log (12 * (2 : ℝ) ^ (k + 1) / δ) ≤ 20 * L ^ (c + 2) := by
      have h1 : (mosDegree k : ℝ) * Real.log (n + 1 : ℝ) ≤ L ^ c * L :=
        mul_le_mul hdeg_le hlogn (Real.log_nonneg (by linarith)) (by positivity)
      have h2 : L ^ c * L ≤ L ^ (c + 2) := by
        rw [← pow_succ]; exact pow_le_pow_right₀ h1_le_L (by omega)
      have h3 : L ^ c ≤ L ^ (c + 2) := pow_le_pow_right₀ h1_le_L (by omega)
      have h4 : L ≤ L ^ (c + 2) := le_self_pow₀ h1_le_L (by omega)
      have h5 : (1 : ℝ) ≤ L ^ (c + 2) := one_le_pow₀ h1_le_L
      dsimp only [L] at hlog h4 ⊢; linarith
    have harg : 2 * (4 : ℝ) ^ k *
        ((mosDegree k : ℝ) * Real.log (n + 1 : ℝ) + Real.log (12 * (2 : ℝ) ^ (k + 1) / δ)) ≤
        40 * L ^ (3 * c + 2) := by
      calc _ ≤ 2 * L ^ (2 * c) * (20 * L ^ (c + 2)) := by
            by_cases hnn : 0 ≤ (mosDegree k : ℝ) * Real.log (n + 1 : ℝ) +
                Real.log (12 * (2 : ℝ) ^ (k + 1) / δ)
            · exact mul_le_mul (mul_le_mul_of_nonneg_left h4k_le (by norm_num)) hinner hnn
                (by positivity)
            · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge hnn)).trans
                (by positivity)
        _ = 40 * (L ^ (2 * c) * L ^ (c + 2)) := by ring
        _ = 40 * L ^ (3 * c + 2) := by
            rw [← pow_add, show 2 * c + (c + 2) = 3 * c + 2 by omega]
    have h2 := nat_ceil_add_one_le harg (by positivity)
    have hL3 : (1 : ℝ) ≤ L ^ (3 * c + 2) := one_le_pow₀ h1_le_L
    linarith
  have hm₂_le : (mosM₂ n k δ : ℝ) ≤ 40 * Q * L ^ (2 * c + 1) := by
    unfold mosM₂
    have hlog := log_mul_two_pow_div_le (a := 6) (by norm_num) k hδ
    have h2f : (2 : ℝ) ^ mosF2Degree k ≤ L ^ c :=
      (pow_le_pow_right₀ (by norm_num) (Nat.div_le_self _ _)).trans h2k_le_L
    have hinner : Q + Real.log (6 * (2 : ℝ) ^ (k + 1) / δ) ≤ 15 * Q * L ^ (c + 1) := by
      have h1 : Real.log (6 * (2 : ℝ) ^ (k + 1) / δ) ≤ 10 * L ^ (c + 1) := by
        have hLc : L ^ c ≤ L ^ (c + 1) := pow_le_pow_right₀ h1_le_L (Nat.le_succ c)
        have hL1 : L ≤ L ^ (c + 1) := le_self_pow₀ h1_le_L (by omega)
        have h1L : (1 : ℝ) ≤ L ^ (c + 1) := one_le_pow₀ h1_le_L
        dsimp only [L] at hlog hL1 ⊢; linarith
      have hQ1 : Q ≤ Q * L ^ (c + 1) := le_mul_of_one_le_right (by positivity) (one_le_pow₀ h1_le_L)
      have h10 : 10 * L ^ (c + 1) ≤ 10 * (Q * L ^ (c + 1)) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hQ_ge1) (by norm_num)
      linarith
    have harg : 2 * (2 : ℝ) ^ mosF2Degree k * (Q + Real.log (6 * (2 : ℝ) ^ (k + 1) / δ)) ≤
        30 * Q * L ^ (2 * c + 1) := by
      calc _ ≤ 2 * L ^ c * (15 * Q * L ^ (c + 1)) := by
            by_cases hnn : 0 ≤ Q + Real.log (6 * (2 : ℝ) ^ (k + 1) / δ)
            · exact mul_le_mul (mul_le_mul_of_nonneg_left h2f (by norm_num)) hinner hnn
                (by positivity)
            · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge hnn)).trans
                (by positivity)
        _ = 30 * Q * (L ^ c * L ^ (c + 1)) := by ring
        _ = 30 * Q * L ^ (2 * c + 1) := by rw [← pow_add, show c + (c + 1) = 2 * c + 1 by omega]
    have h2 := nat_ceil_add_one_le harg (by positivity)
    have h1 : (1 : ℝ) ≤ Q * L ^ (2 * c + 1) :=
      one_le_mul_of_one_le_of_one_le hQ_ge1 (one_le_pow₀ h1_le_L)
    linarith
  set Mf := mosM₁ n k δ + mosM₂ n k δ
  have hMf_le : (Mf : ℝ) + 1 ≤ 100 * Q * L ^ (3 * c + 2) := by
    have h1 : L ^ (2 * c + 1) ≤ L ^ (3 * c + 2) := pow_le_pow_right₀ h1_le_L (by omega)
    have h2 : (mosM₁ n k δ : ℝ) ≤ 50 * Q * L ^ (3 * c + 2) :=
      hm₁_le.trans (by
        have := le_mul_of_one_le_left (by positivity : (0 : ℝ) ≤ L ^ (3 * c + 2)) hQ_ge1
        linarith)
    have h3 : (mosM₂ n k δ : ℝ) ≤ 40 * Q * L ^ (3 * c + 2) :=
      hm₂_le.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
    have h4 : (1 : ℝ) ≤ Q * L ^ (3 * c + 2) :=
      one_le_mul_of_one_le_of_one_le hQ_ge1 (one_le_pow₀ h1_le_L)
    have hMf_cast : (Mf : ℝ) = (mosM₁ n k δ : ℝ) + (mosM₂ n k δ : ℝ) := by simp [Mf]
    linarith
  have hNnode_le : (mosNNode n k δ : ℝ) ≤ 300 * Q * L ^ (4 * c + 2) := by
    unfold mosNNode
    have hA : ((2 * 2 ^ k * (mosM₀ k δ + Mf) : ℕ) : ℝ) ≤ 300 * Q * L ^ (4 * c + 2) - 1 := by
      have h1 : (mosM₀ k δ : ℝ) ≤ 20 * Q * L ^ (3 * c + 2) := by
        have hL1 : L ^ (2 * c + 1) ≤ L ^ (3 * c + 2) := pow_le_pow_right₀ h1_le_L (by omega)
        have hQ1 : L ^ (3 * c + 2) ≤ Q * L ^ (3 * c + 2) :=
          le_mul_of_one_le_left (by positivity) hQ_ge1
        linarith
      have hsum : (mosM₀ k δ : ℝ) + (Mf : ℝ) ≤ 120 * Q * L ^ (3 * c + 2) := by linarith
      have hmul : (2 : ℝ) * (2 : ℝ) ^ k * ((mosM₀ k δ : ℝ) + (Mf : ℝ)) ≤
          240 * Q * L ^ (4 * c + 2) := by
        calc _ ≤ 2 * L ^ c * (120 * Q * L ^ (3 * c + 2)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left h2k_le_L (by norm_num)) hsum (by positivity)
                (by positivity)
          _ = 240 * Q * (L ^ c * L ^ (3 * c + 2)) := by ring
          _ = 240 * Q * L ^ (4 * c + 2) := by
              rw [← pow_add, show c + (3 * c + 2) = 4 * c + 2 by omega]
      have h1Q : (1 : ℝ) ≤ Q * L ^ (4 * c + 2) :=
        one_le_mul_of_one_le_of_one_le hQ_ge1 (one_le_pow₀ h1_le_L)
      push_cast; linarith
    have hB : ((Nat.ceil (2 * (4 : ℝ) ^ k * Real.log (3 * (2 : ℝ) ^ (k + 1) / δ)) : ℕ) : ℝ) ≤
        300 * Q * L ^ (4 * c + 2) - 1 := by
      have hlog := log_mul_two_pow_div_le (a := 3) (by norm_num) k hδ
      have h1 : Real.log (3 * (2 : ℝ) ^ (k + 1) / δ) ≤ 10 * L ^ (c + 1) := by
        have hLc : L ^ c ≤ L ^ (c + 1) := pow_le_pow_right₀ h1_le_L (Nat.le_succ c)
        have hL1 : L ≤ L ^ (c + 1) := le_self_pow₀ h1_le_L (by omega)
        have h1L : (1 : ℝ) ≤ L ^ (c + 1) := one_le_pow₀ h1_le_L
        dsimp only [L] at hlog hL1 ⊢; linarith
      have harg : 2 * (4 : ℝ) ^ k * Real.log (3 * (2 : ℝ) ^ (k + 1) / δ) ≤
          20 * L ^ (3 * c + 1) := by
        calc _ ≤ 2 * L ^ (2 * c) * (10 * L ^ (c + 1)) := by
              by_cases hnn : 0 ≤ Real.log (3 * (2 : ℝ) ^ (k + 1) / δ)
              · exact mul_le_mul (mul_le_mul_of_nonneg_left h4k_le (by norm_num)) h1 hnn
                  (by positivity)
              · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge hnn)).trans
                  (by positivity)
          _ = 20 * (L ^ (2 * c) * L ^ (c + 1)) := by ring
          _ = 20 * L ^ (3 * c + 1) := by
              rw [← pow_add, show 2 * c + (c + 1) = 3 * c + 1 by omega]
      have hceil := nat_ceil_add_one_le harg (by positivity)
      have hL1 : L ^ (3 * c + 1) ≤ Q * L ^ (4 * c + 2) :=
        (pow_le_pow_right₀ h1_le_L (by omega)).trans
          (le_mul_of_one_le_left (by positivity) hQ_ge1)
      have h1Q : (1 : ℝ) ≤ Q * L ^ (4 * c + 2) :=
        one_le_mul_of_one_le_of_one_le hQ_ge1 (one_le_pow₀ h1_le_L)
      push_cast at hceil; linarith
    have hmax : (max (2 * 2 ^ k * (mosM₀ k δ + Mf))
        (Nat.ceil (2 * (4 : ℝ) ^ k * Real.log (3 * (2 : ℝ) ^ (k + 1) / δ))) : ℝ) ≤
        300 * Q * L ^ (4 * c + 2) - 1 := by
      exact max_le (by exact_mod_cast hA) (by exact_mod_cast hB)
    push_cast [Mf] at hmax ⊢
    linarith
  exact ⟨hm₀_le, hm₁_le, hm₂_le, hMf_le, hNnode_le⟩

private theorem mos_size_enc_bounds {c n k : ℕ} {δ : ℝ}
    (hc : 1 ≤ c) (hn : 1 ≤ n) (hk_log : 2 ^ k ≤ n ^ c) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (e : PACLearning.LabeledSample (BitString n) Bool
      ((2 ^ (k + 1) - 1) * mosNNode n k δ)) :
    let L : ℝ := (n : ℝ) + Real.log (1 / δ) + 1
    let Q : ℝ := (n : ℝ) ^ mosF2Degree k
    let Mf := mosM₁ n k δ + mosM₂ n k δ
    let rows := (sampleSystem e).rows
    let W := n + k + (mosM₀ k δ).size + (mosM₁ n k δ).size + Mf.size +
      (mosNNode n k δ).size + rows.length.size + Dense.maxRowWidth rows + 1
    let B₁ := mosM₁ n k δ * (n + 1) + (k + 1) * (n + 1) + 1
    (rows.length : ℝ) + 1 ≤ 700 * Q * L ^ (5 * c + 2) ∧
    (W : ℝ) ≤ (4 * c + 20 : ℝ) * 10 * L ^ (c + 1) ∧
    (B₁ : ℝ) ≤ 120 * L ^ (3 * c + 3) ∧
    ((encMOSIn ((mosM₁ n k δ, n, k, mosM₀ k δ, Mf),
      (mosNNode n k δ, rows))).length : ℝ) ≤ 10000 * Q * L ^ (5 * c + 3) + 100 * (W : ℝ) := by
  intro L Q Mf rows W B₁
  obtain ⟨hm₀_le, hm₁_le, _, hMf_le, hNnode_le⟩ := mos_sample_bounds hc hn hk_log hδ hδ1
  have hlog_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ).mpr hδ1)
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hL_ge2 : (2 : ℝ) ≤ L := by dsimp only [L]; linarith
  have hL_pos : (0 : ℝ) < L := by linarith
  have hn_le_L : (n : ℝ) ≤ L := by dsimp only [L]; linarith
  have h1_le_L : (1 : ℝ) ≤ L := by linarith
  have h2k_le_L : (2 : ℝ) ^ k ≤ L ^ c :=
    (by exact_mod_cast hk_log : (2 : ℝ) ^ k ≤ (n : ℝ) ^ c).trans
      (pow_le_pow_left₀ (by linarith) hn_le_L c)
  have hk_le_L : (k : ℝ) ≤ L ^ c :=
    (by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le : (k : ℝ) ≤ (2 : ℝ) ^ k).trans h2k_le_L
  have h2k1_le : (2 : ℝ) ^ (k + 1) ≤ 2 * L ^ c := by rw [pow_succ]; linarith
  have hQ_ge1 : (1 : ℝ) ≤ Q := one_le_pow₀ hnR
  have hrows_len_eq : rows.length = (2 ^ (k + 1) - 1) * mosNNode n k δ := by
    simp [rows, sampleSystem]
  have hrows_W : Dense.maxRowWidth rows ≤ n := by
    refine maxRowWidth_le_of_forall fun r hr => ?_
    simp only [rows, sampleSystem, List.mem_ofFn] at hr
    obtain ⟨j, rfl⟩ := hr
    simp
  have hrows_len_le : (rows.length : ℝ) + 1 ≤ 700 * Q * L ^ (5 * c + 2) := by
    have h1 : (rows.length : ℝ) ≤ (2 : ℝ) ^ (k + 1) * (mosNNode n k δ : ℝ) := by
      rw [hrows_len_eq]
      exact_mod_cast Nat.mul_le_mul_right (mosNNode n k δ) (Nat.sub_le _ _)
    have h2 : (2 : ℝ) ^ (k + 1) * (mosNNode n k δ : ℝ) ≤ 600 * Q * L ^ (5 * c + 2) := by
      calc _ ≤ (2 * L ^ c) * (300 * Q * L ^ (4 * c + 2)) :=
            mul_le_mul h2k1_le hNnode_le (by positivity) (by positivity)
        _ = 600 * Q * (L ^ c * L ^ (4 * c + 2)) := by ring
        _ = 600 * Q * L ^ (5 * c + 2) := by
            rw [← pow_add, show c + (4 * c + 2) = 5 * c + 2 by omega]
    have h1Q : (1 : ℝ) ≤ Q * L ^ (5 * c + 2) :=
      one_le_mul_of_one_le_of_one_le hQ_ge1 (one_le_pow₀ h1_le_L)
    linarith
  have hQ_pow : Q ≤ L ^ k :=
    (pow_le_pow_left₀ (by linarith) hn_le_L _).trans
      (pow_le_pow_right₀ h1_le_L (Nat.div_le_self _ _))
  have h10L : (700 : ℝ) ≤ L ^ 10 :=
    (by norm_num : (700 : ℝ) ≤ (2 : ℝ) ^ 10).trans (pow_le_pow_left₀ (by norm_num) hL_ge2 10)
  have hrows_pow : (rows.length : ℝ) ≤ L ^ (k + 5 * c + 12) := by
    calc (rows.length : ℝ) ≤ 700 * Q * L ^ (5 * c + 2) := by linarith
      _ ≤ L ^ 10 * L ^ k * L ^ (5 * c + 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul h10L hQ_pow (by positivity) (by positivity))
            (by positivity)
      _ = L ^ (k + 5 * c + 12) := by rw [← pow_add, ← pow_add]; congr 1; omega
  have hN_pow : (mosNNode n k δ : ℝ) ≤ L ^ (k + 4 * c + 12) := by
    calc (mosNNode n k δ : ℝ) ≤ 300 * Q * L ^ (4 * c + 2) := hNnode_le
      _ ≤ L ^ 10 * L ^ k * L ^ (4 * c + 2) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (by linarith) hQ_pow (by positivity) (by positivity)) (by positivity)
      _ = L ^ (k + 4 * c + 12) := by rw [← pow_add, ← pow_add]; congr 1; omega
  have hMf_pow : (Mf : ℝ) ≤ L ^ (k + 3 * c + 12) := by
    calc (Mf : ℝ) ≤ 100 * Q * L ^ (3 * c + 2) := by linarith
      _ ≤ L ^ 10 * L ^ k * L ^ (3 * c + 2) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (by linarith) hQ_pow (by positivity) (by positivity)) (by positivity)
      _ = L ^ (k + 3 * c + 12) := by rw [← pow_add, ← pow_add]; congr 1; omega
  have hm₀_pow : (mosM₀ k δ : ℝ) ≤ L ^ (2 * c + 11) := by
    calc (mosM₀ k δ : ℝ) ≤ 20 * L ^ (2 * c + 1) := hm₀_le
      _ ≤ L ^ 10 * L ^ (2 * c + 1) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = L ^ (2 * c + 11) := by rw [← pow_add]; congr 1; omega
  have hm₁_pow : (mosM₁ n k δ : ℝ) ≤ L ^ (3 * c + 12) := by
    calc (mosM₁ n k δ : ℝ) ≤ 50 * L ^ (3 * c + 2) := hm₁_le
      _ ≤ L ^ 10 * L ^ (3 * c + 2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = L ^ (3 * c + 12) := by rw [← pow_add]; congr 1; omega
  have hsz_rows := nat_size_le_two_mul hL_ge2 hrows_pow
  have hsz_N := nat_size_le_two_mul hL_ge2 hN_pow
  have hsz_Mf := nat_size_le_two_mul hL_ge2 hMf_pow
  have hsz_m₀ := nat_size_le_two_mul hL_ge2 hm₀_pow
  have hsz_m₁ := nat_size_le_two_mul hL_ge2 hm₁_pow
  have hW_le : (W : ℝ) ≤ (4 * c + 20 : ℝ) * 10 * L ^ (c + 1) := by
    have hW_cast : (W : ℝ) = (n : ℝ) + (k : ℝ) + ((mosM₀ k δ).size : ℝ) +
        ((mosM₁ n k δ).size : ℝ) + (Mf.size : ℝ) + ((mosNNode n k δ).size : ℝ) +
        (rows.length.size : ℝ) + (Dense.maxRowWidth rows : ℝ) + 1 := by simp [W]
    have hrW : (Dense.maxRowWidth rows : ℝ) ≤ L := (Nat.cast_le.mpr hrows_W).trans hn_le_L
    have hkL : (k : ℝ) * L ≤ L ^ (c + 1) := by
      rw [pow_succ]; exact mul_le_mul_of_nonneg_right hk_le_L hL_pos.le
    have hL_le : L ≤ L ^ (c + 1) := le_self_pow₀ h1_le_L (by omega)
    have h1_le : (1 : ℝ) ≤ L ^ (c + 1) := one_le_pow₀ h1_le_L
    have hLc_le : L ^ c ≤ L ^ (c + 1) := pow_le_pow_right₀ h1_le_L (Nat.le_succ c)
    have hc1 : (c : ℝ) * L ≤ (c : ℝ) * L ^ (c + 1) :=
      mul_le_mul_of_nonneg_left hL_le (Nat.cast_nonneg _)
    have hcL_nn : (0 : ℝ) ≤ (c : ℝ) * L ^ (c + 1) := by positivity
    push_cast at hsz_rows hsz_N hsz_Mf hsz_m₀ hsz_m₁
    have hr1 : (rows.length.size : ℝ) ≤ 2 * ((k : ℝ) * L) + 10 * ((c : ℝ) * L) + 24 * L + 1 := by
      linarith
    have hr2 : ((mosNNode n k δ).size : ℝ) ≤
        2 * ((k : ℝ) * L) + 8 * ((c : ℝ) * L) + 24 * L + 1 := by linarith
    have hr3 : (Mf.size : ℝ) ≤ 2 * ((k : ℝ) * L) + 6 * ((c : ℝ) * L) + 24 * L + 1 := by linarith
    have hr4 : ((mosM₀ k δ).size : ℝ) ≤ 4 * ((c : ℝ) * L) + 22 * L + 1 := by linarith
    have hr5 : ((mosM₁ n k δ).size : ℝ) ≤ 6 * ((c : ℝ) * L) + 24 * L + 1 := by linarith
    have hRHS_eq : (4 * (c : ℝ) + 20) * 10 * L ^ (c + 1) =
        40 * ((c : ℝ) * L ^ (c + 1)) + 200 * L ^ (c + 1) := by ring
    rw [hW_cast, hRHS_eq]
    linarith
  have hB1_le : (B₁ : ℝ) ≤ 120 * L ^ (3 * c + 3) := by
    have hn1 : (n : ℝ) + 1 ≤ 2 * L := by linarith
    have h1 : (mosM₁ n k δ : ℝ) * ((n : ℝ) + 1) ≤ 100 * L ^ (3 * c + 3) := by
      calc _ ≤ (50 * L ^ (3 * c + 2)) * (2 * L) :=
            mul_le_mul hm₁_le hn1 (by positivity) (by positivity)
        _ = 100 * L ^ (3 * c + 3) := by rw [pow_succ]; ring
    have h2 : ((k : ℝ) + 1) * ((n : ℝ) + 1) ≤ 4 * L ^ (c + 1) := by
      have hk1 : (k : ℝ) + 1 ≤ 2 * L ^ c := by
        have : (1 : ℝ) ≤ L ^ c := one_le_pow₀ h1_le_L; linarith
      calc _ ≤ (2 * L ^ c) * (2 * L) := mul_le_mul hk1 hn1 (by positivity) (by positivity)
        _ = 4 * L ^ (c + 1) := by rw [pow_succ]; ring
    have hL1 : L ^ (c + 1) ≤ L ^ (3 * c + 3) := pow_le_pow_right₀ h1_le_L (by omega)
    have h1L : (1 : ℝ) ≤ L ^ (3 * c + 3) := one_le_pow₀ h1_le_L
    have hB1_cast : (B₁ : ℝ) = (mosM₁ n k δ : ℝ) * ((n : ℝ) + 1) +
        ((k : ℝ) + 1) * ((n : ℝ) + 1) + 1 := by simp [B₁]
    rw [hB1_cast]; linarith
  have hEnc_le : ((encMOSIn ((mosM₁ n k δ, n, k, mosM₀ k δ, Mf),
      (mosNNode n k δ, rows))).length : ℝ) ≤ 10000 * Q * L ^ (5 * c + 3) + 100 * (W : ℝ) := by
    have h1 := length_encProd (encCfg encNat) (encProd encNat Dense.encSystem)
      ((mosM₁ n k δ, n, k, mosM₀ k δ, Mf), (mosNNode n k δ, rows))
    have h2 := length_encProd encNat
      (encProd encUnary (encProd encUnary (encProd encNat encNat)))
      (mosM₁ n k δ, n, k, mosM₀ k δ, Mf)
    have h3 := length_encProd encUnary (encProd encUnary (encProd encNat encNat))
      (n, k, mosM₀ k δ, Mf)
    have h4 := length_encProd encUnary (encProd encNat encNat) (k, mosM₀ k δ, Mf)
    have h5 := length_encProd encNat encNat (mosM₀ k δ, Mf)
    have h6 := length_encProd encNat Dense.encSystem (mosNNode n k δ, rows)
    have hnat (m : ℕ) : (encNat m).length = m.size := by
      rw [Encoding.encNat_apply, Nat.size_eq_bits_len]
    have hun (m : ℕ) : (encUnary m).length = m := by simp [encUnary_apply]
    have hsys : (Dense.encSystem rows).length ≤ 5 * rows.length * (n + 1) :=
      length_encSystem_le_of_len_width le_rfl hrows_W
    have hNat_bnd : (encMOSIn ((mosM₁ n k δ, n, k, mosM₀ k δ, Mf),
        (mosNNode n k δ, rows))).length ≤ 100 * W + 5 * rows.length * (n + 1) := by
      dsimp only [encMOSIn, encCfg] at h1 h2 h3 h4 h5 h6 ⊢
      rw [hnat, hnat] at h5
      rw [hnat] at h2 h6
      rw [hun] at h3 h4
      dsimp only [W]
      omega
    have hsysR : (5 * rows.length * (n + 1) : ℝ) ≤ 10000 * Q * L ^ (5 * c + 3) := by
      have hn1 : (n : ℝ) + 1 ≤ 2 * L := by linarith
      have hQL_nn : (0 : ℝ) ≤ Q * L ^ (5 * c + 3) := by positivity
      calc (5 : ℝ) * (rows.length : ℝ) * ((n : ℝ) + 1)
          ≤ 5 * (700 * Q * L ^ (5 * c + 2)) * (2 * L) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by norm_num)) hn1
              (by positivity) (by positivity)
        _ = 7000 * (Q * L ^ (5 * c + 3)) := by rw [pow_succ]; ring
        _ ≤ 10000 * (Q * L ^ (5 * c + 3)) := by linarith
        _ = 10000 * Q * L ^ (5 * c + 3) := by ring
    have hcast : ((encMOSIn ((mosM₁ n k δ, n, k, mosM₀ k δ, Mf),
        (mosNNode n k δ, rows))).length : ℝ) ≤
        100 * (W : ℝ) + 5 * (rows.length : ℝ) * ((n : ℝ) + 1) := by exact_mod_cast hNat_bnd
    linarith
  exact ⟨hrows_len_le, hW_le, hB1_le, hEnc_le⟩

private theorem mos_rpow_bounds {c n k : ℕ} {δ : ℝ}
    (hn : 1 ≤ n) (hk_log : 2 ^ k ≤ n ^ c) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    let L : ℝ := (n : ℝ) + Real.log (1 / δ) + 1
    let P : ℝ := (n : ℝ) ^ ((3 : ℝ) / 4 * (k : ℝ))
    let Q : ℝ := (n : ℝ) ^ mosF2Degree k
    (1 : ℝ) ≤ L ∧ (n : ℝ) ≤ L ∧ (2 : ℝ) ^ (k + 1) ≤ 2 * L ^ c ∧
    (1 : ℝ) ≤ Q ∧ Q ^ 3 ≤ P ∧ Q ^ 2 ≤ P ∧ Q ≤ P ∧
    (n + 1 : ℝ) ^ mosDegree k ≤ P * L ^ (c + 1) ∧
    (n + 1 : ℝ) ^ mosF2Degree k ≤ Q * L ^ c := by
  intro L P Q
  have hlog_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ).mpr hδ1)
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_le_L : (n : ℝ) ≤ L := by dsimp only [L]; linarith
  have h1_le_L : (1 : ℝ) ≤ L := by dsimp only [L]; linarith
  have h2k_le_L : (2 : ℝ) ^ k ≤ L ^ c :=
    (by exact_mod_cast hk_log : (2 : ℝ) ^ k ≤ (n : ℝ) ^ c).trans
      (pow_le_pow_left₀ (by linarith) hn_le_L c)
  have h2k1_le : (2 : ℝ) ^ (k + 1) ≤ 2 * L ^ c := by rw [pow_succ]; linarith
  have hn1_ratio : ((n + 1 : ℝ) / (n : ℝ)) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hpow_ratio (a : ℕ) (ha : a ≤ k) : (n + 1 : ℝ) ^ a ≤ (n : ℝ) ^ a * L ^ c := by
    have heq : (n + 1 : ℝ) ^ a = (n : ℝ) ^ a * ((n + 1 : ℝ) / (n : ℝ)) ^ a := by
      rw [← mul_pow, mul_div_cancel₀ _ (by linarith)]
    rw [heq]
    exact mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (by positivity) hn1_ratio a).trans
        ((pow_le_pow_right₀ (by norm_num) ha).trans h2k_le_L)) (by positivity)
  have hmosDeg_rpow : (n + 1 : ℝ) ^ mosDegree k ≤ P * L ^ (c + 1) := by
    have h1 := hpow_ratio (mosDegree k) (Nat.sub_le _ _)
    have hexp : (mosDegree k : ℝ) ≤ (3 : ℝ) / 4 * (k : ℝ) + 1 := by
      have : 4 * mosDegree k ≤ 3 * k + 3 := by unfold mosDegree; omega
      have hR : (4 : ℝ) * (mosDegree k : ℝ) ≤ 3 * (k : ℝ) + 3 := by exact_mod_cast this
      linarith
    have h2 : (n : ℝ) ^ mosDegree k ≤ P * (n : ℝ) := by
      calc (n : ℝ) ^ mosDegree k = (n : ℝ) ^ (mosDegree k : ℝ) := (Real.rpow_natCast _ _).symm
        _ ≤ (n : ℝ) ^ ((3 : ℝ) / 4 * (k : ℝ) + 1) := Real.rpow_le_rpow_of_exponent_le hnR hexp
        _ = P * (n : ℝ) := by rw [Real.rpow_add (by linarith), Real.rpow_one]
    calc (n + 1 : ℝ) ^ mosDegree k ≤ (n : ℝ) ^ mosDegree k * L ^ c := h1
      _ ≤ (P * (n : ℝ)) * L ^ c := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ ≤ (P * L) * L ^ c := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hn_le_L (by positivity)) (by positivity)
      _ = P * L ^ (c + 1) := by rw [pow_succ]; ring
  have hQ_ge1 : (1 : ℝ) ≤ Q := one_le_pow₀ hnR
  have hQ3_le_P : Q ^ 3 ≤ P := by
    rw [← pow_mul, ← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le hnR ?_
    have : 4 * (mosF2Degree k * 3) ≤ 3 * k := by unfold mosF2Degree; omega
    have hR : (4 : ℝ) * ((mosF2Degree k * 3 : ℕ) : ℝ) ≤ 3 * (k : ℝ) := by exact_mod_cast this
    linarith
  have hQ2_le_P : Q ^ 2 ≤ P := (pow_le_pow_right₀ hQ_ge1 (by decide : 2 ≤ 3)).trans hQ3_le_P
  have hQ_le_P : Q ≤ P := (le_self_pow₀ hQ_ge1 (by decide : 2 ≠ 0)).trans hQ2_le_P
  have hM₂_le : ((n + 1 : ℝ) ^ mosF2Degree k) ≤ Q * L ^ c :=
    hpow_ratio (mosF2Degree k) (Nat.div_le_self _ _)
  exact ⟨h1_le_L, hn_le_L, h2k1_le, hQ_ge1, hQ3_le_P, hQ2_le_P, hQ_le_P, hmosDeg_rpow, hM₂_le⟩

private theorem mos_bound_U {D c : ℕ} {P L A B C_pow : ℝ} {e : ℕ}
    (h1_le_L : (1 : ℝ) ≤ L)
    (hA : A ≤ (10 : ℝ) ^ (3 * D + 8) * (4 * (c : ℝ) + 20) ^ (D + 4))
    (hB : B ≤ P) (he : e ≤ (D + 4) * (4 * c + 12) + 20)
    (hC : C_pow = A * B * L ^ e) (hBnn : 0 ≤ B) :
    C_pow ≤ (10 : ℝ) ^ (3 * D + 8) * (4 * (c : ℝ) + 20) ^ (D + 4) * P *
      L ^ ((D + 4) * (4 * c + 12) + 20) := by
  rw [hC]
  have hL_nn : 0 ≤ L := by linarith
  have hP_nn : 0 ≤ P := by linarith
  exact mul_le_mul (mul_le_mul hA hB hBnn (by positivity))
    (pow_le_pow_right₀ h1_le_L he) (by positivity) (by positivity)

private theorem mos_term1_bound {D c n k : ℕ} {δ : ℝ}
    (hc : 1 ≤ c) (hn : 1 ≤ n) (hk_log : 2 ^ k ≤ n ^ c) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (e : PACLearning.LabeledSample (BitString n) Bool
      ((2 ^ (k + 1) - 1) * mosNNode n k δ)) :
    let L : ℝ := (n : ℝ) + Real.log (1 / δ) + 1
    let P : ℝ := (n : ℝ) ^ ((3 : ℝ) / 4 * (k : ℝ))
    let Mf := mosM₁ n k δ + mosM₂ n k δ
    let rows := (sampleSystem e).rows
    let W : ℕ := n + k + (mosM₀ k δ).size + (mosM₁ n k δ).size + Mf.size +
      (mosNNode n k δ).size + rows.length.size + Dense.maxRowWidth rows + 1
    (2 : ℝ) ^ (D * (k + 1)) *
      (((encMOSIn ((mosM₁ n k δ, n, k, mosM₀ k δ, Mf), (mosNNode n k δ, rows))).length : ℝ) +
        ((rows.length : ℝ) + 1) * (W : ℝ) ^ D) ≤
      (10 : ℝ) ^ (3 * D + 8) * (4 * (c : ℝ) + 20) ^ (D + 4) * P *
        L ^ ((D + 4) * (4 * c + 12) + 20) := by
  intro L P Mf rows W
  obtain ⟨h1_le_L, _, h2k1_le, hQ_ge1, _, _, hQ_le_P, _, _⟩ :=
    mos_rpow_bounds hn hk_log hδ hδ1
  obtain ⟨hrows_len_le, hW_le, _, hEnc_le⟩ := mos_size_enc_bounds hc hn hk_log hδ hδ1 e
  set Q : ℝ := (n : ℝ) ^ mosF2Degree k
  set K0 : ℝ := 4 * (c : ℝ) + 20
  have hK0_ge : (20 : ℝ) ≤ K0 := by dsimp only [K0]; linarith [show (0 : ℝ) ≤ (c : ℝ) by positivity]
  have hK0_ge1 : (1 : ℝ) ≤ K0 := by linarith
  have h10_pos : (1 : ℝ) ≤ (10 : ℝ) := by norm_num
  have hW_pow : (W : ℝ) ^ D ≤ (10 * K0) ^ D * L ^ (D * (c + 1)) := by
    have h1 : (W : ℝ) ≤ (10 * K0) * L ^ (c + 1) := by dsimp only [K0] at hW_le ⊢; linarith
    calc (W : ℝ) ^ D ≤ ((10 * K0) * L ^ (c + 1)) ^ D := pow_le_pow_left₀ (by positivity) h1 D
      _ = (10 * K0) ^ D * L ^ (D * (c + 1)) := by rw [mul_pow, ← pow_mul, mul_comm (c + 1)]
  have h2Dk : (2 : ℝ) ^ (D * (k + 1)) ≤ 2 ^ D * L ^ (D * c) := by
    calc (2 : ℝ) ^ (D * (k + 1)) = ((2 : ℝ) ^ (k + 1)) ^ D := by rw [← pow_mul, mul_comm]
      _ ≤ (2 * L ^ c) ^ D := pow_le_pow_left₀ (by positivity) h2k1_le D
      _ = 2 ^ D * L ^ (D * c) := by rw [mul_pow, ← pow_mul, mul_comm c D]
  have h1 : ((rows.length : ℝ) + 1) * (W : ℝ) ^ D ≤
      700 * (10 * K0) ^ D * Q * L ^ (5 * c + 2 + D * (c + 1)) := by
    calc _ ≤ (700 * Q * L ^ (5 * c + 2)) * ((10 * K0) ^ D * L ^ (D * (c + 1))) :=
          mul_le_mul hrows_len_le hW_pow (by positivity) (by positivity)
      _ = 700 * (10 * K0) ^ D * Q * L ^ (5 * c + 2 + D * (c + 1)) := by rw [pow_add]; ring
  have hW1 : 100 * (W : ℝ) ≤ 1000 * K0 * Q * L ^ (5 * c + 3 + D * (c + 1)) := by
    have hL1 : L ^ (c + 1) ≤ Q * L ^ (5 * c + 3 + D * (c + 1)) :=
      (pow_le_pow_right₀ h1_le_L (by omega)).trans (le_mul_of_one_le_left (by positivity) hQ_ge1)
    have h100 : (W : ℝ) ≤ 10 * K0 * L ^ (c + 1) := by dsimp only [K0] at hW_le ⊢; linarith
    calc 100 * (W : ℝ) ≤ 100 * (10 * K0 * L ^ (c + 1)) :=
          mul_le_mul_of_nonneg_left h100 (by norm_num)
      _ = 1000 * K0 * L ^ (c + 1) := by ring
      _ ≤ 1000 * K0 * (Q * L ^ (5 * c + 3 + D * (c + 1))) :=
          mul_le_mul_of_nonneg_left hL1 (by positivity)
      _ = 1000 * K0 * Q * L ^ (5 * c + 3 + D * (c + 1)) := by ring
  have hsum : ((encMOSIn ((mosM₁ n k δ, n, k, mosM₀ k δ, Mf),
        (mosNNode n k δ, rows))).length : ℝ) + ((rows.length : ℝ) + 1) * (W : ℝ) ^ D ≤
      20000 * (10 * K0) ^ (D + 1) * Q * L ^ (5 * c + 3 + D * (c + 1)) := by
    have hK1 : (1 : ℝ) ≤ (10 * K0) ^ (D + 1) := one_le_pow₀ (by linarith)
    have hK2 : K0 ≤ (10 * K0) ^ (D + 1) :=
      (by linarith : K0 ≤ 10 * K0).trans (le_self_pow₀ (by linarith) (by omega))
    have hKD : (10 * K0) ^ D ≤ (10 * K0) ^ (D + 1) :=
      pow_le_pow_right₀ (by linarith) (Nat.le_succ D)
    have hL1 : L ^ (5 * c + 3) ≤ L ^ (5 * c + 3 + D * (c + 1)) :=
      pow_le_pow_right₀ h1_le_L (by omega)
    have hL2 : L ^ (5 * c + 2 + D * (c + 1)) ≤ L ^ (5 * c + 3 + D * (c + 1)) :=
      pow_le_pow_right₀ h1_le_L (by omega)
    have ha : 10000 * Q * L ^ (5 * c + 3) ≤
        10000 * (10 * K0) ^ (D + 1) * Q * L ^ (5 * c + 3 + D * (c + 1)) := by
      calc _ ≤ 10000 * Q * L ^ (5 * c + 3 + D * (c + 1)) :=
            mul_le_mul_of_nonneg_left hL1 (by positivity)
        _ ≤ 10000 * (10 * K0) ^ (D + 1) * Q * L ^ (5 * c + 3 + D * (c + 1)) := by
            have := le_mul_of_one_le_left
              (by positivity : (0 : ℝ) ≤ 10000 * Q * L ^ (5 * c + 3 + D * (c + 1))) hK1
            linarith
    have hb : 1000 * K0 * Q * L ^ (5 * c + 3 + D * (c + 1)) ≤
        1000 * (10 * K0) ^ (D + 1) * Q * L ^ (5 * c + 3 + D * (c + 1)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hK2 (by norm_num)) (by positivity)) (by positivity)
    have hc' : 700 * (10 * K0) ^ D * Q * L ^ (5 * c + 2 + D * (c + 1)) ≤
        700 * (10 * K0) ^ (D + 1) * Q * L ^ (5 * c + 3 + D * (c + 1)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hKD (by norm_num)) (by positivity)) hL2 (by positivity)
        (by positivity)
    linarith
  have hcoeff : (20000 : ℝ) * 2 ^ D * 10 ^ (D + 1) * K0 ^ (D + 1) ≤
      (10 : ℝ) ^ (3 * D + 8) * K0 ^ (D + 4) := by
    have h2D : (2 : ℝ) ^ D ≤ (10 : ℝ) ^ D := pow_le_pow_left₀ (by norm_num) (by norm_num) D
    have h20k : (20000 : ℝ) ≤ (10 : ℝ) ^ 5 := by norm_num
    have h10p : (10 : ℝ) ^ 5 * (10 : ℝ) ^ D * (10 : ℝ) ^ (D + 1) ≤ (10 : ℝ) ^ (3 * D + 8) := by
      rw [← pow_add, ← pow_add]
      exact pow_le_pow_right₀ h10_pos (by omega)
    have hKp : K0 ^ (D + 1) ≤ K0 ^ (D + 4) := pow_le_pow_right₀ hK0_ge1 (by omega)
    calc (20000 : ℝ) * 2 ^ D * 10 ^ (D + 1) * K0 ^ (D + 1)
        ≤ ((10 : ℝ) ^ 5 * (10 : ℝ) ^ D * (10 : ℝ) ^ (D + 1)) * K0 ^ (D + 4) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul h20k h2D (by positivity)
            (by positivity)) (by positivity)) hKp (by positivity) (by positivity)
      _ ≤ (10 : ℝ) ^ (3 * D + 8) * K0 ^ (D + 4) :=
          mul_le_mul_of_nonneg_right h10p (by positivity)
  have hexp1 : D * c + (5 * c + 3 + D * (c + 1)) ≤ (D + 4) * (4 * c + 12) + 20 := by
    have hmul : (D + 4) * (4 * c + 12) = D * (4 * c + 12) + 4 * (4 * c + 12) := by ring
    have hDc2 : 2 * (D * c) + D ≤ D * (4 * c + 12) :=
      (by ring : 2 * (D * c) + D = D * (2 * c + 1)).le.trans (Nat.mul_le_mul_left D (by omega))
    have hDadd : D * c + D * (c + 1) = 2 * (D * c) + D := by ring
    omega
  calc _ ≤ (2 ^ D * L ^ (D * c)) *
        (20000 * (10 * K0) ^ (D + 1) * Q * L ^ (5 * c + 3 + D * (c + 1))) :=
        mul_le_mul h2Dk hsum (by positivity) (by positivity)
    _ = (20000 * 2 ^ D * 10 ^ (D + 1) * K0 ^ (D + 1)) * Q *
        L ^ (D * c + (5 * c + 3 + D * (c + 1))) := by
        rw [mul_pow, pow_add]; ring
    _ ≤ _ := mos_bound_U h1_le_L hcoeff hQ_le_P hexp1 rfl (by positivity)

private theorem mos_term2_abc_bound {D c n k : ℕ} {δ : ℝ}
    (hc : 1 ≤ c) (hn : 1 ≤ n) (hk_log : 2 ^ k ≤ n ^ c) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (e : PACLearning.LabeledSample (BitString n) Bool
      ((2 ^ (k + 1) - 1) * mosNNode n k δ)) :
    let L : ℝ := (n : ℝ) + Real.log (1 / δ) + 1
    let P : ℝ := (n : ℝ) ^ ((3 : ℝ) / 4 * (k : ℝ))
    let Mf := mosM₁ n k δ + mosM₂ n k δ
    let B₁ : ℕ := mosM₁ n k δ * (n + 1) + (k + 1) * (n + 1) + 1
    let M₂R : ℝ := (n + 1 : ℝ) ^ mosF2Degree k
    let U : ℝ := (10 : ℝ) ^ (3 * D + 8) * (4 * (c : ℝ) + 20) ^ (D + 4) * P *
      L ^ ((D + 4) * (4 * c + 12) + 20)
    (2 : ℝ) ^ (k + 1) * ((n + 1 : ℝ) ^ mosDegree k * (B₁ : ℝ) ^ D) ≤ U ∧
    (2 : ℝ) ^ (k + 1) * M₂R ^ 3 ≤ U ∧
    (2 : ℝ) ^ (k + 1) * (M₂R ^ 2 * ((Mf : ℝ) + (n : ℝ) + 1)) ≤ U := by
  intro L P Mf B₁ M₂R U
  obtain ⟨h1_le_L, hn_le_L, h2k1_le, hQ_ge1, hQ3_le_P, _, _, hmosDeg_rpow, hM₂_le⟩ :=
    mos_rpow_bounds hn hk_log hδ hδ1
  obtain ⟨_, _, _, hMf_le, _⟩ := mos_sample_bounds hc hn hk_log hδ hδ1
  obtain ⟨_, _, hB1_le, _⟩ := mos_size_enc_bounds hc hn hk_log hδ hδ1 e
  set Q : ℝ := (n : ℝ) ^ mosF2Degree k
  set K0 : ℝ := 4 * (c : ℝ) + 20
  have hK0_ge1 : (1 : ℝ) ≤ K0 := by dsimp only [K0]; linarith [show (0 : ℝ) ≤ (c : ℝ) by positivity]
  have h10_pos : (1 : ℝ) ≤ (10 : ℝ) := by norm_num
  have h1_le_K0 : (1 : ℝ) ≤ K0 ^ (D + 4) := one_le_pow₀ hK0_ge1
  have h200k_le : (200000 : ℝ) ≤ (10 : ℝ) ^ (3 * D + 8) * K0 ^ (D + 4) := by
    have h1 : (200000 : ℝ) ≤ (10 : ℝ) ^ (3 * D + 8) :=
      (by norm_num : (200000 : ℝ) ≤ (10 : ℝ) ^ 6).trans (pow_le_pow_right₀ h10_pos (by omega))
    exact h1.trans (le_mul_of_one_le_right (by positivity) h1_le_K0)
  have hM₂_sq : M₂R ^ 2 ≤ Q ^ 2 * L ^ (2 * c) := by
    calc M₂R ^ 2 ≤ (Q * L ^ c) ^ 2 := pow_le_pow_left₀ (by positivity) hM₂_le 2
      _ = Q ^ 2 * L ^ (2 * c) := by
          rw [mul_pow, show (L ^ c) ^ 2 = L ^ (2 * c) by rw [← pow_mul, mul_comm]]
  have hM₂_cb : M₂R ^ 3 ≤ Q ^ 3 * L ^ (3 * c) := by
    calc M₂R ^ 3 ≤ (Q * L ^ c) ^ 3 := pow_le_pow_left₀ (by positivity) hM₂_le 3
      _ = Q ^ 3 * L ^ (3 * c) := by
          rw [mul_pow, show (L ^ c) ^ 3 = L ^ (3 * c) by rw [← pow_mul, mul_comm]]
  have h4c : 4 * (4 * c + 12) ≤ (D + 4) * (4 * c + 12) := Nat.mul_le_mul_right _ (by omega)
  have hT2a : (2 : ℝ) ^ (k + 1) * ((n + 1 : ℝ) ^ mosDegree k * (B₁ : ℝ) ^ D) ≤ U := by
    have hB1_pow : (B₁ : ℝ) ^ D ≤ (10 : ℝ) ^ (3 * D) * L ^ (D * (3 * c + 3)) := by
      have h120 : (120 : ℝ) ^ D ≤ (10 : ℝ) ^ (3 * D) := by
        rw [pow_mul]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num : (120 : ℝ) ≤ 10 ^ 3) D
      calc (B₁ : ℝ) ^ D ≤ (120 * L ^ (3 * c + 3)) ^ D :=
            pow_le_pow_left₀ (by positivity) hB1_le D
        _ = 120 ^ D * L ^ (D * (3 * c + 3)) := by rw [mul_pow, ← pow_mul, mul_comm (3 * c + 3)]
        _ ≤ (10 : ℝ) ^ (3 * D) * L ^ (D * (3 * c + 3)) :=
            mul_le_mul_of_nonneg_right h120 (by positivity)
    have hcoeff : (2 : ℝ) * (10 : ℝ) ^ (3 * D) ≤ (10 : ℝ) ^ (3 * D + 8) * K0 ^ (D + 4) := by
      have h1 : (2 : ℝ) * (10 : ℝ) ^ (3 * D) ≤ (10 : ℝ) ^ (3 * D + 8) := by
        calc (2 : ℝ) * (10 : ℝ) ^ (3 * D) ≤ (10 : ℝ) ^ 8 * (10 : ℝ) ^ (3 * D) :=
              mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
          _ = (10 : ℝ) ^ (3 * D + 8) := by rw [← pow_add]; congr 1; omega
      exact h1.trans (le_mul_of_one_le_right (by positivity) h1_le_K0)
    have hexp : c + (c + 1) + D * (3 * c + 3) ≤ (D + 4) * (4 * c + 12) + 20 := by
      have h1 : D * (3 * c + 3) ≤ D * (4 * c + 12) := Nat.mul_le_mul_left D (by omega)
      have h2 : (D + 4) * (4 * c + 12) = D * (4 * c + 12) + 4 * (4 * c + 12) := by ring
      omega
    calc (2 : ℝ) ^ (k + 1) * ((n + 1 : ℝ) ^ mosDegree k * (B₁ : ℝ) ^ D)
        ≤ (2 * L ^ c) * ((P * L ^ (c + 1)) * ((10 : ℝ) ^ (3 * D) * L ^ (D * (3 * c + 3)))) :=
          mul_le_mul h2k1_le (mul_le_mul hmosDeg_rpow hB1_pow (by positivity) (by positivity))
            (by positivity) (by positivity)
      _ = (2 * (10 : ℝ) ^ (3 * D)) * P * L ^ (c + (c + 1) + D * (3 * c + 3)) := by
          rw [pow_add, pow_add]; ring
      _ ≤ U := mos_bound_U h1_le_L hcoeff le_rfl hexp rfl (by positivity)
  have hT2b : (2 : ℝ) ^ (k + 1) * M₂R ^ 3 ≤ U := by
    calc (2 : ℝ) ^ (k + 1) * M₂R ^ 3 ≤ (2 * L ^ c) * (Q ^ 3 * L ^ (3 * c)) :=
          mul_le_mul h2k1_le hM₂_cb (by positivity) (by positivity)
      _ = 2 * Q ^ 3 * L ^ (c + 3 * c) := by rw [pow_add]; ring
      _ ≤ U := mos_bound_U h1_le_L (by linarith) hQ3_le_P (by omega) rfl (by positivity)
  have hT2c : (2 : ℝ) ^ (k + 1) * (M₂R ^ 2 * ((Mf : ℝ) + (n : ℝ) + 1)) ≤ U := by
    have hMfn : (Mf : ℝ) + (n : ℝ) + 1 ≤ 101 * Q * L ^ (3 * c + 2) := by
      have hnL : (n : ℝ) ≤ Q * L ^ (3 * c + 2) :=
        hn_le_L.trans ((le_self_pow₀ h1_le_L (by omega)).trans
          (le_mul_of_one_le_left (by positivity) hQ_ge1))
      linarith
    calc (2 : ℝ) ^ (k + 1) * (M₂R ^ 2 * ((Mf : ℝ) + (n : ℝ) + 1))
        ≤ (2 * L ^ c) * ((Q ^ 2 * L ^ (2 * c)) * (101 * Q * L ^ (3 * c + 2))) :=
          mul_le_mul h2k1_le (mul_le_mul hM₂_sq hMfn (by positivity) (by positivity))
            (by positivity) (by positivity)
      _ = 202 * Q ^ 3 * L ^ (c + 2 * c + (3 * c + 2)) := by rw [pow_add, pow_add]; ring
      _ ≤ U := mos_bound_U h1_le_L (by linarith) hQ3_le_P (by omega) rfl (by positivity)
  exact ⟨hT2a, hT2b, hT2c⟩

private theorem mos_term2_def_bound {D c n k : ℕ} {δ : ℝ}
    (hc : 1 ≤ c) (hn : 1 ≤ n) (hk_log : 2 ^ k ≤ n ^ c) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (e : PACLearning.LabeledSample (BitString n) Bool
      ((2 ^ (k + 1) - 1) * mosNNode n k δ)) :
    let L : ℝ := (n : ℝ) + Real.log (1 / δ) + 1
    let P : ℝ := (n : ℝ) ^ ((3 : ℝ) / 4 * (k : ℝ))
    let Mf := mosM₁ n k δ + mosM₂ n k δ
    let rows := (sampleSystem e).rows
    let W : ℕ := n + k + (mosM₀ k δ).size + (mosM₁ n k δ).size + Mf.size +
      (mosNNode n k δ).size + rows.length.size + Dense.maxRowWidth rows + 1
    let M₂R : ℝ := (n + 1 : ℝ) ^ mosF2Degree k
    let U : ℝ := (10 : ℝ) ^ (3 * D + 8) * (4 * (c : ℝ) + 20) ^ (D + 4) * P *
      L ^ ((D + 4) * (4 * c + 12) + 20)
    (2 : ℝ) ^ (k + 1) * (M₂R * ((Mf : ℝ) + 1) ^ 2) ≤ U ∧
    (2 : ℝ) ^ (k + 1) * (M₂R * ((Mf : ℝ) + 1) * (W : ℝ) ^ D) ≤ U ∧
    (2 : ℝ) ^ (k + 1) * (((Mf : ℝ) + 1) ^ 2 * (W : ℝ)) ≤ U := by
  intro L P Mf rows W M₂R U
  obtain ⟨h1_le_L, _, h2k1_le, _, hQ3_le_P, hQ2_le_P, _, _, hM₂_le⟩ :=
    mos_rpow_bounds hn hk_log hδ hδ1
  obtain ⟨_, _, _, hMf_le, _⟩ := mos_sample_bounds hc hn hk_log hδ hδ1
  obtain ⟨_, hW_le, _, _⟩ := mos_size_enc_bounds hc hn hk_log hδ hδ1 e
  set Q : ℝ := (n : ℝ) ^ mosF2Degree k
  set K0 : ℝ := 4 * (c : ℝ) + 20
  have hK0_ge1 : (1 : ℝ) ≤ K0 := by dsimp only [K0]; linarith [show (0 : ℝ) ≤ (c : ℝ) by positivity]
  have h10_pos : (1 : ℝ) ≤ (10 : ℝ) := by norm_num
  have h200k_le : (200000 : ℝ) * K0 ≤ (10 : ℝ) ^ (3 * D + 8) * K0 ^ (D + 4) := by
    have h1 : (200000 : ℝ) ≤ (10 : ℝ) ^ (3 * D + 8) :=
      (by norm_num : (200000 : ℝ) ≤ (10 : ℝ) ^ 6).trans (pow_le_pow_right₀ h10_pos (by omega))
    exact mul_le_mul h1 (le_self_pow₀ hK0_ge1 (by omega)) (by positivity) (by positivity)
  have h200k1_le : (200000 : ℝ) ≤ (10 : ℝ) ^ (3 * D + 8) * K0 ^ (D + 4) :=
    (le_mul_of_one_le_right (by norm_num) hK0_ge1).trans h200k_le
  have hW10 : (W : ℝ) ≤ 10 * K0 * L ^ (c + 1) := by dsimp only [K0] at hW_le ⊢; linarith
  have hW_pow : (W : ℝ) ^ D ≤ (10 * K0) ^ D * L ^ (D * (c + 1)) := by
    calc (W : ℝ) ^ D ≤ (10 * K0 * L ^ (c + 1)) ^ D := pow_le_pow_left₀ (by positivity) hW10 D
      _ = (10 * K0) ^ D * L ^ (D * (c + 1)) := by rw [mul_pow, ← pow_mul, mul_comm (c + 1)]
  have hMf_sq : ((Mf : ℝ) + 1) ^ 2 ≤ 10000 * Q ^ 2 * L ^ (6 * c + 4) := by
    calc ((Mf : ℝ) + 1) ^ 2 ≤ (100 * Q * L ^ (3 * c + 2)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hMf_le 2
      _ = 10000 * Q ^ 2 * L ^ (6 * c + 4) := by
          rw [mul_pow, mul_pow,
            show (L ^ (3 * c + 2)) ^ 2 = L ^ (6 * c + 4) by rw [← pow_mul]; congr 1; omega]
          norm_num
  have h4c : 4 * (4 * c + 12) ≤ (D + 4) * (4 * c + 12) := Nat.mul_le_mul_right _ (by omega)
  have hT2d : (2 : ℝ) ^ (k + 1) * (M₂R * ((Mf : ℝ) + 1) ^ 2) ≤ U := by
    calc (2 : ℝ) ^ (k + 1) * (M₂R * ((Mf : ℝ) + 1) ^ 2)
        ≤ (2 * L ^ c) * ((Q * L ^ c) * (10000 * Q ^ 2 * L ^ (6 * c + 4))) :=
          mul_le_mul h2k1_le (mul_le_mul hM₂_le hMf_sq (by positivity) (by positivity))
            (by positivity) (by positivity)
      _ = 20000 * Q ^ 3 * L ^ (c + c + (6 * c + 4)) := by rw [pow_add, pow_add]; ring
      _ ≤ U := mos_bound_U h1_le_L (by linarith) hQ3_le_P (by omega) rfl (by positivity)
  have hT2e : (2 : ℝ) ^ (k + 1) * (M₂R * ((Mf : ℝ) + 1) * (W : ℝ) ^ D) ≤ U := by
    have hcoeff : (200 : ℝ) * (10 : ℝ) ^ D * K0 ^ D ≤ (10 : ℝ) ^ (3 * D + 8) * K0 ^ (D + 4) := by
      have h1 : (200 : ℝ) * (10 : ℝ) ^ D ≤ (10 : ℝ) ^ (3 * D + 8) := by
        calc (200 : ℝ) * (10 : ℝ) ^ D ≤ (10 : ℝ) ^ 3 * (10 : ℝ) ^ D :=
              mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
          _ = (10 : ℝ) ^ (D + 3) := by rw [← pow_add]; congr 1; omega
          _ ≤ (10 : ℝ) ^ (3 * D + 8) := pow_le_pow_right₀ h10_pos (by omega)
      exact mul_le_mul h1 (pow_le_pow_right₀ hK0_ge1 (by omega)) (by positivity) (by positivity)
    have hexp : c + c + (3 * c + 2) + D * (c + 1) ≤ (D + 4) * (4 * c + 12) + 20 := by
      have h1 : D * (c + 1) ≤ D * (4 * c + 12) := Nat.mul_le_mul_left D (by omega)
      have h2 : (D + 4) * (4 * c + 12) = D * (4 * c + 12) + 4 * (4 * c + 12) := by ring
      omega
    calc (2 : ℝ) ^ (k + 1) * (M₂R * ((Mf : ℝ) + 1) * (W : ℝ) ^ D)
        ≤ (2 * L ^ c) *
            ((Q * L ^ c) * (100 * Q * L ^ (3 * c + 2)) * ((10 * K0) ^ D * L ^ (D * (c + 1)))) :=
          mul_le_mul h2k1_le
            (mul_le_mul (mul_le_mul hM₂_le hMf_le (by positivity) (by positivity)) hW_pow
              (by positivity) (by positivity))
            (by positivity) (by positivity)
      _ = (200 * (10 : ℝ) ^ D * K0 ^ D) * Q ^ 2 * L ^ (c + c + (3 * c + 2) + D * (c + 1)) := by
          rw [mul_pow, pow_add, pow_add, pow_add]; ring
      _ ≤ U := mos_bound_U h1_le_L hcoeff hQ2_le_P hexp rfl (by positivity)
  have hT2f : (2 : ℝ) ^ (k + 1) * (((Mf : ℝ) + 1) ^ 2 * (W : ℝ)) ≤ U := by
    calc (2 : ℝ) ^ (k + 1) * (((Mf : ℝ) + 1) ^ 2 * (W : ℝ))
        ≤ (2 * L ^ c) * ((10000 * Q ^ 2 * L ^ (6 * c + 4)) * (10 * K0 * L ^ (c + 1))) :=
          mul_le_mul h2k1_le (mul_le_mul hMf_sq hW10 (by positivity) (by positivity))
            (by positivity) (by positivity)
      _ = (200000 * K0) * Q ^ 2 * L ^ (c + (6 * c + 4) + (c + 1)) := by
          rw [pow_add, pow_add]; ring
      _ ≤ U := mos_bound_U h1_le_L h200k_le hQ2_le_P (by omega) rfl (by positivity)
  exact ⟨hT2d, hT2e, hT2f⟩

/-- **Asymptotic running time of Theorem 6.36** [O'Donnell, Theorem 6.36, p. 156][ODonnell2014]:
for any fixed `c ≥ 1` (`k ≤ c log₂ n`, i.e., `2 ^ k ≤ n ^ c`) and any machine-degree parameter `D`,
there exist constants `C, E : ℕ` such that for all `n ≥ 1`, `k` with `2 ^ k ≤ n ^ c`, `0 < δ ≤ 1`,
and every sample `e` of the canonical size `(2 ^ (k + 1) - 1) * mosNNode n k δ`,
`mosJuntaTime D` is at most `C * n ^ ((3/4) * k) * (n + log (1 / δ) + 1) ^ E`. -/
theorem mosJuntaTime_le_of_log_bound (D c : ℕ) (hc : 1 ≤ c) :
    ∃ C E : ℕ, ∀ (n k : ℕ) (δ : ℝ),
      1 ≤ n → 2 ^ k ≤ n ^ c → 0 < δ → δ ≤ 1 →
      ∀ (e : PACLearning.LabeledSample (BitString n) Bool
          ((2 ^ (k + 1) - 1) * mosNNode n k δ)),
        (mosJuntaTime D ((mosM₁ n k δ, n, k, mosM₀ k δ, mosM₁ n k δ + mosM₂ n k δ),
            (mosNNode n k δ, (sampleSystem e).rows)) : ℝ) ≤
          (C : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 4 * (k : ℝ)) *
            ((n : ℝ) + Real.log (1 / δ) + 1) ^ E := by
  let E := (D + 4) * (4 * c + 12) + 20
  refine ⟨10 ^ (3 * D + 10) * (4 * c + 20) ^ (D + 4), E, fun n k δ hn hk_log hδ hδ1 e => ?_⟩
  set L : ℝ := (n : ℝ) + Real.log (1 / δ) + 1
  set P : ℝ := (n : ℝ) ^ ((3 : ℝ) / 4 * (k : ℝ))
  set Mf := mosM₁ n k δ + mosM₂ n k δ
  set rows := (sampleSystem e).rows
  set W : ℕ := n + k + (mosM₀ k δ).size + (mosM₁ n k δ).size + Mf.size +
    (mosNNode n k δ).size + rows.length.size + Dense.maxRowWidth rows + 1
  set B₁ : ℕ := mosM₁ n k δ * (n + 1) + (k + 1) * (n + 1) + 1
  set M₂R : ℝ := (n + 1 : ℝ) ^ mosF2Degree k
  set K0 : ℝ := 4 * (c : ℝ) + 20
  set U : ℝ := (10 : ℝ) ^ (3 * D + 8) * K0 ^ (D + 4) * P * L ^ E
  have hlog_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ).mpr hδ1)
  have hL_nn : 0 ≤ L := by dsimp only [L]; positivity
  have hU_nn : 0 ≤ U := by positivity
  have hT1 := mos_term1_bound (D := D) hc hn hk_log hδ hδ1 e
  obtain ⟨hT2a, hT2b, hT2c⟩ := mos_term2_abc_bound (D := D) hc hn hk_log hδ hδ1 e
  obtain ⟨hT2d, hT2e, hT2f⟩ := mos_term2_def_bound (D := D) hc hn hk_log hδ hδ1 e
  have hcast_mos : (mosJuntaTime D ((mosM₁ n k δ, n, k, mosM₀ k δ, Mf),
      (mosNNode n k δ, rows)) : ℝ) =
      (2 : ℝ) ^ (D * (k + 1)) *
        (((encMOSIn ((mosM₁ n k δ, n, k, mosM₀ k δ, Mf), (mosNNode n k δ, rows))).length : ℝ) +
          ((rows.length : ℝ) + 1) * (W : ℝ) ^ D) +
      (2 : ℝ) ^ (k + 1) * ((n + 1 : ℝ) ^ mosDegree k * (B₁ : ℝ) ^ D) +
      (2 : ℝ) ^ (k + 1) * M₂R ^ 3 +
      (2 : ℝ) ^ (k + 1) * (M₂R ^ 2 * ((Mf : ℝ) + (n : ℝ) + 1)) +
      (2 : ℝ) ^ (k + 1) * (M₂R * ((Mf : ℝ) + 1) ^ 2) +
      (2 : ℝ) ^ (k + 1) * (M₂R * ((Mf : ℝ) + 1) * (W : ℝ) ^ D) +
      (2 : ℝ) ^ (k + 1) * (((Mf : ℝ) + 1) ^ 2 * (W : ℝ)) := by
    have hdist (t1 a t2a t2b t2c t2d t2e t2f : ℝ) :
        t1 + a * (t2a + t2b + t2c + t2d + t2e + t2f) =
        t1 + a * t2a + a * t2b + a * t2c + a * t2d + a * t2e + a * t2f := by ring
    unfold mosJuntaTime
    dsimp only
    change ((2 ^ (D * (k + 1)) *
        ((encMOSIn ((mosM₁ n k δ, n, k, mosM₀ k δ, Mf), (mosNNode n k δ, rows))).length +
          (rows.length + 1) * W ^ D) +
      2 ^ (k + 1) *
        ((n + 1) ^ mosDegree k * B₁ ^ D +
         ((n + 1) ^ mosF2Degree k) ^ 3 +
         ((n + 1) ^ mosF2Degree k) ^ 2 * (Mf + n + 1) +
         ((n + 1) ^ mosF2Degree k) * (Mf + 1) ^ 2 +
         ((n + 1) ^ mosF2Degree k) * (Mf + 1) * W ^ D +
         (Mf + 1) ^ 2 * W) : ℕ) : ℝ) = _
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    exact hdist _ _ _ _ _ _ _ _
  have hRHS : (((10 ^ (3 * D + 10) * (4 * c + 20) ^ (D + 4) : ℕ) : ℝ) * P * L ^ E) = 100 * U := by
    dsimp only [U]
    have hcastC : ((10 ^ (3 * D + 10) * (4 * c + 20) ^ (D + 4) : ℕ) : ℝ) =
        (10 : ℝ) ^ (3 * D + 10) * K0 ^ (D + 4) := by dsimp only [K0]; push_cast; rfl
    have h10 : (10 : ℝ) ^ (3 * D + 10) = 100 * (10 : ℝ) ^ (3 * D + 8) := by
      rw [show 3 * D + 10 = (3 * D + 8) + 2 by omega, pow_add]; norm_num; rw [mul_comm]
    rw [hcastC, h10]
    simp only [mul_assoc]
  rw [hcast_mos, hRHS]
  have hsum7 (a b c d e f g u : ℝ) (h0 : 0 ≤ u)
      (h1 : a ≤ u) (h2 : b ≤ u) (h3 : c ≤ u) (h4 : d ≤ u)
      (h5 : e ≤ u) (h6 : f ≤ u) (h7 : g ≤ u) :
      a + b + c + d + e + f + g ≤ 100 * u := by linarith
  exact hsum7 _ _ _ _ _ _ _ _ hU_nn hT1 hT2a hT2b hT2c hT2d hT2e hT2f

end Cslib.MachineLearning.UniformLearning
