/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDecisionTable
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeLinkedVisits

/-!
# The table bound of an iteration is affine in its input volume

`NativeDecidingGraph.Block.schedule_of_rows` asks the word size to fit
`NativeDecidingGraph.Block.tableBound`, the largest word that the frames of an iteration ask to
fit. For `n > 0` bases, this file bounds it by the first cursor's base, plus the first raw
refresh index, plus a constant times the input volume `n * 2 ^ T.inputLanes suffix depth` times
the square of `(T.fieldGrowth + 1) ^ depth * (c.widthBound + 1)`, which bounds every width bound
along the iteration. The constant depends only on the block tables.

The room of a frame is affine in its volume by `NativeBlock.exists_roomBound_le`, its frontier and
the next cursor's base are at most its cursor's base plus a constant times its volume by
`NativeBlock.linkedBase_le`, and the other words of its refresh admission are at most its refresh
maxima, plus the end of its raw refresh indices, plus a constant times its volume times the square
of its terminal width. An induction on the visits sums these bounds, since the volume never grows
from one visit to the next by `BlockTables.positions_eq`.

Separately, every frame of `NativeBlock.publicLayouts` has at most the input volume, and its two
private tapes end at or below the reservations `NativeBlock.guessSize` and
`NativeBlock.indexSize`.

## Main results

* `NativeBlock.ranges_of_mem_publicLayouts`: every frame of `publicLayouts` has at most the input
  volume, its guess words and raw refresh indices end at or below the reservations, and it reads
  the given shape table.
* `NativeDecidingGraph.Block.exists_tableBound_le`: for `n > 0` bases, `tableBound` is at most
  the first cursor's base, plus the first raw refresh index, plus a constant times the input volume
  times the square of the width bound.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable

namespace NativeBlock

variable {K D : Type} [Fintype D] (T : BlockTables K D)

/-- On tables with at least one shrinking degree, every frame `x` of `depth` successive visits
from `n` bases, the cursor `c` and the raw refresh index `raw` has at most
`n * 2 ^ T.inputLanes suffix depth` input positions, `x.n * 2 ^ laneBits T.port x.suffix T.degrees`,
its guess words end at or below `c.guesses + guessSize`, its raw refresh indices end at or below
`raw + indexSize`, and it reads the shape table `shapes`. -/
theorem ranges_of_mem_publicLayouts (ne : T.degrees ≠ []) {suffix shapes depth n raw : ℕ}
    {c : Cursor} {x : FrameLayout} (hx : x ∈ publicLayouts T suffix shapes depth n c raw) :
    x.n * 2 ^ laneBits T.port x.suffix T.degrees ≤ n * 2 ^ T.inputLanes suffix depth ∧
      x.cursor.guesses + x.guessWords T ≤ c.guesses + guessSize T suffix depth n ∧
      x.raw + x.indexWords T ≤ raw + indexSize T suffix depth n ∧ x.shapes = shapes := by
  induction depth generalizing n c raw with
  | zero => simp [publicLayouts] at hx
  | succ k ih =>
    let y : FrameLayout := ⟨n, T.inputLanes suffix k, c, raw, shapes⟩
    obtain ⟨gw, iw⟩ := y.words_eq ne
    have gs :
        guessSize T suffix (k + 1) n = y.guessWords T + guessSize T suffix k (T.nextBases n) :=
      congrArg (· + guessSize T suffix k (T.nextBases n)) gw.symm
    have ix :
        indexSize T suffix (k + 1) n = y.indexWords T + indexSize T suffix k (T.nextBases n) :=
      congrArg (· + indexSize T suffix k (T.nextBases n)) iw.symm
    rw [gs, ix]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨le_rfl, Nat.add_le_add_left (Nat.le_add_right ..) _,
        Nat.add_le_add_left (Nat.le_add_right ..) _, rfl⟩
    obtain ⟨vol, guesses, indices, shaped⟩ := ih hx
    change _ ≤ c.guesses + y.guessWords T + _ at guesses
    exact ⟨vol.trans ((Nat.le_mul_of_pos_right _ (divisor_pos _)).trans_eq
        (T.positions_eq n _).symm), guesses.trans_eq (Nat.add_assoc ..),
      indices.trans_eq (Nat.add_assoc ..), shaped⟩

end NativeBlock

namespace NativeDecidingGraph.Block

open NativeBlock ForbiddenRows

variable {K D : Type} [Fintype D] (T : BlockTables K D)

/-- For fixed block tables there is a constant `A` such that, for every frame `x` with
`0 < x.n`, `scanBound` is at most the start of the refresh maxima, plus the end
`x.raw + x.indexWords T` of the raw refresh indices, plus `A` times the volume
`x.n * 2 ^ x.suffix` times `(middleBound T x + 1) ^ 2`. -/
private theorem exists_scanBound_le :
    ∃ A, ∀ x : FrameLayout, 0 < x.n →
      scanBound T x ≤ (x.arena T).refreshArrays.maxima + (x.raw + x.indexWords T) +
        x.n * 2 ^ x.suffix * (middleBound T x + 1) ^ 2 * A := by
  let b := beforeRefresh T.degrees.tail (2 ^ tagBits (2 ^ T.degrees.headD T.port))
  let ports := 2 ^ T.port
  let old := 2 * (ports * ports)
  let stride := ports * Fintype.card D
  let P := T.power + Finset.univ.sup fun z => (T.table z).bound
  let a₂ := 2 ^ T.degrees.headD T.port * T.portRate.den * (stride * P ^ 2) +
    ports * (-T.portRate.num).toNat * old
  let a₃ := ports * T.portRate.num.toNat * old + ports * T.portRate.den * T.portCharge
  let A := b * (2 + old) + old + stride + T.resolution + P + a₂ + a₃
  refine ⟨A, fun x pos => ?_⟩
  generalize hW : middleBound T x = W
  generalize hQ : x.n * 2 ^ x.suffix * (W + 1) ^ 2 = Q
  have sq : (W + 1) ^ 2 ≤ Q :=
    hQ ▸ Nat.le_mul_of_pos_left _ (Nat.mul_pos pos (Nat.two_pow_pos _))
  have const (e : ℕ) : e ≤ Q * e := Nat.le_mul_of_pos_left e ((pow_pos W.succ_pos 2).trans_le sq)
  have key {y e : ℕ} (hy : y ≤ Q * e) (he : e ≤ A) :
      y ≤ (x.arena T).refreshArrays.maxima + (x.raw + x.indexWords T) + Q * A :=
    (hy.trans (Nat.mul_le_mul_left Q he)).trans (Nat.le_add_left ..)
  have oldW : old * W ^ 2 ≤ Q * old := by
    rw [Nat.mul_comm Q]
    exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left W.le_succ 2).trans sq)
  have bQ : (W + 1) * T.power + (W + 1) * Finset.univ.sup (fun z => (T.table z).bound) ≤ Q * P :=
    (Nat.mul_add ..).symm.trans_le
      (Nat.mul_le_mul_right P ((Nat.le_self_pow two_ne_zero _).trans sq))
  have b2 : ((W + 1) * T.power + (W + 1) * Finset.univ.sup (fun z => (T.table z).bound)) ^ 2 ≤
      Q * P ^ 2 := by
    rw [← Nat.mul_add, mul_pow]
    exact Nat.mul_le_mul_right _ sq
  simp only [scanBound, hW, max_le_iff]
  refine ⟨⟨?_, ?_⟩, ⟨key (const _) (by omega), key bQ (by omega)⟩, key oldW (by omega), ?_, ?_⟩
  · change (x.arena T).refreshArrays.maxima + x.nodes T * 2 ^ x.suffix +
      x.nodes T * 2 ^ x.suffix + x.nodes T * 2 ^ x.suffix * old + old ≤ _
    have hr : x.nodes T * 2 ^ x.suffix ≤ Q * b := by
      rw [show x.nodes T = x.n * b from beforeRefresh_scale .., Nat.mul_right_comm]
      exact Nat.mul_le_mul_right b (hQ ▸ Nat.le_mul_of_pos_right _ (pow_pos W.succ_pos 2))
    generalize x.nodes T * 2 ^ x.suffix = r at hr ⊢
    have := Nat.mul_le_mul_left Q (show b * (2 + old) + old ≤ A by omega)
    have : r + r + r * old + old ≤ Q * (b * (2 + old) + old) := by
      nlinarith [Nat.mul_le_mul_right old hr, const old]
    omega
  · exact Nat.add_le_add (Nat.le_add_left _ _)
      ((const stride).trans (Nat.mul_le_mul_left Q (by omega)))
  · refine key (e := a₂) ?_ (by omega)
    calc _ ≤ 2 ^ T.degrees.headD T.port * T.portRate.den * (stride * (Q * P ^ 2)) +
          ports * (-T.portRate.num).toNat * (Q * old) := by gcongr
      _ = _ := by ring
  · refine key (e := a₃) ?_ (by omega)
    calc _ ≤ ports * T.portRate.num.toNat * (Q * old) +
          ports * T.portRate.den * (Q * T.portCharge) := by
          gcongr
          exact const _
      _ = _ := by ring

/-- For fixed block tables there is a constant `K` such that every frame `y` with `0 < y.n` asks
to fit at most `y.cursor.base + y.raw` plus `K` times its volume `y.n * 2 ^ y.suffix` times
`(y.cursor.widthBound + 1) ^ 2`, and the next cursor's base plus the raw refresh indices of `y`
are at most `y.cursor.base` plus `K` times its volume. -/
private theorem exists_frame_le :
    ∃ K, ∀ y : FrameLayout, 0 < y.n →
      frameBound T y ≤ y.cursor.base + y.raw +
          y.n * 2 ^ y.suffix * (y.cursor.widthBound + 1) ^ 2 * K ∧
        (y.nextCursor T).base + y.indexWords T ≤ y.cursor.base + y.n * 2 ^ y.suffix * K := by
  have next (y : FrameLayout) :
      (y.nextCursor T).base ≤ linkedAdvance T y.n y.suffix y.cursor.base := by
    have bases : T.nextBases y.n ≤ y.nodes T * 2 ^ T.port := by
      cases h : T.degrees <;> simp [BlockTables.nextBases, FrameLayout.nodes, h, beforeRefresh,
        Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)]
    have := Nat.mul_le_mul_right (2 ^ T.degrees.headD T.port) bases
    simp only [FrameLayout.nextCursor, FrameLayout.frontier, FrameLayout.work, FrameLayout.arena,
      linkedAdvance, linkedBase, entryCursor, workspace, NativeNextLabels.frontier,
      NativeNextLabels.scratchBase, NativeNextLabels.labelBase, NativeChildGraph.rawGraph,
      show beforeRefresh (T.degrees.headD T.port :: T.degrees.tail) y.n = y.nodes T from rfl]
    omega
  obtain ⟨A, hA⟩ := exists_scanBound_le T
  obtain ⟨R, hR⟩ := exists_roomBound_le T.grid T.port T.degrees.tail (T.degrees.headD T.port)
  let E := (T.grid.fieldFactor + 1) ^ T.degrees.length
  refine ⟨linkedBase T.port 0 T.degrees.tail 1 (T.degrees.headD T.port) (T.degrees.headD T.port)
    (Fintype.card D) 0 + beforeRefresh T.degrees.tail (2 ^ tagBits (2 ^ T.degrees.headD T.port)) *
    (2 ^ T.port * Fintype.card D) + R + (E + 1) ^ 2 * A + T.fieldGrowth, fun y pos => ?_⟩
  have words : y.indexWords T = y.n * 2 ^ y.suffix *
      (beforeRefresh T.degrees.tail (2 ^ tagBits (2 ^ T.degrees.headD T.port)) *
        (2 ^ T.port * Fintype.card D)) := by
    simp only [FrameLayout.indexWords, FrameLayout.nodes, beforeRefresh_scale]
    ring
  have mid : middleBound T y + 1 ≤ (E + 1) * (y.cursor.widthBound + 1) :=
    (Nat.add_le_add_left (Nat.le_add_left 1 _) _).trans_eq (Nat.succ_mul ..).symm
  have room := hR y.suffix y.n y.cursor pos
  have scan := hA y pos
  have nb := (next y).trans (linkedBase_le _ _ _ _ _ _ _ _ pos)
  have front := (y.frontier_le_nextCursor T).trans nb
  have maxima : (y.arena T).refreshArrays.maxima ≤ y.frontier T := y.arenaEnd_le_frontier T
  have base := y.base_le_frontier T
  have v1 : 1 ≤ y.n * 2 ^ y.suffix := Nat.mul_pos pos (Nat.two_pow_pos _)
  have W2 : 1 ≤ (y.cursor.widthBound + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  simp only [frameBound, max_le_iff]
  rw [words] at scan ⊢
  generalize y.n * 2 ^ y.suffix = v at *
  generalize y.cursor.widthBound + 1 = W at *
  generalize linkedBase T.port 0 T.degrees.tail 1 (T.degrees.headD T.port) (T.degrees.headD T.port)
    (Fintype.card D) 0 = u at *
  generalize beforeRefresh T.degrees.tail (2 ^ tagBits (2 ^ T.degrees.headD T.port)) *
    (2 ^ T.port * Fintype.card D) = w at *
  have hu := Nat.mul_le_mul_right u (Nat.le_mul_of_pos_right v W2)
  have hw := Nat.mul_le_mul_right w (Nat.le_mul_of_pos_right v W2)
  have hg : T.fieldGrowth * W ≤ v * W ^ 2 * T.fieldGrowth := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_right _
      ((Nat.le_self_pow two_ne_zero W).trans (Nat.le_mul_of_pos_left _ v1))
  have hA' : v * (middleBound T y + 1) ^ 2 * A ≤ v * W ^ 2 * ((E + 1) ^ 2 * A) :=
    calc _ ≤ v * ((E + 1) * W) ^ 2 * A := by gcongr
      _ = _ := by ring
  simp only [Nat.mul_add]
  omega

/-- **The table bound is affine in the input volume.** For fixed block tables there is a constant
`C` such that for an iteration of `depth` visits from `n > 0` bases, the cursor `c` and the raw
refresh index `raw`, `tableBound` is at most `c.base + raw` plus `C` times the input volume
`n * 2 ^ T.inputLanes suffix depth` times the square of
`(T.fieldGrowth + 1) ^ depth * (c.widthBound + 1)`. -/
theorem exists_tableBound_le :
    ∃ C, ∀ suffix shapes depth n c raw, 0 < n →
      tableBound T suffix shapes depth n c raw ≤
        c.base + raw + n * 2 ^ T.inputLanes suffix depth *
          ((T.fieldGrowth + 1) ^ depth * (c.widthBound + 1)) ^ 2 * C := by
  obtain ⟨K, hK⟩ := exists_frame_le T
  have step (suffix shapes depth : ℕ) : ∀ n c raw, 0 < n →
      tableBound T suffix shapes depth n c raw ≤ c.base + raw + n * 2 ^ T.inputLanes suffix depth *
        (depth + ((T.fieldGrowth + 1) ^ depth * (c.widthBound + 1)) ^ 2) * K := by
    induction depth with
    | zero => exact fun _ _ _ _ => Nat.zero_le _
    | succ k ih =>
      intro n c raw pos
      let y : FrameLayout := ⟨n, T.inputLanes suffix k, c, raw, shapes⟩
      obtain ⟨head, next⟩ := hK y pos
      have tail := ih (T.nextBases n) (y.nextCursor T) (raw + y.indexWords T)
        (pos.trans_le (T.le_nextBases n))
      have vol : T.nextBases n * 2 ^ T.inputLanes suffix k ≤ n * 2 ^ T.inputLanes suffix (k + 1) :=
        (Nat.le_mul_of_pos_right _ (divisor_pos _)).trans_eq (T.positions_eq n _).symm
      have vol' := (Nat.mul_le_mul_right (2 ^ T.inputLanes suffix k) (T.le_nextBases n)).trans vol
      have wide := (width_step_le (n := k) (w' := (y.nextCursor T).widthBound) le_rfl).2
      have h₁ := Nat.mul_le_mul_right K (Nat.mul_le_mul vol' ((Nat.pow_le_pow_left
        (Nat.le_mul_of_pos_left (c.widthBound + 1) (pow_pos T.fieldGrowth.add_one_pos (k + 1)))
          2).trans (Nat.le_add_left _ (k + 1))))
      generalize n * 2 ^ T.inputLanes suffix (k + 1) = V at vol vol' h₁ ⊢
      generalize (T.fieldGrowth + 1) ^ (k + 1) * (c.widthBound + 1) = M at wide h₁ ⊢
      have h₂ : T.nextBases n * 2 ^ T.inputLanes suffix k *
          (k + ((T.fieldGrowth + 1) ^ k * ((y.nextCursor T).widthBound + 1)) ^ 2) * K ≤
          V * (k + M ^ 2) * K := by gcongr
      have h₃ := Nat.mul_le_mul_right K vol'
      have e : V * (k + 1 + M ^ 2) * K = V * (k + M ^ 2) * K + V * K := by ring
      simp only [tableBound, y] at head next tail h₂ ⊢
      exact max_le (head.trans (by omega)) (tail.trans (by omega))
  have hd (depth w : ℕ) : depth ≤ ((T.fieldGrowth + 1) ^ depth * (w + 1)) ^ 2 :=
    Nat.lt_two_pow_self.le.trans ((Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.mul_pos
      (Nat.succ_pos _) (Nat.pow_pos (Nat.succ_pos _)))) _).trans
        ((Nat.le_mul_of_pos_right _ w.succ_pos).trans (Nat.le_self_pow two_ne_zero _)))
  refine ⟨2 * K, fun suffix shapes depth n c raw pos => (step suffix shapes depth n c raw pos).trans
    (Nat.add_le_add_left ((Nat.mul_le_mul_right K (Nat.mul_le_mul_left _
      (Nat.add_le_add_right (hd depth c.widthBound) _))).trans_eq (by ring)) _)⟩

end NativeDecidingGraph.Block

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable
