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
fit. On tables with divisor at least two and for `n > 0` bases, this file bounds it by the first
cursor's base, plus the first raw refresh index, plus a constant times the input volume
`n * 2 ^ T.inputLanes suffix depth` times the square of
`(T.fieldGrowth + 1) ^ depth * (c.widthBound + 1)`, which bounds every width bound along the
iteration. The constant depends only on the block tables.

Every frame of `NativeBlock.publicLayouts` has at most the input volume, and its two private tapes
end at or below the reservations `NativeBlock.guessSize` and `NativeBlock.indexSize`. The room of a
frame is affine in its volume by `NativeBlock.exists_roomBound_le`, its frontier stays below the
initial volume budget by `NativeBlock.nextCursor_base_le_of_mem_publicLayouts`, and the other
words of its refresh admission are at most its refresh maxima, plus the end of its raw refresh
indices, plus a constant times its volume times the square of its terminal width.

## Main results

* `NativeBlock.ranges_of_mem_publicLayouts`: every frame of `publicLayouts` has at most the input
  volume, its guess words and raw refresh indices end at or below the reservations, and it reads
  the given shape table.
* `NativeDecidingGraph.Block.exists_tableBound_le`: on tables with divisor at least two and for
  `n > 0` bases, `tableBound` is at most the first cursor's base, plus the first raw refresh
  index, plus a constant times the input volume times the square of the width bound.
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

open NativeBlock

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
  let a₁ := b * (2 + old) + old + stride + T.resolution + P + old
  let a₂ := 2 ^ T.degrees.headD T.port * T.portRate.den * (stride * P ^ 2) +
    ports * (-T.portRate.num).toNat * old
  let a₃ := ports * T.portRate.num.toNat * old + ports * T.portRate.den * T.portCharge
  refine ⟨a₁ + a₂ + a₃, fun x pos => ?_⟩
  have nodes : x.nodes T = x.n * b := beforeRefresh_scale ..
  generalize hW : middleBound T x = W
  generalize hQ : x.n * 2 ^ x.suffix * (W + 1) ^ 2 = Q
  have vol : 1 ≤ x.n * 2 ^ x.suffix := Nat.mul_pos pos (Nat.two_pow_pos _)
  have sq : W ^ 2 ≤ Q :=
    hQ ▸ (Nat.pow_le_pow_left W.le_succ 2).trans (Nat.le_mul_of_pos_left _ vol)
  have one : 1 ≤ Q := hQ ▸ Nat.mul_pos vol (pow_pos W.succ_pos 2)
  have vQ : x.n * 2 ^ x.suffix ≤ Q := hQ ▸ Nat.le_mul_of_pos_right _ (pow_pos W.succ_pos 2)
  have hr : x.nodes T * 2 ^ x.suffix ≤ Q * b := by
    rw [nodes, Nat.mul_right_comm]; exact Nat.mul_le_mul_right b vQ
  have key {y e : ℕ} (hy : y ≤ Q * e) (he : e ≤ a₁ + a₂ + a₃) :
      y ≤ Q * (a₁ + a₂ + a₃) :=
    hy.trans (Nat.mul_le_mul_left Q he)
  have const (e : ℕ) : e ≤ Q * e := Nat.le_mul_of_pos_left e one
  have oldW : old * W ^ 2 ≤ Q * old := by rw [Nat.mul_comm Q]; exact Nat.mul_le_mul_left _ sq
  have hb : (W + 1) * T.power + (W + 1) * Finset.univ.sup (fun z => (T.table z).bound) =
      (W + 1) * P := (Nat.mul_add ..).symm
  have bQ : (W + 1) * P ≤ Q * P := Nat.mul_le_mul_right P
    ((Nat.le_self_pow two_ne_zero _).trans (hQ ▸ Nat.le_mul_of_pos_left _ vol))
  have b2 : ((W + 1) * P) ^ 2 ≤ Q * P ^ 2 := by
    rw [mul_pow]; exact Nat.mul_le_mul_right _ (hQ ▸ Nat.le_mul_of_pos_left _ vol)
  simp only [scanBound, hW, hb, max_le_iff]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · change (x.arena T).refreshArrays.maxima + x.nodes T * 2 ^ x.suffix +
      x.nodes T * 2 ^ x.suffix + x.nodes T * 2 ^ x.suffix * old + old ≤ _
    generalize x.nodes T * 2 ^ x.suffix = r at hr ⊢
    have h := key (y := r + r + r * old + old) (e := b * (2 + old) + old)
      (by have := Nat.mul_le_mul_right old hr; have := const old; nlinarith) (by omega)
    omega
  · have h := key (const stride) (by omega)
    change x.raw + x.indexWords T + stride ≤ _
    omega
  · exact (key (const T.resolution) (by omega)).trans (Nat.le_add_left ..)
  · exact (key bQ (by omega)).trans (Nat.le_add_left ..)
  · exact (key oldW (by omega)).trans (Nat.le_add_left ..)
  · refine (key (e := a₂) ?_ (by omega)).trans (Nat.le_add_left ..)
    calc _ ≤ 2 ^ T.degrees.headD T.port * T.portRate.den * (stride * (Q * P ^ 2)) +
          ports * (-T.portRate.num).toNat * (Q * old) := by gcongr
      _ = _ := by ring
  · refine (key (e := a₃) ?_ (by omega)).trans (Nat.le_add_left ..)
    calc _ ≤ ports * T.portRate.num.toNat * (Q * old) +
          ports * T.portRate.den * (Q * T.portCharge) := by gcongr; exact const _
      _ = _ := by ring

/-- On tables with divisor at least two, every frame of `depth` successive visits from `n > 0`
bases and the cursor `c` asks to fit at most the first cursor's base, plus `raw`, plus a constant
times the input volume times the square of `(T.fieldGrowth + 1) ^ depth * (c.widthBound + 1)`. -/
private theorem exists_frameBound_le (factor : 2 ≤ divisor T.degrees) :
    ∃ C, ∀ {suffix shapes depth n raw : ℕ} {c : Cursor} {x : FrameLayout}, 0 < n →
      x ∈ publicLayouts T suffix shapes depth n c raw →
      frameBound T x ≤ c.base + raw + n * 2 ^ T.inputLanes suffix depth *
        ((T.fieldGrowth + 1) ^ depth * (c.widthBound + 1)) ^ 2 * C := by
  have ne : T.degrees ≠ [] := fun nil => by simp [nil, divisor] at factor
  obtain ⟨A, hA⟩ := exists_scanBound_le T
  obtain ⟨R, hR⟩ := exists_roomBound_le T.grid T.port T.degrees.tail (T.degrees.headD T.port)
  let E := (T.grid.fieldFactor + 1) ^ T.degrees.length
  let d := 16 * (T.degrees.map (2 ^ ·)).sum + Fintype.card D
  let u := linkedAdvance T 1 0 0
  refine ⟨u + d + R + (E + 1) ^ 2 * A + 1, fun {suffix shapes depth n raw c x} pos hx => ?_⟩
  obtain ⟨vol, -, indices, -⟩ := ranges_of_mem_publicLayouts T ne hx
  have xpos : 0 < x.n := by
    obtain ⟨i, -, -, hxn, -⟩ := exists_of_mem_publicLayouts T hx
    exact hxn ▸ pos.trans_le (T.le_outputBases i n)
  have vx : x.n * 2 ^ x.suffix ≤ n * 2 ^ T.inputLanes suffix depth :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Nat.two_pos
      (by rw [laneBits_eq]; exact Nat.le_add_left ..))).trans vol
  have widths := widthBound_le_of_mem_publicLayouts T hx
  have wx : x.cursor.widthBound + 1 ≤ (T.fieldGrowth + 1) ^ depth * (c.widthBound + 1) :=
    (Nat.le_mul_of_pos_left _ T.fieldGrowth.succ_pos).trans widths
  have grow : T.fieldGrowth * (x.cursor.widthBound + 1) ≤
      (T.fieldGrowth + 1) ^ depth * (c.widthBound + 1) :=
    (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans widths
  have front : x.frontier T ≤ c.base + n * 2 ^ T.inputLanes suffix depth * u :=
    (x.frontier_le_nextCursor T).trans ((Nat.le_add_right ..).trans
      (nextCursor_base_le_of_mem_publicLayouts T factor pos hx))
  have sizes : indexSize T suffix depth n ≤ n * 2 ^ T.inputLanes suffix depth * d :=
    (Nat.le_add_left ..).trans (selectionSize_le T suffix
      (fun _ hj => List.le_sum_of_mem (List.mem_map_of_mem hj)) factor depth n)
  have room := hR x.suffix x.n x.cursor xpos
  have scan := hA x xpos
  have mid :
      middleBound T x + 1 ≤ (E + 1) * ((T.fieldGrowth + 1) ^ depth * (c.widthBound + 1)) := by
    change E * (x.cursor.widthBound + 1) + 1 ≤ _
    have := Nat.mul_le_mul_left E wx
    rw [Nat.add_mul, Nat.one_mul]; omega
  have maxima : (x.arena T).refreshArrays.maxima ≤ x.frontier T := x.arenaEnd_le_frontier T
  have base := x.base_le_frontier T
  generalize n * 2 ^ T.inputLanes suffix depth = V at vx front sizes ⊢
  generalize (T.fieldGrowth + 1) ^ depth * (c.widthBound + 1) = M at wx grow mid ⊢
  have M1 : 1 ≤ M := (Nat.le_add_left ..).trans wx
  have VM : V ≤ V * M ^ 2 := Nat.le_mul_of_pos_right _ (pow_pos M1 2)
  have room' : x.n * 2 ^ x.suffix * (x.cursor.widthBound + 1) ^ 2 * R ≤ V * M ^ 2 * R := by
    gcongr
  have scan' : x.n * 2 ^ x.suffix * (middleBound T x + 1) ^ 2 * A ≤
      V * M ^ 2 * ((E + 1) ^ 2 * A) :=
    calc _ ≤ V * ((E + 1) * M) ^ 2 * A := by gcongr
      _ = _ := by ring
  have hu := Nat.mul_le_mul_right u VM
  have hd := Nat.mul_le_mul_right d VM
  have hM : M ≤ V * M ^ 2 := (Nat.le_self_pow two_ne_zero M).trans (Nat.le_mul_of_pos_left _
    ((Nat.mul_pos xpos (Nat.two_pow_pos _)).trans_le vx))
  have split : V * M ^ 2 * (u + d + R + (E + 1) ^ 2 * A + 1) =
      V * M ^ 2 * u + V * M ^ 2 * d + V * M ^ 2 * R + V * M ^ 2 * ((E + 1) ^ 2 * A) +
        V * M ^ 2 := by ring
  rw [split]
  simp only [frameBound, max_le_iff]
  omega

/-- `tableBound` is at most any bound on the `frameBound` of every frame of the iteration. -/
private theorem tableBound_le_of_frames {r shapes k n raw b : ℕ} {c : Cursor}
    (frames : ∀ x ∈ publicLayouts T r shapes k n c raw, frameBound T x ≤ b) :
    tableBound T r shapes k n c raw ≤ b := by
  induction k generalizing n c raw with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    exact max_le (frames _ List.mem_cons_self)
      (ih fun x hx => frames x (List.mem_cons_of_mem _ hx))

/-- **The table bound is affine in the input volume.** On tables with divisor at least two there
is a constant `C` such that for an iteration of `depth` visits from `n > 0` bases, the cursor `c`
and the raw refresh index `raw`, `tableBound` is at most `c.base + raw` plus `C` times the input
volume `n * 2 ^ T.inputLanes suffix depth` times the square of
`(T.fieldGrowth + 1) ^ depth * (c.widthBound + 1)`. -/
theorem exists_tableBound_le (factor : 2 ≤ divisor T.degrees) :
    ∃ C, ∀ suffix shapes depth n c raw, 0 < n →
      tableBound T suffix shapes depth n c raw ≤
        c.base + raw + n * 2 ^ T.inputLanes suffix depth *
          ((T.fieldGrowth + 1) ^ depth * (c.widthBound + 1)) ^ 2 * C := by
  obtain ⟨C, hC⟩ := exists_frameBound_le T factor
  exact ⟨C, fun _ _ _ _ _ _ pos => tableBound_le_of_frames T fun _ hx => hC pos hx⟩

end NativeDecidingGraph.Block

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable
