/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryLayoutHistory
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDecisionIteration

/-!
# Layout stages of a decided iteration

When the table driver of `NativeDecisionIteration` accepts an iteration, every shrinking level
of every block leaves its selected supply widths in the motif rows of that level's arena
(`NativeDecidingGraph.Block.IterationRetained`). The addresses of these rows depend only on the
public numbers of the iteration. This file lists them, one `(first row, motif count)` pair per
shrinking stage, and shows that the retained memory holds, at these addresses, bounded widths
whose cheaper layouts are the layout bits of the iteration. These are the row and width premises
of `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.LayoutScan.exec`, and the layouts it
returns.

It also bounds the stage table: the widths grow by at most a factor `T.fieldGrowth + 1` per
block, the motif counts sum to at most a fixed multiple of the number of input positions, and
each stage's rows end before the routes of its block's terminal arena.

## Main definitions

* `NativeDecidingGraph.Block.blockLayoutStages`, `NativeDecidingGraph.Block.iterationLayoutStages`:
  the stage tables of one block and of a whole iteration.
* `NativeDecidingGraph.Block.iterationMaxWidth`: the largest width bound among the stages of an
  iteration.
* `NativeDecidingGraph.Block.StageRows`: memory holds, at the stages of a table, widths at most
  `W` whose cheaper layouts are the expected bits.
* `NativeDecidingGraph.Block.blockMotifUnit`: the motif count of one block per input position.

## Main results

* `NativeDecidingGraph.Block.iteration_stageRows`: retained iteration memory satisfies
  `StageRows` for the iteration's stage table, with the iteration's layout bits.
* `NativeDecidingGraph.Block.iterationMaxWidth_le`: the width bound grows at most by a factor
  `T.fieldGrowth + 1` per block.
* `NativeDecidingGraph.Block.iterationLayoutStages_motifs_sum_le`: the motif counts of an
  iteration sum to at most the number of input positions times `blockMotifUnit`.
* `NativeDecidingGraph.Block.blockLayoutStages_end_le`: every stage row of a block ends before
  the routes of the block's terminal arena.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block

open Geometry SixPartyLayout ShrinkVertexStep NativeBlock

/-! ### Stage tables and width bounds -/

/-- The stage table of one block entered by `n` bases at cursor `c`, for the shrinking degrees
`js`: for each shrinking level, the first word of the supply rows of its arena and the number of
motifs. The cursor advances with width growth `factor`. -/
def blockLayoutStages (factor port suffix : ℕ) : List ℕ → ℕ → Cursor → List (ℕ × ℕ)
  | [], _, _ => []
  | j :: js, n, c =>
    let a := arena n j (laneBits port suffix js) (2 ^ js.headD port) c.base
    (a.desc + a.motifs * 4, a.motifs) ::
      blockLayoutStages factor port suffix js (n * 2 ^ tagBits (2 ^ j))
        (advance factor c n j (js.headD port) (laneBits port suffix js.tail))

/-- The largest width bound `(c.widthBound + 1) * factor` among the levels of one block. -/
private def blockMaxWidth (factor port suffix : ℕ) : List ℕ → ℕ → Cursor → ℕ
  | [], _, _ => 0
  | j :: js, n, c =>
    max ((c.widthBound + 1) * factor)
      (blockMaxWidth factor port suffix js (n * 2 ^ tagBits (2 ^ j))
        (advance factor c n j (js.headD port) (laneBits port suffix js.tail)))

private theorem length_blockLayoutStages (factor port suffix : ℕ) :
    ∀ (js : List ℕ) (n : ℕ) (c : Cursor),
      (blockLayoutStages factor port suffix js n c).length = js.length
  | [], _, _ => rfl
  | j :: js, n, c => by
    simp [blockLayoutStages, length_blockLayoutStages factor port suffix js]

variable {K D : Type} [Fintype D]

/-- The stage table of an iteration of `depth` blocks with `r` final lanes whose first block
is entered by `n` bases at cursor `c`: the stage tables of its blocks in order, each block at the
next cursor of the previous block's frame. The next cursor does not depend on the frame's refresh
index or shape table, so the frame takes zero for both. -/
@[expose] def iterationLayoutStages (T : BlockTables K D) (r : ℕ) :
    (depth n : ℕ) → Cursor → List (ℕ × ℕ)
  | 0, _, _ => []
  | k + 1, n, c =>
    let f : FrameLayout := ⟨n, T.inputLanes r k, c, 0, 0⟩
    blockLayoutStages T.grid.fieldFactor T.port f.suffix T.degrees n c ++
      iterationLayoutStages T r k (T.nextBases n) (f.nextCursor T)

/-- The largest width bound among the shrinking levels of an iteration of `depth` blocks, with
the frames of `iterationLayoutStages`. -/
def iterationMaxWidth (T : BlockTables K D) (r : ℕ) : (depth n : ℕ) → Cursor → ℕ
  | 0, _, _ => 0
  | k + 1, n, c =>
    let f : FrameLayout := ⟨n, T.inputLanes r k, c, 0, 0⟩
    max (blockMaxWidth T.grid.fieldFactor T.port f.suffix T.degrees n c)
      (iterationMaxWidth T r k (T.nextBases n) (f.nextCursor T))

/-- An iteration of `depth` blocks has one stage per shrinking degree of each block. -/
theorem length_iterationLayoutStages (T : BlockTables K D) (r : ℕ) :
    ∀ (depth n : ℕ) (c : Cursor),
      (iterationLayoutStages T r depth n c).length = depth * T.degrees.length
  | 0, _, _ => by simp [iterationLayoutStages]
  | k + 1, n, c => by
    simp only [iterationLayoutStages, List.length_append, length_blockLayoutStages,
      length_iterationLayoutStages T r k]
    ring

private theorem maxWidth_step_le {F n w a b w' : ℕ}
    (ha : a ≤ F * (w + 1)) (hb : b ≤ (F + 1) ^ n * (w' + 1)) (hw : w' ≤ F * (w + 1)) :
    max a b ≤ (F + 1) ^ (n + 1) * (w + 1) := by
  refine max_le (ha.trans (Nat.mul_le_mul_right _ ?_)) (hb.trans ?_)
  · exact (Nat.le_succ F).trans (by
      simpa using Nat.pow_le_pow_right (Nat.succ_pos F) (Nat.succ_pos n))
  · calc (F + 1) ^ n * (w' + 1)
        ≤ (F + 1) ^ n * ((F + 1) * (w + 1)) := Nat.mul_le_mul_left _ (by nlinarith)
      _ = (F + 1) ^ (n + 1) * (w + 1) := by rw [pow_succ]; ring

private theorem blockMaxWidth_le (factor port suffix : ℕ) :
    ∀ (js : List ℕ) (n : ℕ) (c : Cursor),
      blockMaxWidth factor port suffix js n c ≤ (factor + 1) ^ js.length * (c.widthBound + 1)
  | [], _, _ => Nat.zero_le _
  | j :: js, n, c =>
    maxWidth_step_le (Nat.mul_comm ..).le
      (blockMaxWidth_le factor port suffix js (n * 2 ^ tagBits (2 ^ j))
        (advance factor c n j (js.headD port) (laneBits port suffix js.tail)))
      (Nat.mul_comm ..).le

/-- The width bound of an iteration of `depth` blocks grows by at most a factor
`T.fieldGrowth + 1` per block over the incoming bound `c.widthBound + 1`. -/
theorem iterationMaxWidth_le (T : BlockTables K D) (r : ℕ) :
    ∀ (depth n : ℕ) (c : Cursor),
      iterationMaxWidth T r depth n c ≤ (T.fieldGrowth + 1) ^ depth * (c.widthBound + 1)
  | 0, _, _ => Nat.zero_le _
  | k + 1, n, c => by
    let f : FrameLayout := ⟨n, T.inputLanes r k, c, 0, 0⟩
    exact maxWidth_step_le
      ((blockMaxWidth_le T.grid.fieldFactor T.port f.suffix T.degrees n c).trans
        (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))))
      (iterationMaxWidth_le T r k (T.nextBases n) (f.nextCursor T)) le_rfl

/-! ### Retained rows at the stages -/

/-- Memory `mem` holds, at every stage `(first row, motif count)` of `stages`, one eight-word
row of supply widths per motif, in `supplyOrder`. The widths are at most `W`, and the cheaper
layouts of the stages, in order, are `expected`. -/
@[expose] def StageRows (stages : List (ℕ × ℕ)) (W : ℕ) (expected : List Bool) (mem : ℕ → ℕ) :
    Prop :=
  ∃ widths : (m : Fin stages.length) → Fin stages[m.val].2 → Supply → ℕ,
    (∀ (m : Fin stages.length) (i : Fin stages[m.val].2) (j : Fin 8),
      mem (stages[m.val].1 + 8 * i.val + j.val) = widths m i (supplyOrder j)) ∧
    (∀ m i e, widths m i e ≤ W) ∧
    List.ofFn (fun m : Fin stages.length => cheaperLayout (widths m)) = expected

private theorem stageRows_mono_W {stages : List (ℕ × ℕ)} {W₁ W₂ : ℕ} {expected : List Bool}
    {mem : ℕ → ℕ} (h : StageRows stages W₁ expected mem) (hle : W₁ ≤ W₂) :
    StageRows stages W₂ expected mem :=
  h.imp fun _ ⟨hMem, hBnd, hLay⟩ => ⟨hMem, fun m i e => (hBnd m i e).trans hle, hLay⟩

private theorem stageRows_nil (W : ℕ) (mem : ℕ → ℕ) : StageRows [] W [] mem :=
  ⟨fun m => (Nat.not_lt_zero _ m.isLt).elim, fun m => (Nat.not_lt_zero _ m.isLt).elim,
    fun m => (Nat.not_lt_zero _ m.isLt).elim, rfl⟩

private theorem stageRows_cons {wb motifs W : ℕ} {rest : List (ℕ × ℕ)} {b : Bool} {bs : List Bool}
    {mem : ℕ → ℕ} (w0 : Fin motifs → Supply → ℕ)
    (hMem0 : ∀ (i : Fin motifs) (j : Fin 8),
      mem (wb + 8 * i.val + j.val) = w0 i (supplyOrder j))
    (hBnd0 : ∀ i e, w0 i e ≤ W) (hLay0 : cheaperLayout w0 = b)
    (hRest : StageRows rest W bs mem) :
    StageRows ((wb, motifs) :: rest) W (b :: bs) mem := by
  obtain ⟨wR, hMemR, hBndR, hLayR⟩ := hRest
  refine ⟨fun | ⟨0, _⟩ => w0 | ⟨k + 1, hk⟩ => wR ⟨k, Nat.lt_of_succ_lt_succ hk⟩,
    fun | ⟨0, _⟩ => hMem0 | ⟨k + 1, hk⟩ => hMemR ⟨k, Nat.lt_of_succ_lt_succ hk⟩,
    fun | ⟨0, _⟩ => hBnd0 | ⟨k + 1, hk⟩ => hBndR ⟨k, Nat.lt_of_succ_lt_succ hk⟩, ?_⟩
  rw [List.ofFn_succ]
  exact congrArg₂ List.cons hLay0 hLayR

private theorem stageRows_append {s₁ s₂ : List (ℕ × ℕ)} {W : ℕ} {e₁ e₂ : List Bool}
    {mem : ℕ → ℕ} (h₁ : StageRows s₁ W e₁ mem) (h₂ : StageRows s₂ W e₂ mem) :
    StageRows (s₁ ++ s₂) W (e₁ ++ e₂) mem := by
  induction s₁ generalizing e₁ with
  | nil =>
    obtain ⟨_, _, _, rfl⟩ := h₁
    simpa using h₂
  | cons p s₁ ih =>
    obtain ⟨w, hMem, hBnd, rfl⟩ := h₁
    simp only [List.ofFn_succ, List.cons_append]
    exact stageRows_cons (w ⟨0, Nat.zero_lt_succ _⟩) (hMem ⟨0, Nat.zero_lt_succ _⟩)
      (hBnd ⟨0, Nat.zero_lt_succ _⟩) rfl
      (ih ⟨fun m => w m.succ, fun m => hMem m.succ, fun m => hBnd m.succ, rfl⟩)

private theorem retained_stageRows [CommSemiring K] (S : ShrinkGrid K)
    (port suffix : ℕ) :
    ∀ {js : List ℕ} {n : ℕ} {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
      {Z : Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
      (h : ShrinkVertexHistory port suffix js A Z) (N : A.Network K) (M : Z.Network K)
      (c : Cursor) (mem : ℕ → ℕ),
      Retained S h N M c mem →
      StageRows (blockLayoutStages S.fieldFactor port suffix js n c)
        (blockMaxWidth S.fieldFactor port suffix js n c) h.layouts mem
  | [], _, _, _, .nil _, _, _, _, _, _ => stageRows_nil 0 _
  | j :: js, n, _, _, .cons step after, N, M, c, mem, hRet => by
    obtain ⟨term, hLay, hBnd, hRows, hAfter⟩ := hRet
    let a := arena n j (laneBits port suffix js) (2 ^ js.headD port) c.base
    exact stageRows_cons (fun i : Fin a.motifs => term.width (step.motifAt i))
      (fun i col => by simpa only [Nat.mul_comm 8 i.val] using hRows.supply i col)
      (fun _ e => (hBnd _ e).trans (le_max_left _ _))
      ((cheaperLayout_comp_equiv step.motifAt term.width).trans hLay.symm)
      (stageRows_mono_W (retained_stageRows S port suffix after
        (step.outputNumbering.network term.network) M
        (advance S.fieldFactor c n j (js.headD port) (laneBits port suffix js.tail)) mem hAfter)
        (le_max_right _ _))

/-- Memory that retains the shrinking rows of an iteration history (`IterationRetained`)
satisfies `StageRows` for the iteration's stage table, with width bound `iterationMaxWidth` and
the flattened layout bits of the history. -/
theorem iteration_stageRows [CommSemiring K] [DecidableEq D]
    (T : BlockTables K D) (v : T.Valid) (r : ℕ) (mem : ℕ → ℕ) :
    ∀ {depth n : ℕ} {L : Level n (2 ^ T.degrees.headD T.port) (T.inputLanes r depth)}
      {F : Level (T.outputBases depth n) (2 ^ T.degrees.headD T.port) r}
      (path : BlockTables.VertexIteration T r depth L F) (N : L.Network K) (M : F.Network K)
      (c : Cursor), IterationRetained T v r mem path N M c →
      StageRows (iterationLayoutStages T r depth n c) (iterationMaxWidth T r depth n c)
        path.layouts.flatten mem
  | 0, _, _, _, .nil _, _, _, _, _ => stageRows_nil 0 _
  | k + 1, n, _, _, .cons block rest, N, M, c, retained => by
    let f : FrameLayout := ⟨n, T.inputLanes r k, c, 0, 0⟩
    obtain ⟨H, chosen, head, tail⟩ := retained
    have first :=
      retained_stageRows T.grid T.port f.suffix block.shrinking N chosen.middle c mem head
    have later := iteration_stageRows T v r mem rest H M (f.nextCursor T) tail
    exact stageRows_append (stageRows_mono_W first (le_max_left _ _))
      (stageRows_mono_W later (le_max_right _ _))

/-! ### Motif counts and row ends -/

/-- The motif count of the stages of one block with shrinking degrees `js`, per base and per value
of the `suffix` remaining lanes: a block entered by `n` bases with `suffix` lanes left has at most
`n * 2 ^ suffix * blockMotifUnit port js` motifs. -/
def blockMotifUnit (port : ℕ) : List ℕ → ℕ
  | [] => 0
  | j :: js =>
      2 ^ j * 2 ^ tagBits (2 ^ j) * 2 ^ laneBits port 0 js * (3 * quarter (2 ^ j)) +
        2 ^ tagBits (2 ^ j) * blockMotifUnit port js

private theorem blockLayoutStages_motifs_sum_le (factor port suffix : ℕ) :
    ∀ (js : List ℕ) (n : ℕ) (c : Cursor),
      ((blockLayoutStages factor port suffix js n c).map Prod.snd).sum ≤
        n * 2 ^ suffix * blockMotifUnit port js
  | [], _, _ => by simp [blockLayoutStages, blockMotifUnit]
  | j :: js, n, c => by
    simp only [blockLayoutStages, List.map_cons, List.sum_cons, blockMotifUnit, arena, bundleCount]
    rw [laneBits_eq port suffix js, pow_add]
    have ih := blockLayoutStages_motifs_sum_le factor port suffix js (n * 2 ^ tagBits (2 ^ j))
      (advance factor c n j (js.headD port) (laneBits port suffix js.tail))
    linarith [ih]

private theorem motifs_sum_le_of_two_le (T : BlockTables K D) (r : ℕ)
    (divide : 2 ≤ divisor T.degrees) : ∀ (depth n : ℕ) (c : Cursor),
      ((iterationLayoutStages T r depth n c).map Prod.snd).sum ≤
        n * 2 ^ T.inputLanes r depth * blockMotifUnit T.port T.degrees
  | 0, _, _ => by simp [iterationLayoutStages]
  | k + 1, n, c => by
    let f : FrameLayout := ⟨n, T.inputLanes r k, c, 0, 0⟩
    simp only [iterationLayoutStages, List.map_append, List.sum_append]
    have hHead := (blockLayoutStages_motifs_sum_le T.grid.fieldFactor T.port f.suffix T.degrees
      n c).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (T.le_nextBases n)))
    have hTail := motifs_sum_le_of_two_le T r divide k (T.nextBases n) (f.nextCursor T)
    have hSize : n * 2 ^ T.inputLanes r (k + 1) =
        T.nextBases n * 2 ^ f.suffix * divisor T.degrees := T.positions_eq n f.suffix
    have hDiv : 2 * (T.nextBases n * 2 ^ f.suffix) ≤ n * 2 ^ T.inputLanes r (k + 1) := by
      rw [hSize, Nat.mul_comm 2]; exact Nat.mul_le_mul_left _ divide
    nlinarith only [hHead, hTail, hDiv]

/-- The motif counts of the stages of an iteration of `depth` blocks sum to at most the number
of input positions, `n * 2 ^ T.inputLanes r depth`, times `blockMotifUnit`. -/
theorem iterationLayoutStages_motifs_sum_le (T : BlockTables K D) (r depth n : ℕ) (c : Cursor) :
    ((iterationLayoutStages T r depth n c).map Prod.snd).sum ≤
      n * 2 ^ T.inputLanes r depth * blockMotifUnit T.port T.degrees := by
  cases degrees : T.degrees with
  | nil =>
    have empty := length_iterationLayoutStages T r depth n c
    rw [degrees, List.length_nil, Nat.mul_zero, List.length_eq_zero_iff] at empty
    simp [empty]
  | cons j js =>
    rw [← degrees]
    refine motifs_sum_le_of_two_le T r ?_ depth n c
    rw [degrees, divisor]
    exact le_mul_of_le_of_one_le (le_mul_of_le_of_one_le (Nat.le_self_pow (by omega) 2)
      Nat.one_le_two_pow) (divisor_pos js)

private theorem arena_supply_end_le_routes (n j r out base : ℕ) :
    let a := arena n j r out base
    a.desc + a.motifs * 4 + 8 * a.motifs ≤ a.routes := by
  dsimp only [arena, NativeChildDartTable.dartBase, NativeChildRankProducer.rankBase]
  omega

/-- Every stage row of a block with first degree `j` ends at or before the routes of the
block's terminal arena. -/
theorem blockLayoutStages_end_le (factor port suffix : ℕ) :
    ∀ (js : List ℕ) (j n : ℕ) (c : Cursor) (p : ℕ × ℕ),
      p ∈ blockLayoutStages factor port suffix (j :: js) n c →
      p.1 + 8 * p.2 ≤ (TerminalArena.finalArena port suffix js n j c.base).routes
  | [], j, n, c, p, hp => by
    simp only [blockLayoutStages, List.mem_singleton] at hp
    rcases hp with rfl
    exact arena_supply_end_le_routes n j (laneBits port suffix []) (2 ^ port) c.base
  | next :: js, j, n, c, p, hp => by
    rw [blockLayoutStages, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact (arena_supply_end_le_routes n j (laneBits port suffix (next :: js)) (2 ^ next) c.base)
        |>.trans ((Nat.le_add_right ..).trans
          ((TerminalArena.tapes_before_advance n j next (laneBits port suffix js) c.base).trans
            (by
              obtain ⟨-, sep, low⟩ := TerminalArena.final_layout port suffix js
                (n * 2 ^ tagBits (2 ^ j)) next
                (advance factor c n j next (laneBits port suffix js)).base
              exact low.trans ((Nat.le_add_right _ _).trans sep.le))))
    · exact blockLayoutStages_end_le factor port suffix js next _ _ p hp

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block
