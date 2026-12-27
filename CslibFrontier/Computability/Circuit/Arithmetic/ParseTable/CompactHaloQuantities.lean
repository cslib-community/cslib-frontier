/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompactRefreshRegisters
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompactShrinkHistoryRegs
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalDecodePairs
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalDecodeQuantities

/-!
# Compact registers for the halo quantities of a selected iteration

A terminal position `x` of a selected iteration (`NativeOwnerSchedule.SelectedBlocks`) reads the
halo quantities `history.quantities e ∅ {x}` (`BlockTables.HaloQuantity`): the words of its
guess tape, and the widths of numbered arcs at the stages of its blocks. This file compiles them
into one program of `Recipe.CompactReg` instructions whose instruction count does not depend on
the widths. A word is read off the guess bits of the halo; the width of an input arc is a
constant; the width after a shrinking step is computed by `ShrinkVertexHistory.emitStepWidth`,
and the width after a refresh by `RefreshNumbering.emitRestoredArcWidth`, from the registers of
the quantities it depends on (`BlockTables.VertexIteration.deps`). The quantities are listed in
rank order (`BlockTables.VertexIteration.pairwise_quantities`), so each dependency is emitted
before its use.

When the input widths are at most `W` and the tape words fit the public widths from `Wd`, every
stage width is at most `T.fieldGrowth ^ k * (W + 1)` and every word is below
`2 ^ (stageBits T.fieldGrowth Wd + k * ⌈log₂ (T.fieldGrowth + 1)⌉)`. Under a register cap of at
least `qtyCeiling T k W Wd`, every register of the program holds the value of its quantity.

## Main definitions

* `BlockTables.VertexIteration.emitPosWidth`: the registers of a stage width past the input.
* `BlockTables.VertexIteration.compileQuantities`: the program for the halo quantities of a
  terminal position, with the register of each quantity.
* `qtyCeiling`: the register cap under which that program is exact.

## Main results

* `NativeOwnerSchedule.SelectedBlocks.widthAt_le`, `BlockTables.tapeWord_lt_of_tapeFits`: every
  stage width and every tape word of a selected iteration is bounded independently of the
  networks.
* `BlockTables.VertexIteration.emitPosWidth_sound`: the register of a stage width holds it when
  the registers of its dependencies hold theirs.
* `BlockTables.VertexIteration.emitPosWidth_sound_zero`: at the first stage of a later block, the
  same with a bound on the width alone.
* `BlockTables.VertexIteration.runCompactRegs_compileQuantities`: every halo quantity of the
  terminal position is held in its register.
* `BlockTables.VertexIteration.length_compileQuantities_le`: the program has at most five
  registers per quantity, plus one.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open Recipe Geometry PortRefresh
open Turing.MultiTapeTM (listMax le_listMax listMax_le)
open NativeOwnerSchedule PlacementTable.NativeBlock BlockTables

/-! ### Stage degrees -/

/-- The largest `quarter (2 ^ j)` over the degree exponents `js`, and `0` for no degrees. -/
def maxStageDeg (js : List ℕ) : ℕ :=
  listMax (fun j => quarter (2 ^ j)) js

/-- The quarter of every degree of the schedule is at most `maxStageDeg`. -/
theorem quarter_le_maxStageDeg {j : ℕ} {js : List ℕ} (h : j ∈ js) :
    quarter (2 ^ j) ≤ maxStageDeg js :=
  le_listMax (f := fun j => quarter (2 ^ j)) h

/-- `maxStageDeg` grows with the schedule. -/
theorem maxStageDeg_tail_le (j : ℕ) (js : List ℕ) :
    maxStageDeg js ≤ maxStageDeg (j :: js) :=
  listMax_le fun _ hi => le_listMax (f := fun j => quarter (2 ^ j)) (List.mem_cons_of_mem j hi)

/-! ### Uniform bounds on stage widths and tape words -/

/-- Every stage width plus one of a selected iteration is at most
`B.fieldGrowth ^ k * (W + 1)` when the input widths are at most `W`. -/
private theorem NativeOwnerSchedule.SelectedBlocks.widthAt_add_one_le {K D : Type}
    [CommSemiring K] [Fintype D] [DecidableEq D] {B : BlockTables K D} {valid : B.Valid}
    {r : ℕ} :
    ∀ {k n : ℕ} {A : Level n (2 ^ B.degrees.headD B.port) (B.inputLanes r k)}
      {F : Level (B.outputBases k n) (2 ^ B.degrees.headD B.port) r}
      {history : VertexIteration B r k A F}
      {input : A.Network K} {output : F.Network K} {tape : B.IterationTape r k n}
      (sel : SelectedBlocks valid r history input output tape) {W : ℕ},
      (∀ a, input.width a ≤ W) → ∀ b s a, sel.widthAt b s a + 1 ≤ B.fieldGrowth ^ k * (W + 1)
  | 0, _, _, _, _, input, _, _, .nil .., W, hW, b, s, a => by
    simp only [SelectedBlocks.widthAt, pow_zero, one_mul]
    apply Nat.succ_le_succ
    split
    exacts [widthNum_le hW a, Nat.zero_le _]
  | k + 1, n, A, F, _, input, output, tape,
      .cons (mid := mid) choice words shrinking later, W, hW, b, s, a => by
    have hpos : 0 < B.fieldGrowth := Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (Nat.succ_pos _))
    rcases b with _ | b
    · have hle : (B.grid.fieldFactor + 1) ^ B.degrees.length ≤ B.fieldGrowth :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      exact (shrinking.widthAt_add_one_le hW s a).trans
        (Nat.mul_le_mul_right _ (hle.trans (Nat.le_self_pow (Nat.succ_ne_zero k) _)))
    · have hW1 (arc) : mid.width arc ≤ B.fieldGrowth * (W + 1) - 1 :=
        Nat.le_sub_one_of_lt (choice.growth W hW arc)
      have ih := widthAt_add_one_le later hW1 b s a
      rw [Nat.sub_add_cancel (Nat.mul_pos hpos (Nat.succ_pos W))] at ih
      rwa [pow_succ, Nat.mul_assoc]

/-- **Stage widths of a selected iteration.** If the input widths are at most `W`, every stage
width of a selected iteration of `k` blocks is at most `B.fieldGrowth ^ k * (W + 1)`. -/
theorem NativeOwnerSchedule.SelectedBlocks.widthAt_le {K D : Type} [CommSemiring K] [Fintype D]
    [DecidableEq D] {B : BlockTables K D} {valid : B.Valid} {r k n : ℕ}
    {A : Level n (2 ^ B.degrees.headD B.port) (B.inputLanes r k)}
    {F : Level (B.outputBases k n) (2 ^ B.degrees.headD B.port) r}
    {history : VertexIteration B r k A F} {input : A.Network K} {output : F.Network K}
    {tape : B.IterationTape r k n} (sel : SelectedBlocks valid r history input output tape)
    {W : ℕ} (hW : ∀ a, input.width a ≤ W) (b s a : ℕ) :
    sel.widthAt b s a ≤ B.fieldGrowth ^ k * (W + 1) :=
  Nat.le_of_succ_le (sel.widthAt_add_one_le hW b s a)

/-- **Tape words of a fitting tape.** Every word of a tape of `k` blocks whose blocks fit the
public widths from `Wd` under growth `growth` (`TapeFits`) is below
`2 ^ (stageBits growth Wd + k * ⌈log₂ (growth + 1)⌉)`. -/
theorem BlockTables.tapeWord_lt_of_tapeFits {K D : Type} [Fintype D]
    {T : BlockTables K D} {e : D ≃ Fin (Fintype.card D)} {growth r : ℕ} :
    ∀ {k n Wd : ℕ} {tape : T.IterationTape r k n},
      TapeFits T e growth r k n Wd tape →
      ∀ q : T.IterationWord r k n,
        tapeWord e tape q < 2 ^ (stageBits growth Wd + k * Nat.clog 2 (growth + 1))
  | 0, _, _, _, _, q => (q : Empty).elim
  | _ + 1, _, _, _, hfits, .inl i =>
    (hfits.1 i).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  | k + 1, _, Wd, _, hfits, .inr q =>
    (tapeWord_lt_of_tapeFits hfits.2 q).trans_le <| Nat.pow_le_pow_right (by decide) <| by
      have := stageBits_next growth Wd
      rw [Nat.add_mul, Nat.one_mul]
      omega

/-! ### The register cap -/

/-- The factor, depending only on `T`, by which `qtyCeiling` scales the sum of the stage-width
bound and the tape-word bound, plus one. -/
def qtyValFactor {K D : Type} [Fintype D] (T : BlockTables K D) : ℕ :=
  (maxStageDeg T.degrees + 1) * (T.grid.power + 1)

/-- **The register cap of the halo quantities** of a selected iteration of `k` blocks with input
widths at most `W` and public widths from `Wd`: `qtyValFactor T` times the sum of the bound on
the stage widths, the bound on the tape words, and one. -/
@[expose] def qtyCeiling {K D : Type} [Fintype D] (T : BlockTables K D) (k W Wd : ℕ) : ℕ :=
  qtyValFactor T * (T.fieldGrowth ^ k * (W + 1) +
    2 ^ (stageBits T.fieldGrowth Wd + k * Nat.clog 2 (T.fieldGrowth + 1)) + 1)

/-- The bounds on the stage widths and on the tape words are at most `qtyCeiling`. -/
theorem max_le_qtyCeiling {K D : Type} [Fintype D] (T : BlockTables K D) (k W Wd : ℕ) :
    max (T.fieldGrowth ^ k * (W + 1))
        (2 ^ (stageBits T.fieldGrowth Wd + k * Nat.clog 2 (T.fieldGrowth + 1))) ≤
      qtyCeiling T k W Wd := by
  have hpos : 1 ≤ qtyValFactor T := by
    unfold qtyValFactor
    exact Nat.mul_pos (Nat.succ_pos _) (by omega)
  unfold qtyCeiling
  exact (max_le (Nat.le_add_right ..) (Nat.le_add_left ..)).trans
    ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ hpos))

/-! ### Width emissions -/

/-- An emission extends the program by at most five registers and returns a register of the
extended program. -/
private structure WidthEmission (prog : List CompactReg) (out : ℕ × List CompactReg) : Prop where
  isPrefix : prog <+: out.2
  index_lt : out.1 < out.2.length
  length_le : out.2.length ≤ prog.length + 5

private theorem WidthEmission.single (prog : List CompactReg) (reg : CompactReg) :
    WidthEmission prog (emitReg prog reg) :=
  ⟨emitReg_prefix .., emitReg_lt .., by simp [emitReg]⟩

private theorem RefreshNumbering.emitRestoredArcWidth_spec {D : Type} {n p r d₀ pad : ℕ}
    (L : Level n (2 ^ p) (p + r)) (ports : RotationMap (Fin (2 ^ p)) D)
    (hn : 2 ≤ 2 ^ p) (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin d₀)
    (res power : ℕ) (arc : Arc (n * 2 ^ p) d₀ r) (midReg : Arc n (2 ^ p) (p + r) → ℕ)
    (refWordReg : (Fin n × BitString r) → Fin (2 ^ p) → D → ℕ) (prog : List CompactReg) :
    WidthEmission prog
      (RefreshNumbering.emitRestoredArcWidth L ports hn nl slots res power arc midReg refWordReg
        prog) := by
  unfold RefreshNumbering.emitRestoredArcWidth
  rcases (RefreshNumbering.output L ports hn nl slots).edges.symm arc with ⟨_, ⟨⟩ | _ | _⟩
  exacts [WidthEmission.single .., ⟨(emitReg_prefix ..).trans (emitReg_prefix ..), emitReg_lt ..,
    by simp [RefreshNumbering.emitRegionCopies, emitReg]⟩, WidthEmission.single ..]

/-! ### Stage widths past the input -/

namespace BlockTables

variable {K D : Type} [Fintype D] {T : BlockTables K D} (e : D ≃ Fin (Fintype.card D)) {r : ℕ}

/-- Emit the width of the arc numbered `a` at stage `(b, s)` of `history`, reading the register
of each halo quantity from `qMap`. A step of the first block's shrinking history uses
`ShrinkVertexHistory.emitStepWidth`, and its refresh `RefreshNumbering.emitRestoredArcWidth`;
later blocks are reached by lifting their quantities (`HaloQuantity.lift`). Stage `(0, 0)`, an arc
number out of range and a stage past the last block get the constant `0`. -/
@[expose] noncomputable def VertexIteration.emitPosWidth :
    {k n : ℕ} → {L : Level n (2 ^ T.degrees.headD T.port) (T.inputLanes r k)} →
    {F : Level (T.outputBases k n) (2 ^ T.degrees.headD T.port) r} →
    (history : VertexIteration T r k L F) →
    (b s a : ℕ) → (qMap : T.HaloQuantity r k n → ℕ) →
    List CompactReg → ℕ × List CompactReg
  | 0, _, _, _, .nil _, _, _, _, _, prog => emitReg prog (.const 0)
  | _ + 1, _, _, _, .cons _ _, 0, 0, _, _, prog => emitReg prog (.const 0)
  | _ + 1, _, _, _, .cons block _, 0, s + 1, a, qMap, prog =>
    block.shrinking.emitStepWidth T.grid.resolution T.grid.power s a (qMap ∘ shrinkQuantity T)
      prog
  | k + 1, n, _, _, .cons (hn := hn) (nl := nl) block rest, b + 1, s, a, qMap, prog =>
    if b = 0 ∧ s = 0 then
      match decodeArc (T.nextBases n) (2 ^ T.degrees.headD T.port) (T.inputLanes r k) a with
      | none => emitReg prog (.const 0)
      | some arc =>
        RefreshNumbering.emitRestoredArcWidth block.middle T.graph hn nl T.slots T.resolution
          T.power arc
          (fun a' => qMap (.width 0 T.degrees.length (ShrinkVertexStep.arcNumber _ _ _ a')))
          (fun y portIdx dir =>
            qMap (.word (.inl (refreshWord T e (T.inputLanes r k) n y portIdx dir))))
          prog
    else
      emitPosWidth rest b s a (fun q' => qMap q'.lift) prog

private theorem VertexIteration.emitPosWidth_spec :
    ∀ {k n : ℕ} {L : Level n (2 ^ T.degrees.headD T.port) (T.inputLanes r k)}
      {F : Level (T.outputBases k n) (2 ^ T.degrees.headD T.port) r}
      (history : VertexIteration T r k L F)
      (b s a : ℕ) (qMap : T.HaloQuantity r k n → ℕ) (prog : List CompactReg),
      WidthEmission prog (history.emitPosWidth e b s a qMap prog)
  | 0, _, _, _, .nil _, _, _, _, _, _ => WidthEmission.single ..
  | _ + 1, _, _, _, .cons _ _, 0, 0, _, _, _ => WidthEmission.single ..
  | _ + 1, _, _, _, .cons block _, 0, s + 1, a, _, _ =>
    ⟨block.shrinking.emitStepWidth_prefix .., block.shrinking.emitStepWidth_lt ..,
      block.shrinking.emitStepWidth_length_le ..⟩
  | _ + 1, _, _, _, .cons block rest, b + 1, s, a, qMap, prog => by
    change WidthEmission prog
      (if b = 0 ∧ s = 0 then _ else emitPosWidth e rest b s a _ prog)
    split
    · cases decodeArc _ _ _ a with
      | none => exact WidthEmission.single ..
      | some arc => exact RefreshNumbering.emitRestoredArcWidth_spec ..
    · exact emitPosWidth_spec rest ..

section Emission

variable {k n : ℕ} {L : Level n (2 ^ T.degrees.headD T.port) (T.inputLanes r k)}
  {F : Level (T.outputBases k n) (2 ^ T.degrees.headD T.port) r}
  (history : VertexIteration T r k L F) (b s a : ℕ) (qMap : T.HaloQuantity r k n → ℕ)
  (prog : List CompactReg)

/-- `emitPosWidth` only appends to the program. -/
theorem VertexIteration.emitPosWidth_prefix :
    prog <+: (history.emitPosWidth e b s a qMap prog).2 :=
  (history.emitPosWidth_spec e b s a qMap prog).isPrefix

/-- The register returned by `emitPosWidth` is in bounds. -/
theorem VertexIteration.emitPosWidth_lt :
    (history.emitPosWidth e b s a qMap prog).1 <
      (history.emitPosWidth e b s a qMap prog).2.length :=
  (history.emitPosWidth_spec e b s a qMap prog).index_lt

/-- `emitPosWidth` appends at most five registers. -/
theorem VertexIteration.emitPosWidth_length_le :
    (history.emitPosWidth e b s a qMap prog).2.length ≤ prog.length + 5 :=
  (history.emitPosWidth_spec e b s a qMap prog).length_le

end Emission

/-- Away from stage `(1, 0)`, a dependency of the remaining blocks, lifted, is a dependency of the
same width one block later. -/
private theorem VertexIteration.lift_mem_deps {k n : ℕ}
    {L : Level n (2 ^ T.degrees.headD T.port) (T.inputLanes r (k + 1))}
    {A : Level (T.nextBases n) (2 ^ T.degrees.headD T.port) (T.inputLanes r k)}
    {F : Level (T.outputBases k (T.nextBases n)) (2 ^ T.degrees.headD T.port) r}
    {hn : 2 ≤ 2 ^ T.port} {nl : ∀ j i, T.graph.neighbor j i ≠ j}
    {block : BlockVertexHistory T.graph hn nl T.slots T.degrees L A}
    {rest : VertexIteration T r k A F} {b s a : ℕ} (hbs : ¬ (b = 0 ∧ s = 0))
    {p : T.HaloQuantity r k (T.nextBases n)} (hp : p ∈ rest.deps e (.width b s a)) :
    p.lift ∈ (VertexIteration.cons block rest).deps e (.width (b + 1) s a) := by
  simp only [VertexIteration.deps, ite_eq_right hbs]
  exact List.mem_map_of_mem hp

section WidthSound

variable [CommSemiring K] [DecidableEq D] {v : T.Valid}

/-- The width after a shrinking step of the first block: `emitPosWidth` at stage `(0, s + 1)`. -/
private theorem VertexIteration.emitPosWidth_sound_shrink {k n : ℕ}
    {L : Level n (2 ^ T.degrees.headD T.port) (T.inputLanes r (k + 1))}
    {A : Level (T.nextBases n) (2 ^ T.degrees.headD T.port) (T.inputLanes r k)}
    {F : Level (T.outputBases k (T.nextBases n)) (2 ^ T.degrees.headD T.port) r}
    {block : BlockVertexHistory T.graph v.portOrder v.loopless T.slots T.degrees L A}
    {rest : VertexIteration T r k A F} {N : L.Network K} {mid : A.Network K}
    {M : F.Network K} {tape : T.IterationTape r (k + 1) n}
    {choice : T.BlockSelection v block N mid} (words : choice.words T = tape.1)
    (shrinking : SelectedShrinks T.grid T.port (T.inputLanes r k) block.shrinking N
      choice.middle choice.tape)
    (later : SelectedBlocks v r rest mid M tape.2) (s a : ℕ)
    (qMap : T.HaloQuantity r (k + 1) n → ℕ) {bound V : ℕ} {input : List Bool}
    {prog : List CompactReg}
    (hdeps : ∀ p ∈ (VertexIteration.cons block rest).deps e (.width 0 (s + 1) a),
      RegHolds bound input prog (qMap p)
        ((SelectedBlocks.cons choice words shrinking later).value e p))
    (hval : ∀ p ∈ (VertexIteration.cons block rest).deps e (.width 0 (s + 1) a),
      (SelectedBlocks.cons choice words shrinking later).value e p ≤ V)
    (hbd : qtyValFactor T * (V + 1) ≤ bound) :
    let res := (VertexIteration.cons block rest).emitPosWidth e 0 (s + 1) a qMap prog
    RegHolds bound input res.2 res.1 (shrinking.widthAt (s + 1) a) := by
  have hv := SelectedBlocks.value_shrinkQuantity e choice words shrinking later
  have hmem (p) (hp : p ∈ block.shrinking.depsAt (s + 1) a) :=
    List.mem_map_of_mem (f := shrinkQuantity T) hp
  refine ShrinkVertexHistory.emitStepWidth_sound shrinking s a _ (Wmax := V) (WordMax := V)
    (fun p hp => hv p ▸ hdeps _ (hmem p hp))
    (fun s' a' h => (hv (.inl (s', a'))).ge.trans (hval _ (hmem _ h)))
    (fun i c h => (hv (.inr (i, c))).ge.trans (hval _ (hmem _ h))) fun j hj => ?_
  have hq := quarter_le_maxStageDeg (List.mem_of_getElem? hj)
  unfold qtyValFactor at hbd
  have h1 : (T.grid.power + 1) * (V + 1) ≤ bound := le_trans (by
    rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) hbd
  have h2 : (V + 1) * T.grid.power + V + 1 = (T.grid.power + 1) * (V + 1) := by ring
  refine ⟨le_trans ?_ hbd, by omega⟩
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul (hq.trans (Nat.le_succ _))
    ((Nat.le_succ V).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))

/-- The width after the refresh of the first block: `emitPosWidth` at stage `(1, 0)`. -/
private theorem VertexIteration.emitPosWidth_sound_refresh {k n : ℕ}
    {L : Level n (2 ^ T.degrees.headD T.port) (T.inputLanes r (k + 1))}
    {A : Level (T.nextBases n) (2 ^ T.degrees.headD T.port) (T.inputLanes r k)}
    {F : Level (T.outputBases k (T.nextBases n)) (2 ^ T.degrees.headD T.port) r}
    {block : BlockVertexHistory T.graph v.portOrder v.loopless T.slots T.degrees L A}
    {rest : VertexIteration T r k A F} {N : L.Network K} {mid : A.Network K}
    {M : F.Network K} {tape : T.IterationTape r (k + 1) n}
    {choice : T.BlockSelection v block N mid} (words : choice.words T = tape.1)
    (shrinking : SelectedShrinks T.grid T.port (T.inputLanes r k) block.shrinking N
      choice.middle choice.tape)
    (later : SelectedBlocks v r rest mid M tape.2) (a : ℕ)
    (qMap : T.HaloQuantity r (k + 1) n → ℕ) {bound : ℕ} {input : List Bool}
    {prog : List CompactReg}
    (hdeps : ∀ p ∈ (VertexIteration.cons block rest).deps e (.width 1 0 a),
      RegHolds bound input prog (qMap p)
        ((SelectedBlocks.cons choice words shrinking later).value e p))
    (hw : later.widthAt 0 0 a ≤ bound) :
    let res := (VertexIteration.cons block rest).emitPosWidth e 1 0 a qMap prog
    RegHolds bound input res.2 res.1 (later.widthAt 0 0 a) := by
  change (let res :=
    match decodeArc (T.nextBases n) (2 ^ T.degrees.headD T.port) (T.inputLanes r k) a with
    | none => emitReg prog (.const 0)
    | some arc => RefreshNumbering.emitRestoredArcWidth block.middle T.graph v.portOrder
        v.loopless T.slots T.resolution T.power arc
        (fun a' => qMap (.width 0 T.degrees.length (ShrinkVertexStep.arcNumber _ _ _ a')))
        (fun y portIdx dir =>
          qMap (.word (.inl (refreshWord T e (T.inputLanes r k) n y portIdx dir)))) prog
    RegHolds bound input res.2 res.1 (later.widthAt 0 0 a))
  rw [later.widthAt_zero_zero] at hw ⊢; unfold widthNum at hw ⊢
  cases harc : decodeArc (T.nextBases n) (2 ^ T.degrees.headD T.port) (T.inputLanes r k) a with
  | none => exact RegHolds.emitReg_const (Nat.zero_le bound)
  | some arc =>
    simp only [harc, Option.map_some, Option.getD_some] at hw
    simp only [Option.map_some, Option.getD_some]
    -- The selection's output network is `mid`, up to the level equality of the block.
    have hmid : ∀ {F F' : Level _ _ _} (_ : F = F') {M : F.Network K} {M' : F'.Network K},
        HEq M M' → M.width arc = M'.width arc := by
      rintro _ _ rfl _ _ ⟨⟩; rfl
    rw [hmid block.restored.symm choice.output] at hw ⊢
    simp only [VertexIteration.deps, ite_true, and_self, refreshDeps, harc] at hdeps
    obtain ⟨widths, payload⟩ :=
      (forall_refreshKeys e (block := block) (v := BinaryLane.site arc)).mp hdeps
    obtain ⟨⟨x, portIdx⟩, g, sl, rfl⟩ :
        ∃ a g sl, RefreshNumbering.restoredDart T.slots a g sl = arc :=
      ⟨finProdFinEquiv.symm arc.1.1, arc.2, T.slots.symm arc.1.2, by
        simp only [RefreshNumbering.restoredDart, Equiv.apply_symm_apply]
        exact Prod.ext (Prod.ext (finProdFinEquiv.apply_symm_apply _) rfl) rfl⟩
    have port : (RefreshNumbering.output block.middle T.graph v.portOrder v.loopless
        T.slots).nodes.symm
          (BinaryLane.site (RefreshNumbering.restoredDart T.slots (x, portIdx) g sl)) =
          ((x, g), portIdx) :=
      (RefreshNumbering.output block.middle T.graph v.portOrder v.loopless
        T.slots).nodes.symm_apply_apply ((x, g), portIdx)
    erw [port] at widths payload
    have mid (a' : Arc _ _ _) (ha' : a' ∈ RefreshNumbering.incidentArcs block.middle {(x, g)}) :
        RegHolds bound input prog
          (qMap (.width 0 T.degrees.length (ShrinkVertexStep.arcNumber _ _ _ a')))
          (choice.middle.width a') :=
      let h := widths a' ha'
      ⟨h.1, h.2.trans ((shrinking.widthAt_length _).trans (widthNum_arcNumber choice.middle a'))⟩
    refine RefreshNumbering.emitRestoredArcWidth_sound block.middle choice.middle T.graph
      v.portOrder v.loopless T.slots choice.term choice.indexed x portIdx g sl _ _
      (fun _ k => mid _ (by simp [RefreshNumbering.incidentArcs]))
      (fun _ _ a' => mid _ (RefreshNumbering.demandOrder_symm_mem_incidentArcs _ _ a'))
      (fun dir _ => ?_) hw
    let h := payload portIdx dir
    exact ⟨h.1, h.2.trans
      (SelectedBlocks.value_refreshWord e choice words shrinking later (x, g) portIdx dir)⟩

/-- **The register of a width at the start of a block.** Let `sel` be a selected iteration and `a`
an arc number. If the width of `a` at stage `(b + 1, 0)` is at most `bound` and the register
`qMap p` of every dependency `p` of that width holds its value, the register returned by
`emitPosWidth` holds that width. -/
theorem VertexIteration.emitPosWidth_sound_zero :
    ∀ {k n : ℕ} {L : Level n (2 ^ T.degrees.headD T.port) (T.inputLanes r k)}
      {F : Level (T.outputBases k n) (2 ^ T.degrees.headD T.port) r}
      {history : VertexIteration T r k L F}
      {N : L.Network K} {M : F.Network K} {tape : T.IterationTape r k n}
      (sel : SelectedBlocks v r history N M tape) (b a : ℕ) (qMap : T.HaloQuantity r k n → ℕ)
      {bound : ℕ} {input : List Bool} {prog : List CompactReg},
      (∀ p ∈ history.deps e (.width (b + 1) 0 a),
        RegHolds bound input prog (qMap p) (sel.value e p)) →
      sel.widthAt (b + 1) 0 a ≤ bound →
      let res := history.emitPosWidth e (b + 1) 0 a qMap prog
      RegHolds bound input res.2 res.1 (sel.widthAt (b + 1) 0 a)
  | 0, _, _, _, _, _, _, _, .nil .., b, a, _, bound, _, _, _, _ => by
    change RegHolds bound _ (emitReg _ (.const 0)).2 (emitReg _ (.const 0)).1
      (if b + 1 = 0 ∧ 0 = 0 then _ else 0)
    rw [ite_eq_right fun h => absurd h.1 (Nat.succ_ne_zero b)]
    exact .emitReg_const (Nat.zero_le bound)
  | _ + 1, _, _, _, _, _, _, _, .cons _ words shrinking later, 0, a, qMap, _, _, _, hdeps, hw =>
    emitPosWidth_sound_refresh e words shrinking later a qMap hdeps hw
  | _ + 1, _, _, _, _, _, _, _, .cons (rest := rest) _ _ _ later, b + 1, a, qMap, bound, input,
      prog, hdeps, hw => by
    have hbs : ¬ (b + 1 = 0 ∧ 0 = 0) := fun h => absurd h.1 (Nat.succ_ne_zero b)
    change (let res := if b + 1 = 0 ∧ 0 = 0 then _ else
        emitPosWidth e rest (b + 1) 0 a (fun q' => qMap q'.lift) prog
      RegHolds bound input res.2 res.1 (later.widthAt (b + 1) 0 a))
    rw [ite_eq_right hbs]
    refine emitPosWidth_sound_zero later b a (fun q' => qMap q'.lift) (fun p hp => ?_) hw
    have hd := hdeps _ (lift_mem_deps e hbs hp)
    cases p <;> exact hd

/-- **The register of a stage width.** Let `sel` be a selected iteration, `(b, s) ≠ (0, 0)` a
stage and `a` an arc number. Suppose the values of the dependencies of the width of `a` at
`(b, s)` are at most `V`, that width itself is at most `bound`, and
`qtyValFactor T * (V + 1) ≤ bound`. If the register `qMap p` of every dependency `p` holds its
value, the register returned by `emitPosWidth` holds that width. -/
theorem VertexIteration.emitPosWidth_sound :
    ∀ {k n : ℕ} {L : Level n (2 ^ T.degrees.headD T.port) (T.inputLanes r k)}
      {F : Level (T.outputBases k n) (2 ^ T.degrees.headD T.port) r}
      {history : VertexIteration T r k L F}
      {N : L.Network K} {M : F.Network K} {tape : T.IterationTape r k n}
      (sel : SelectedBlocks v r history N M tape) (b s a : ℕ), ¬ (b = 0 ∧ s = 0) →
      ∀ (qMap : T.HaloQuantity r k n → ℕ) {bound V : ℕ} {input : List Bool}
        {prog : List CompactReg},
      (∀ p ∈ history.deps e (.width b s a), RegHolds bound input prog (qMap p) (sel.value e p)) →
      (∀ p ∈ history.deps e (.width b s a), sel.value e p ≤ V) → sel.widthAt b s a ≤ bound →
      qtyValFactor T * (V + 1) ≤ bound →
      let res := history.emitPosWidth e b s a qMap prog
      RegHolds bound input res.2 res.1 (sel.widthAt b s a)
  | 0, _, _, _, _, _, _, _, .nil .., b, s, a, hne, _, bound, _, _, _, _, _, _, _ => by
    change RegHolds bound _ (emitReg _ (.const 0)).2 (emitReg _ (.const 0)).1 _
    simp only [SelectedBlocks.widthAt, ite_eq_right hne]
    exact .emitReg_const (Nat.zero_le bound)
  | _ + 1, _, _, _, _, _, _, _, .cons .., 0, 0, _, hne, _, _, _, _, _, _, _, _, _ =>
    absurd ⟨rfl, rfl⟩ hne
  | _ + 1, _, _, _, _, _, _, _, .cons _ words shrinking later, 0, s + 1, a, _, qMap, _, _, _, _,
      hdeps, hval, _, hbd =>
    emitPosWidth_sound_shrink e words shrinking later s a qMap hdeps hval hbd
  | _ + 1, _, _, _, _, _, _, _, sel, b + 1, 0, a, _, qMap, _, _, _, _, hdeps, _, hw, _ =>
    emitPosWidth_sound_zero e sel b a qMap hdeps hw
  | _ + 1, _, _, _, _, _, _, _, .cons (rest := rest) _ _ _ later, b + 1, s + 1, a, _, qMap, bound,
      _, input, prog, hdeps, hval, hw, hbd => by
    have hbs : ¬ (b = 0 ∧ s + 1 = 0) := fun h => absurd h.2 (Nat.succ_ne_zero s)
    change (let res := if b = 0 ∧ s + 1 = 0 then _ else
        emitPosWidth e rest b (s + 1) a (fun q' => qMap q'.lift) prog
      RegHolds bound input res.2 res.1 (later.widthAt b (s + 1) a))
    rw [ite_eq_right hbs]
    refine emitPosWidth_sound later b (s + 1) a hbs (fun q' => qMap q'.lift) (fun p hp => ?_)
      (fun p hp => ?_) hw hbd
    · have hd := hdeps _ (lift_mem_deps e hbs hp)
      cases p <;> exact hd
    · have hd := hval _ (lift_mem_deps e hbs hp)
      cases p <;> exact hd

end WidthSound

/-! ### Compiling the halo quantities -/

section QuantityList

variable {k n : ℕ}
  {L : Level n (2 ^ T.degrees.headD T.port) (T.inputLanes r k)}
  {F : Level (T.outputBases k n) (2 ^ T.degrees.headD T.port) r}
  (history : VertexIteration T r k L F) (N : L.Network K) (Wd : ℕ)
  (x : Fin (T.outputBases k n) × BitString r)

/-- Emit the register of one halo quantity `q`: a word is read off its positions in the halo
bits (`wordPos`), an input width is the constant `widthNum N a`, and a later stage width is
`emitPosWidth`. -/
@[expose] noncomputable def VertexIteration.emitQuantity (q : T.HaloQuantity r k n)
    (qMap : T.HaloQuantity r k n → ℕ) (prog : List CompactReg) : ℕ × List CompactReg :=
  match q with
  | .word w => emitReg prog (.word (wordPos e T.fieldGrowth L Wd x w))
  | .width 0 0 a => emitReg prog (.const (widthNum N a))
  | .width b s a => history.emitPosWidth e b s a qMap prog

/-- A stage width past the input is emitted by `emitPosWidth`. -/
theorem VertexIteration.emitQuantity_width_of_ne {b s : ℕ} (a : ℕ) (hbs : ¬ (b = 0 ∧ s = 0))
    (qMap : T.HaloQuantity r k n → ℕ) (prog : List CompactReg) :
    history.emitQuantity e N Wd x (.width b s a) qMap prog =
      history.emitPosWidth e b s a qMap prog := by
  cases b with
  | zero => cases s with | zero => exact absurd ⟨rfl, rfl⟩ hbs | succ _ => rfl
  | succ _ => rfl

section Quantity

variable (q : T.HaloQuantity r k n) (qMap : T.HaloQuantity r k n → ℕ) (prog : List CompactReg)

private theorem VertexIteration.emitQuantity_spec :
    WidthEmission prog (history.emitQuantity e N Wd x q qMap prog) := by
  unfold emitQuantity
  split <;> first | exact WidthEmission.single .. | exact (history.emitPosWidth_spec ..)

/-- `emitQuantity` only appends to the program. -/
theorem VertexIteration.emitQuantity_prefix :
    prog <+: (history.emitQuantity e N Wd x q qMap prog).2 :=
  (history.emitQuantity_spec e N Wd x q qMap prog).isPrefix

/-- The register returned by `emitQuantity` is in bounds. -/
theorem VertexIteration.emitQuantity_lt :
    (history.emitQuantity e N Wd x q qMap prog).1 <
      (history.emitQuantity e N Wd x q qMap prog).2.length :=
  (history.emitQuantity_spec e N Wd x q qMap prog).index_lt

end Quantity

-- `HaloQuantity` has no `DecidableEq` instance, so the register map is updated classically.
open Classical in
/-- Emit the quantities `qs` in order, recording the register of each in the map. -/
@[expose] noncomputable def VertexIteration.compileQuantityList :
    List (T.HaloQuantity r k n) → List CompactReg → (T.HaloQuantity r k n → ℕ) →
      List CompactReg × (T.HaloQuantity r k n → ℕ)
  | [], prog, qMap => (prog, qMap)
  | q :: qs, prog, qMap =>
    let (rq, prog1) := history.emitQuantity e N Wd x q qMap prog
    let qMap1 := fun p => if p = q then rq else qMap p
    compileQuantityList qs prog1 qMap1

/-- **The halo program of a terminal position**: the quantities `history.quantities e ∅ {x}`
emitted in their listed order after register `0`, the constant `0`, with the register of each. -/
@[expose] noncomputable def VertexIteration.compileQuantities :
    List CompactReg × (T.HaloQuantity r k n → ℕ) :=
  history.compileQuantityList e N Wd x (history.quantities e ∅ {x}) [.const 0] (fun _ => 0)

/-- `compileQuantityList` only appends to the program. -/
theorem VertexIteration.compileQuantityList_prefix (qs : List (T.HaloQuantity r k n))
    (prog : List CompactReg) (qMap : T.HaloQuantity r k n → ℕ) :
    prog <+: (history.compileQuantityList e N Wd x qs prog qMap).1 := by
  induction qs generalizing prog qMap with
  | nil => exact List.prefix_refl prog
  | cons q qs ih =>
    exact (history.emitQuantity_prefix e N Wd x q qMap prog).trans (ih _ _)

private theorem VertexIteration.compileQuantityList_length_le (qs : List (T.HaloQuantity r k n))
    (prog : List CompactReg) (qMap : T.HaloQuantity r k n → ℕ) :
    (history.compileQuantityList e N Wd x qs prog qMap).1.length ≤
      prog.length + 5 * qs.length := by
  induction qs generalizing prog qMap with
  | nil => simp [compileQuantityList]
  | cons q qs ih =>
    classical
    have h1 := (history.emitQuantity_spec e N Wd x q qMap prog).length_le
    have h2 := ih (history.emitQuantity e N Wd x q qMap prog).2
      (fun p => if p = q then (history.emitQuantity e N Wd x q qMap prog).1 else qMap p)
    simp only [compileQuantityList, List.length_cons] at h2 ⊢
    omega

/-- The halo program has at most five registers per quantity, after register `0`. -/
theorem VertexIteration.length_compileQuantities_le :
    (history.compileQuantities e N Wd x).1.length ≤
      1 + 5 * (history.quantities e ∅ {x}).length :=
  history.compileQuantityList_length_le e N Wd x (history.quantities e ∅ {x}) [.const 0] _

end QuantityList

/-! ### Soundness of the halo program -/

section Sound

variable [CommSemiring K] [DecidableEq D] {v : T.Valid}

variable {k n W Wd : ℕ} {L : Level n (2 ^ T.degrees.headD T.port) (T.inputLanes r k)}
  {F : Level (T.outputBases k n) (2 ^ T.degrees.headD T.port) r}
  {history : VertexIteration T r k L F} {N : L.Network K} {M : F.Network K}
  {tape : T.IterationTape r k n} (sel : SelectedBlocks v r history N M tape)
  (hW : ∀ a, N.width a ≤ W) (t : BitString (guessBitCharge T T.fieldGrowth r k n Wd))
  (ht : tape = ((iterationBits T e T.fieldGrowth r k n Wd).symm t).val)
  (x : Fin (T.outputBases k n) × BitString r) {bound : ℕ}
  (hbound : qtyCeiling T k W Wd ≤ bound)

include hW ht hbound in
/-- The register emitted for a listed quantity holds its value when the registers of its
dependencies hold theirs. -/
private theorem VertexIteration.emitQuantity_sound {q : T.HaloQuantity r k n}
    (hq : q ∈ history.quantities e ∅ {x}) (qMap : T.HaloQuantity r k n → ℕ)
    {prog : List CompactReg}
    (hdeps : ∀ p ∈ history.deps e q, RegHolds bound
      (List.ofFn (t ∘ unionEmbedding e T.fieldGrowth L Wd x)) prog (qMap p) (sel.value e p)) :
    let res := history.emitQuantity e N Wd x q qMap prog
    RegHolds bound (List.ofFn (t ∘ unionEmbedding e T.fieldGrowth L Wd x)) res.2 res.1
      (sel.value e q) := by
  have hwordMax (w : T.IterationWord r k n) :=
    (tapeWord_lt_of_tapeFits
      (ht ▸ ((iterationBits T e T.fieldGrowth r k n Wd).symm t).property) w).le
  have hmax := (max_le_qtyCeiling T k W Wd).trans hbound
  refine ⟨history.emitQuantity_lt e N Wd x q qMap prog, ?_⟩
  cases q with
  | word w =>
    have hw : w ∈ history.haloWords e ∅ {x} := by
      rcases (history.mem_quantities e ∅ {x} _).mp hq with h | h
      · obtain ⟨w', hw', he⟩ := List.mem_map.mp h
        cases he; exact (history.mem_wordList e ∅ {x} _).mp hw'
      · exact absurd h (history.word_not_mem_widthList _)
    refine getD_runCompactRegs_append_last ?_
      (((hwordMax w).trans (le_max_right ..)).trans hmax)
    change BitString.lsbValue ((wordPos e T.fieldGrowth L Wd x w).map
      ((List.ofFn (t ∘ unionEmbedding e T.fieldGrowth L Wd x)).getD · false)) = tapeWord e tape w
    rw [history.lsbValue_wordPos_of_mem e T.fieldGrowth hw t, ← ht]
  | width b s a =>
    by_cases hbs : b = 0 ∧ s = 0
    · obtain ⟨rfl, rfl⟩ := hbs
      exact getD_runCompactRegs_append_last
        (by simp only [CompactReg.evalRaw, SelectedBlocks.value, SelectedBlocks.widthAt_zero_zero])
        (((sel.widthAt_le hW 0 0 a).trans (le_max_left ..)).trans hmax)
    · rw [history.emitQuantity_width_of_ne e N Wd x a hbs]
      exact (history.emitPosWidth_sound e sel b s a hbs qMap hdeps
        (fun p _ => by
          cases p with
          | word w => exact (hwordMax w).trans (Nat.le_add_left ..)
          | width b' s' a' => exact (sel.widthAt_le hW b' s' a').trans (Nat.le_add_right ..))
        (((sel.widthAt_le hW b s a).trans (le_max_left ..)).trans hmax) hbound).2

include hW ht hbound in
/-- Emitting a rank-ordered list `suf` of listed quantities keeps every register held: those of
the quantities `qs` emitted before, and those of `suf`, provided each dependency of a quantity of
`suf` is in `qs` or earlier in `suf`. -/
private theorem VertexIteration.compileQuantityList_sound :
    ∀ (suf qs : List (T.HaloQuantity r k n)) (prog : List CompactReg)
      (qMap : T.HaloQuantity r k n → ℕ),
      (∀ q ∈ suf, q ∈ history.quantities e ∅ {x}) →
      (∀ q ∈ suf, ∀ p ∈ history.deps e q, p ∈ qs ∨ (p ∈ suf ∧ p.rank < q.rank)) →
      suf.Pairwise (fun p q => p.rank ≤ q.rank) →
      (∀ p ∈ qs, RegHolds bound (List.ofFn (t ∘ unionEmbedding e T.fieldGrowth L Wd x)) prog
        (qMap p) (sel.value e p)) →
      let res := history.compileQuantityList e N Wd x suf prog qMap
      ∀ p ∈ qs ++ suf, RegHolds bound (List.ofFn (t ∘ unionEmbedding e T.fieldGrowth L Wd x))
        res.1 (res.2 p) (sel.value e p)
  | [], _, _, _, _, _, _, hinv => fun p hp => hinv p (by simpa using hp)
  | q :: suf, qs, prog, qMap, hsuf, hdep, hpw, hinv => by
    classical
    have hq_deps (p) (hp : p ∈ history.deps e q) : p ∈ qs := by
      rcases hdep q List.mem_cons_self p hp with h | ⟨h, hlt⟩
      · exact h
      · rcases List.mem_cons.mp h with rfl | hmem
        · exact absurd hlt (lt_irrefl _)
        · have := (List.pairwise_cons.mp hpw).1 p hmem; omega
    have hq_val := history.emitQuantity_sound e sel hW t ht x hbound (hsuf q List.mem_cons_self)
      qMap fun p hp => hinv p (hq_deps p hp)
    let r1 := history.emitQuantity e N Wd x q qMap prog
    have hpref : prog <+: r1.2 := history.emitQuantity_prefix e N Wd x q qMap prog
    have hres := compileQuantityList_sound suf (qs ++ [q]) r1.2
      (fun p => if p = q then r1.1 else qMap p)
      (fun q' hq' => hsuf q' (List.mem_cons_of_mem q hq'))
      (fun q' hq' p hp => by
        rcases hdep q' (List.mem_cons_of_mem q hq') p hp with h | ⟨h, hlt⟩
        · exact Or.inl (List.mem_append_left _ h)
        · rcases List.mem_cons.mp h with rfl | hmem
          · exact Or.inl (List.mem_append_right _ List.mem_cons_self)
          · exact Or.inr ⟨hmem, hlt⟩)
      (List.pairwise_cons.mp hpw).2
      (fun p hp => by
        by_cases hpq : p = q
        · subst hpq; simpa using hq_val
        · simp only [ite_eq_right hpq]
          exact (hinv p (by simpa [hpq] using hp)).mono hpref)
    dsimp only; intro p hp
    exact hres p (by simpa [List.append_assoc] using hp)

include hW ht hbound in
/-- **Soundness of the halo program.** Let `sel` be a selected iteration with input widths at most
`W`, whose tape `tape` is decoded from the guess bits `t` at public widths from `Wd`. Under a
register cap `bound` of at least `qtyCeiling T k W Wd`, on the halo bits of `t` at the terminal
position `x`, the register of every listed halo quantity `q` of `x` in `compileQuantities` holds
its value `sel.value e q`. -/
theorem VertexIteration.runCompactRegs_compileQuantities :
    let res := history.compileQuantities e N Wd x
    ∀ q ∈ history.quantities e ∅ {x},
      RegHolds bound (List.ofFn (t ∘ unionEmbedding e T.fieldGrowth L Wd x)) res.1 (res.2 q)
        (sel.value e q) := fun q hq =>
  history.compileQuantityList_sound e sel hW t ht x hbound _ [] [.const 0] (fun _ => 0)
    (fun _ h => h)
    (fun q hq p hp => by
      rcases q with w | ⟨b, s, a⟩
      · simp at hp
      · exact Or.inr (history.deps_mem_quantities e ∅ {x} hq p hp))
    (history.pairwise_quantities e ∅ {x}) (fun _ h => nomatch h) q (by simpa using hq)

end Sound

end BlockTables

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
