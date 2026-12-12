/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Space.LangeMcKenzieTapp.NormalForm

/-!
# Fence Layout and Zero-Error-State Reversible Euler-Tour Machine

Constructs the `2 * (k + 1)`-work-tape reversible machine `lmtTM M emptyAns` of
[LangeMcKenzieTapp2000]:

* Work tapes `0 .. k` store the simulated machine's data tapes verbatim at 1 cell per cell;
  companion marker tapes `k + 1 .. 2 * k + 1` move in lockstep and carry `fenceTape S`
  (`some true` at `0`, `some false` on `[-S, S] \ {0}`, and `none` outside `[-S, S]`).
* Generic 3-state Fredkin scan loops (`scanEnter`, `scanMove`, `scanTest`) indexed by `ScanId`
  implement reversible fence extension (`ext*`) and reversible blank-tape checking (`cb*`, `inv*`).
* Two Fredkin swaps (`fromProbe` / `fromUp` and `atChild` / `afterMoveFwd`) perform the in-place
  Euler tour over the finite fenced configuration tree `T_S` with zero error states.

## Main definitions

* `Cslib.Complexity.LangeMcKenzieTapp.fenceTape`: marker-tape layout for fence radius `S`.
* `Cslib.Complexity.LangeMcKenzieTapp.toggleAns`: involutive toggle on the `Option Bool` answer
  register.
* `Cslib.Complexity.LangeMcKenzieTapp.ScanId`, `LmtState`: scan identifiers and finite control
  state space of the reversible simulator.
* `Cslib.Complexity.LangeMcKenzieTapp.lmtTr`, `lmtTM`: transition function and `MultiTapeTM`
  realizing the Lange–McKenzie–Tapp reversible simulation.

## Implementation notes

* Action builders (`singleMoveAct`, `noopAct`, `markWriteAct`, `allMarkWriteAct`,
  `lockstepMoveAct`, `dataWriteAct`) keep `lmtTr` uniform and let the reversibility and simulation
  proofs dispatch on action shape via shared `@[simp]` lemmas (`pairWorkAction_*`, `lmtTM_tr`).
* `LmtState` uses `LmtStep (k + 1) State` directly, avoiding positional product projections in
  `probeMatchBool` and `lmtTr`.

## References

* [K.-J. Lange, P. McKenzie, A. Tapp, *Reversible Space Equals Deterministic Space*, JCSS
  60(2):354–367, 2000][LangeMcKenzieTapp2000]
-/

public section

namespace Cslib.Complexity.LangeMcKenzieTapp

open _root_.Turing _root_.Turing.MultiTapeTM

/-! ### Fence markers, tape-pair combinators, and primitive actions -/

/-- Marker tape contents for fence radius `S : ℕ`: `some true` at origin `0`, `some false` on
`[-S, S] \ {0}`, and `none` outside `[-S, S]`. -/
@[expose] def fenceTape (S : ℕ) (z : ℤ) : Option Bool :=
  if z = 0 then some true
  else if -(S : ℤ) ≤ z ∧ z ≤ (S : ℤ) then some false
  else none

/-- Toggle an optional answer register `Option Bool` by `ans : Bool` (an involution:
`none ↔ some ans`, fixing `some (!ans)`). -/
@[expose] def toggleAns (ans : Bool) : Option Bool → Option Bool
  | none => some ans
  | some b => if b = ans then none else some b

@[simp] theorem toggleAns_invol (ans : Bool) (x : Option Bool) :
    toggleAns ans (toggleAns ans x) = x := by
  cases x with
  | none => simp [toggleAns]
  | some b => cases b <;> cases ans <;> decide

section TapePairs

variable {K : ℕ}

/-- Data-tape symbol on tape `i` within the `K + K` paired work-tape layout. -/
@[expose] def wData (w : Fin (K + K) → Option Bool) (i : Fin K) : Option Bool :=
  w (Fin.castAdd K i)

/-- Marker-tape symbol on tape `i` within the `K + K` paired work-tape layout. -/
@[expose] def wMark (w : Fin (K + K) → Option Bool) (i : Fin K) : Option Bool :=
  w (Fin.natAdd K i)

/-- Local test that every companion marker tape is inside the current fence (`isSome`). -/
@[expose] def inFenceBool (w : Fin (K + K) → Option Bool) : Bool :=
  decide (∀ i : Fin K, (wMark w i).isSome = true)

/-- Local test that every companion marker tape sits at the origin marker (`some true`). -/
@[expose] def atOriginBool (w : Fin (K + K) → Option Bool) : Bool :=
  decide (∀ i : Fin K, wMark w i = some true)

/-- Scan continuation predicate for moving across interior non-origin fence cells (`some false`). -/
@[expose] def keepFalse (m _d : Option Bool) : Bool := m == some false

/-- Scan continuation predicate for moving across in-fence blank data cells. -/
@[expose] def keepInBlank (m d : Option Bool) : Bool := m.isSome && d.isNone

theorem fin_castAdd_or_natAdd (j : Fin (K + K)) :
    (∃ m : Fin K, j = Fin.castAdd K m) ∨ (∃ m : Fin K, j = Fin.natAdd K m) := by
  by_cases h : j.val < K
  · exact .inl ⟨⟨j.val, h⟩, Fin.ext rfl⟩
  · have hlt := j.isLt
    refine .inr ⟨⟨j.val - K, by omega⟩, Fin.ext ?_⟩
    simp only [Fin.val_natAdd]
    omega

/-- Combine data-tape actions and marker-tape actions into `Fin (K + K)`. -/
@[expose] def pairWorkAction (dAct mAct : Fin K → Option (Option Bool) × SignType) :
    Fin (K + K) → Option (Option Bool) × SignType :=
  Fin.addCases dAct mAct

@[simp] theorem pairWorkAction_castAdd (dAct mAct : Fin K → Option (Option Bool) × SignType)
    (i : Fin K) : pairWorkAction dAct mAct (Fin.castAdd K i) = dAct i :=
  Fin.addCases_left i

theorem pairWorkAction_natAdd (dAct mAct : Fin K → Option (Option Bool) × SignType)
    (i : Fin K) : pairWorkAction dAct mAct (Fin.natAdd K i) = mAct i :=
  Fin.addCases_right i

@[simp] theorem pairWorkAction_addNat (dAct mAct : Fin K → Option (Option Bool) × SignType)
    (i : Fin K) : pairWorkAction dAct mAct (i.addNat K) = mAct i := by
  have h : i.addNat K = Fin.natAdd K i := Fin.ext (by simp [Nat.add_comm])
  rw [h, pairWorkAction_natAdd]

@[simp] theorem fin_addCases_addNat {α : Sort*} (f g : Fin K → α) (i : Fin K) :
    Fin.addCases (motive := fun _ => α) f g (i.addNat K) = g i := by
  have h : i.addNat K = Fin.natAdd K i := Fin.ext (by simp [Nat.add_comm])
  rw [h]
  exact Fin.addCases_right i

/-- Single-tape lockstep move on `(data i, marker i)` with zero writes and zero input movement. -/
@[expose] def singleMoveAct {Q : Type*} (i : Fin K) (d : SignType) (st' : Option Q) :
    Action (K + K) Bool Q :=
  let mv : Fin K → Option (Option Bool) × SignType := fun j => (none, if j = i then d else 0)
  { inputTape := 0, workTapes := pairWorkAction mv mv, output := none, state := st' }

/-- Zero-move, zero-write state transition. -/
@[expose] def noopAct {Q : Type*} (st' : Option Q) : Action (K + K) Bool Q :=
  { inputTape := 0, workTapes := fun _ => (none, 0), output := none, state := st' }

/-- Single-tape marker write with zero movement. -/
@[expose] def markWriteAct {Q : Type*} (i : Fin K) (val : Option Bool) (st' : Option Q) :
    Action (K + K) Bool Q :=
  { inputTape := 0
    workTapes := pairWorkAction (fun _ => (none, 0))
      (fun j => (if j = i then some val else none, 0))
    output := none
    state := st' }

/-- All-marker write at boot with zero movement. -/
@[expose] def allMarkWriteAct {Q : Type*} (vals : Fin K → Option Bool) (st' : Option Q) :
    Action (K + K) Bool Q :=
  { inputTape := 0
    workTapes := pairWorkAction (fun _ => (none, 0)) (fun j => (some (vals j), 0))
    output := none
    state := st' }

/-- Lockstep move across the input tape and all `K` data+marker pairs with zero writes. -/
@[expose] def lockstepMoveAct {Q : Type*} (dIn : SignType) (dW : Fin K → SignType)
    (st' : Option Q) : Action (K + K) Bool Q :=
  let mv : Fin K → Option (Option Bool) × SignType := fun j => (none, dW j)
  { inputTape := dIn, workTapes := pairWorkAction mv mv, output := none, state := st' }

/-- Data-only write across all `K` data tapes with zero movement. -/
@[expose] def dataWriteAct {Q : Type*} (wr : Fin K → Option (Option Bool)) (st' : Option Q) :
    Action (K + K) Bool Q :=
  { inputTape := 0
    workTapes := pairWorkAction (fun j => (wr j, 0)) (fun _ => (none, 0))
    output := none
    state := st' }

end TapePairs

/-! ### Scan loop identifiers and control states -/

/-- Identifier for every 1-tape reversible scan loop inside `lmtTM`. -/
inductive ScanId (K : ℕ) where
  /-- Fence extension on tape `i`: scan right from `0` to `S + 1`. -/
  | extGoR (i : Fin K)
  /-- Fence extension on tape `i`: return left from `S + 2` to `0`. -/
  | extRetL (i : Fin K)
  /-- Fence extension on tape `i`: scan left from `0` to `-(S + 1)`. -/
  | extGoL (i : Fin K)
  /-- Fence extension on tape `i`: return right from `-(S + 2)` to `0`. -/
  | extRetR (i : Fin K)
  /-- Forward `checkBlank` on tape `i`: scan left from `0` to `-(S + 1)`. -/
  | cbGoL (i : Fin K) (found : Option Bool)
  /-- Forward `checkBlank` on tape `i`: scan right across blanks from `-(S + 1)`. -/
  | cbScanR (i : Fin K) (found : Option Bool)
  /-- Forward `checkBlank` on tape `i` (blank branch): return left from `S + 1` to `0`. -/
  | cbRetTrue (i : Fin K) (found : Option Bool)
  /-- Forward `checkBlank` on tape `i` (non-blank branch): return left to `-(S + 1)`. -/
  | cbRetFalseL (i : Fin K) (found : Option Bool)
  /-- Forward `checkBlank` on tape `i` (non-blank branch): return right from `-(S + 1)` to `0`. -/
  | cbRetFalseR (i : Fin K) (found : Option Bool)
  /-- Reverse `checkBlank⁻¹` on tape `i` (blank branch): scan right from `0` to `S + 1`. -/
  | invRetTrue (i : Fin K) (found : Option Bool)
  /-- Reverse `checkBlank⁻¹` on tape `i` (non-blank branch): scan left from `0` to `-(S + 1)`. -/
  | invRetFalseR (i : Fin K) (found : Option Bool)
  /-- Reverse `checkBlank⁻¹` on tape `i` (non-blank branch): scan right to first non-blank cell. -/
  | invRetFalseL (i : Fin K) (found : Option Bool)
  /-- Reverse `checkBlank⁻¹` on tape `i`: scan left across blanks to `-(S + 1)`. -/
  | invScanL (i : Fin K) (found : Option Bool)
  /-- Reverse `checkBlank⁻¹` on tape `i`: return right from `-(S + 1)` to `0`. -/
  | invGoR (i : Fin K) (found : Option Bool)

noncomputable instance instFintypeScanId {K : ℕ} : Fintype (ScanId K) :=
  Fintype.ofEquiv
    ((Fin K ⊕ Fin K ⊕ Fin K ⊕ Fin K) ⊕
      ((Fin K × Option Bool) ⊕ (Fin K × Option Bool) ⊕ (Fin K × Option Bool) ⊕
        (Fin K × Option Bool) ⊕ (Fin K × Option Bool) ⊕ (Fin K × Option Bool) ⊕
        (Fin K × Option Bool) ⊕ (Fin K × Option Bool) ⊕ (Fin K × Option Bool) ⊕
        (Fin K × Option Bool)))
    { toFun := fun
        | .inl (.inl i) => .extGoR i
        | .inl (.inr (.inl i)) => .extRetL i
        | .inl (.inr (.inr (.inl i))) => .extGoL i
        | .inl (.inr (.inr (.inr i))) => .extRetR i
        | .inr (.inl (i, f)) => .cbGoL i f
        | .inr (.inr (.inl (i, f))) => .cbScanR i f
        | .inr (.inr (.inr (.inl (i, f)))) => .cbRetTrue i f
        | .inr (.inr (.inr (.inr (.inl (i, f))))) => .cbRetFalseL i f
        | .inr (.inr (.inr (.inr (.inr (.inl (i, f)))))) => .cbRetFalseR i f
        | .inr (.inr (.inr (.inr (.inr (.inr (.inl (i, f))))))) => .invRetTrue i f
        | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (i, f)))))))) => .invRetFalseR i f
        | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (i, f))))))))) => .invRetFalseL i f
        | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (i, f)))))))))) =>
            .invScanL i f
        | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (i, f)))))))))) => .invGoR i f
      invFun := fun
        | .extGoR i => .inl (.inl i)
        | .extRetL i => .inl (.inr (.inl i))
        | .extGoL i => .inl (.inr (.inr (.inl i)))
        | .extRetR i => .inl (.inr (.inr (.inr i)))
        | .cbGoL i f => .inr (.inl (i, f))
        | .cbScanR i f => .inr (.inr (.inl (i, f)))
        | .cbRetTrue i f => .inr (.inr (.inr (.inl (i, f))))
        | .cbRetFalseL i f => .inr (.inr (.inr (.inr (.inl (i, f)))))
        | .cbRetFalseR i f => .inr (.inr (.inr (.inr (.inr (.inl (i, f))))))
        | .invRetTrue i f => .inr (.inr (.inr (.inr (.inr (.inr (.inl (i, f)))))))
        | .invRetFalseR i f => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (i, f))))))))
        | .invRetFalseL i f => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (i, f)))))))))
        | .invScanL i f =>
            .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (i, f))))))))))
        | .invGoR i f =>
            .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (i, f))))))))))
      left_inv := fun x => by
        rcases x with (i | i | i | i) |
          (⟨i, f⟩ | ⟨i, f⟩ | ⟨i, f⟩ | ⟨i, f⟩ | ⟨i, f⟩ | ⟨i, f⟩ | ⟨i, f⟩ | ⟨i, f⟩ | ⟨i, f⟩ | ⟨i, f⟩)
          <;> rfl
      right_inv := fun x => by cases x <;> rfl }

/-- Tape index operated on by scan loop `id`. -/
@[expose] def scanTape {K : ℕ} : ScanId K → Fin K
  | .extGoR i | .extRetL i | .extGoL i | .extRetR i
  | .cbGoL i _ | .cbScanR i _ | .cbRetTrue i _ | .cbRetFalseL i _ | .cbRetFalseR i _
  | .invRetTrue i _ | .invRetFalseR i _ | .invRetFalseL i _ | .invScanL i _ | .invGoR i _ => i

/-- Head movement direction of scan loop `id`. -/
@[expose] def scanDir {K : ℕ} : ScanId K → SignType
  | .extGoR _ | .extRetR _ | .cbScanR _ _ | .cbRetFalseR _ _ | .invRetTrue _ _
  | .invRetFalseL _ _ | .invGoR _ _ => .pos
  | .extRetL _ | .extGoL _ | .cbGoL _ _ | .cbRetTrue _ _ | .cbRetFalseL _ _
  | .invRetFalseR _ _ | .invScanL _ _ => .neg

/-- Continuation predicate of scan loop `id`. -/
@[expose] def scanKeep {K : ℕ} : ScanId K → Option Bool → Option Bool → Bool
  | .cbScanR _ _ | .cbRetFalseL _ _ | .invRetFalseL _ _ | .invScanL _ _ => keepInBlank
  | _ => keepFalse

/-- Control states of `lmtTM M emptyAns` (operating on `K = k + 1` data + `K` marker tapes). -/
inductive LmtState (K : ℕ) (State : Type) [Fintype State]
    (M : MultiTapeTM K Bool State) where
  -- Boot, empty-input shortcut, and unique halt state
  /-- Initial boot state. -/
  | boot
  /-- Writes initial origin markers `some true` on all `K` marker tapes. -/
  | bootMark
  /-- Tour completed with answer `ans`, ready to halt on non-empty input. -/
  | tourDone (ans : Bool)
  /-- Unique halting state writing `some ans` and transitioning to `none`. -/
  | haltFinal (ans : Bool)
  -- Tour entry merge: peek cell `+1` of marker tape `0` to distinguish `S = 0` vs `S + 1 ≥ 1`
  /-- Step right on tape `0` to peek whether the fence has been extended (`fromExt`). -/
  | peekStartR (fromExt : Bool)
  /-- Test marker cell `+1` of tape `0` against `fromExt`. -/
  | peekTest (fromExt : Bool)
  /-- Step back left to origin on tape `0` and enter the initial tour scan. -/
  | peekBackL
  -- Single-step fence-extension writes and wall steps
  /-- Write `some false` at right wall `S + 1` of marker tape `i`. -/
  | extMarkR (i : Fin K)
  /-- Step right to `S + 2` on tape `i` before returning left. -/
  | extStepR (i : Fin K)
  /-- Write `some false` at left wall `-(S + 1)` of marker tape `i`. -/
  | extMarkL (i : Fin K)
  /-- Step left to `-(S + 2)` on tape `i` before returning right. -/
  | extStepL (i : Fin K)
  -- Generic 3-state Fredkin scan loops (`enter`, `move`, `test`)
  /-- Entry gate of Fredkin scan loop `id`. -/
  | scanEnter (id : ScanId K)
  /-- Single head step of Fredkin scan loop `id`. -/
  | scanMove (id : ScanId K)
  /-- Continuation/exit gate of Fredkin scan loop `id`. -/
  | scanTest (id : ScanId K)
  -- 3×2 split/merge gate between `cbScanR`/`invRetTrue`/`invRetFalseL`
  /-- Split on marker emptiness after `cbScanR`. -/
  | cbSplitIn (i : Fin K) (found : Option Bool)
  /-- Merge gate for the blank branch of `checkBlank⁻¹`. -/
  | invMergeT (i : Fin K) (found : Option Bool)
  /-- Merge gate for the non-blank branch of `checkBlank⁻¹`. -/
  | invMergeF (i : Fin K) (found : Option Bool)
  -- `checkInit` / `checkInit⁻¹` origin & `inputPos = 1` gates
  /-- Entry gate of `checkInit`: test whether all work heads are at origin `0`. -/
  | chk0 (found : Option Bool)
  /-- Exit gate of `checkInit⁻¹`: restore origin branch. -/
  | inv0 (found : Option Bool)
  /-- Step input head left by `1` to test `inPos = 1` during `checkInit`. -/
  | chk1StepL (found : Option Bool)
  /-- Step input head left by `1` during `checkInit⁻¹`. -/
  | inv1StepL (found : Option Bool)
  /-- Test whether left-shifted input cell is sentinel `none` (`checkInit`). -/
  | chk1Test (found : Option Bool)
  /-- Test whether left-shifted input cell is sentinel `none` (`checkInit⁻¹`). -/
  | inv1Test (found : Option Bool)
  /-- Step input head back right into the blank-tape check (`checkInit`). -/
  | chk1BackTrue (found : Option Bool)
  /-- Step input head back right to unwind into `inv0`. -/
  | chk1BackUp (found : Option Bool)
  /-- Reached after confirming `c_init`: halt if `found = some ans`, else extend fence. -/
  | atCInit (found : Option Bool)
  -- Core Euler tour states (unified `atChild` + Fredkin swaps)
  /-- At node state `q`, child cursor `idx`, and answer register `found`. -/
  | atChild (q : PaddedBdState State) (idx : Fin ((inSteps M q).length + 1)) (found : Option Bool)
  /-- Fredkin swap state after writing forward step `r` from a child. -/
  | fromUp (r : LmtStep K State) (found : Option Bool)
  /-- Lockstep forward head move along transition `r`. -/
  | moveFwd (r : LmtStep K State) (found : Option Bool)
  /-- Fence check immediately after `moveFwd r`. -/
  | afterMoveFwd (r : LmtStep K State) (found : Option Bool)
  /-- Lockstep backward head move along `-r`. -/
  | moveBack (r : LmtStep K State) (found : Option Bool)
  /-- Fredkin swap state after probing backward along `-r`. -/
  | fromProbe (r : LmtStep K State) (found : Option Bool)
  /-- Undo work-tape writes of `r` and descend into child `r.state`. -/
  | enterChild (r : LmtStep K State) (found : Option Bool)

private abbrev LmtStateEnc (K : ℕ) (State : Type) [Fintype State]
    (M : MultiTapeTM K Bool State) : Type :=
  (Unit ⊕ Unit ⊕ Bool ⊕ Bool ⊕ Bool ⊕ Bool ⊕ Unit) ⊕
  (Fin K ⊕ Fin K ⊕ Fin K ⊕ Fin K ⊕ ScanId K ⊕ ScanId K ⊕ ScanId K) ⊕
  ((Fin K × Option Bool) ⊕ (Fin K × Option Bool) ⊕ (Fin K × Option Bool)) ⊕
  (Option Bool ⊕ Option Bool ⊕ Option Bool ⊕ Option Bool ⊕ Option Bool ⊕ Option Bool ⊕
    Option Bool ⊕ Option Bool ⊕ Option Bool) ⊕
  ((Σ q : PaddedBdState State, Fin ((inSteps M q).length + 1) × Option Bool) ⊕
    (LmtStep K State × Option Bool) ⊕ (LmtStep K State × Option Bool) ⊕
    (LmtStep K State × Option Bool) ⊕ (LmtStep K State × Option Bool) ⊕
    (LmtStep K State × Option Bool) ⊕ (LmtStep K State × Option Bool))

private def lmtStateEnc {K : ℕ} {State : Type} [Fintype State] (M : MultiTapeTM K Bool State) :
    LmtState K State M → LmtStateEnc K State M
  | .boot => .inl (.inl ())
  | .bootMark => .inl (.inr (.inl ()))
  | .tourDone a => .inl (.inr (.inr (.inl a)))
  | .haltFinal a => .inl (.inr (.inr (.inr (.inl a))))
  | .peekStartR b => .inl (.inr (.inr (.inr (.inr (.inl b)))))
  | .peekTest b => .inl (.inr (.inr (.inr (.inr (.inr (.inl b))))))
  | .peekBackL => .inl (.inr (.inr (.inr (.inr (.inr (.inr ()))))))
  | .extMarkR i => .inr (.inl (.inl i))
  | .extStepR i => .inr (.inl (.inr (.inl i)))
  | .extMarkL i => .inr (.inl (.inr (.inr (.inl i))))
  | .extStepL i => .inr (.inl (.inr (.inr (.inr (.inl i)))))
  | .scanEnter id => .inr (.inl (.inr (.inr (.inr (.inr (.inl id))))))
  | .scanMove id => .inr (.inl (.inr (.inr (.inr (.inr (.inr (.inl id)))))))
  | .scanTest id => .inr (.inl (.inr (.inr (.inr (.inr (.inr (.inr id)))))))
  | .cbSplitIn i fl => .inr (.inr (.inl (.inl (i, fl))))
  | .invMergeT i fl => .inr (.inr (.inl (.inr (.inl (i, fl)))))
  | .invMergeF i fl => .inr (.inr (.inl (.inr (.inr (i, fl)))))
  | .chk0 fl => .inr (.inr (.inr (.inl (.inl fl))))
  | .inv0 fl => .inr (.inr (.inr (.inl (.inr (.inl fl)))))
  | .chk1StepL fl => .inr (.inr (.inr (.inl (.inr (.inr (.inl fl))))))
  | .inv1StepL fl => .inr (.inr (.inr (.inl (.inr (.inr (.inr (.inl fl)))))))
  | .chk1Test fl => .inr (.inr (.inr (.inl (.inr (.inr (.inr (.inr (.inl fl))))))))
  | .inv1Test fl => .inr (.inr (.inr (.inl (.inr (.inr (.inr (.inr (.inr (.inl fl)))))))))
  | .chk1BackTrue fl =>
      .inr (.inr (.inr (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl fl))))))))))
  | .chk1BackUp fl =>
      .inr (.inr (.inr (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl fl)))))))))))
  | .atCInit fl =>
      .inr (.inr (.inr (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr fl)))))))))))
  | .atChild q j fl => .inr (.inr (.inr (.inr (.inl ⟨q, j, fl⟩))))
  | .fromUp r fl => .inr (.inr (.inr (.inr (.inr (.inl (r, fl))))))
  | .moveFwd r fl => .inr (.inr (.inr (.inr (.inr (.inr (.inl (r, fl)))))))
  | .afterMoveFwd r fl => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (r, fl))))))))
  | .moveBack r fl => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (r, fl)))))))))
  | .fromProbe r fl =>
      .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (r, fl))))))))))
  | .enterChild r fl =>
      .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (r, fl))))))))))

private def lmtStateDec {K : ℕ} {State : Type} [Fintype State] (M : MultiTapeTM K Bool State) :
    LmtStateEnc K State M → LmtState K State M
  | .inl (.inl ()) => .boot
  | .inl (.inr (.inl ())) => .bootMark
  | .inl (.inr (.inr (.inl a))) => .tourDone a
  | .inl (.inr (.inr (.inr (.inl a)))) => .haltFinal a
  | .inl (.inr (.inr (.inr (.inr (.inl b))))) => .peekStartR b
  | .inl (.inr (.inr (.inr (.inr (.inr (.inl b)))))) => .peekTest b
  | .inl (.inr (.inr (.inr (.inr (.inr (.inr ())))))) => .peekBackL
  | .inr (.inl (.inl i)) => .extMarkR i
  | .inr (.inl (.inr (.inl i))) => .extStepR i
  | .inr (.inl (.inr (.inr (.inl i)))) => .extMarkL i
  | .inr (.inl (.inr (.inr (.inr (.inl i))))) => .extStepL i
  | .inr (.inl (.inr (.inr (.inr (.inr (.inl id)))))) => .scanEnter id
  | .inr (.inl (.inr (.inr (.inr (.inr (.inr (.inl id))))))) => .scanMove id
  | .inr (.inl (.inr (.inr (.inr (.inr (.inr (.inr id))))))) => .scanTest id
  | .inr (.inr (.inl (.inl (i, fl)))) => .cbSplitIn i fl
  | .inr (.inr (.inl (.inr (.inl (i, fl))))) => .invMergeT i fl
  | .inr (.inr (.inl (.inr (.inr (i, fl))))) => .invMergeF i fl
  | .inr (.inr (.inr (.inl (.inl fl)))) => .chk0 fl
  | .inr (.inr (.inr (.inl (.inr (.inl fl))))) => .inv0 fl
  | .inr (.inr (.inr (.inl (.inr (.inr (.inl fl)))))) => .chk1StepL fl
  | .inr (.inr (.inr (.inl (.inr (.inr (.inr (.inl fl))))))) => .inv1StepL fl
  | .inr (.inr (.inr (.inl (.inr (.inr (.inr (.inr (.inl fl)))))))) => .chk1Test fl
  | .inr (.inr (.inr (.inl (.inr (.inr (.inr (.inr (.inr (.inl fl))))))))) => .inv1Test fl
  | .inr (.inr (.inr (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl fl)))))))))) =>
      .chk1BackTrue fl
  | .inr (.inr (.inr (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl fl))))))))))) =>
      .chk1BackUp fl
  | .inr (.inr (.inr (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr fl))))))))))) =>
      .atCInit fl
  | .inr (.inr (.inr (.inr (.inl ⟨q, j, fl⟩)))) => .atChild q j fl
  | .inr (.inr (.inr (.inr (.inr (.inl (r, fl)))))) => .fromUp r fl
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl (r, fl))))))) => .moveFwd r fl
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (r, fl)))))))) => .afterMoveFwd r fl
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (r, fl))))))))) => .moveBack r fl
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (r, fl)))))))))) => .fromProbe r fl
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (r, fl)))))))))) =>
      .enterChild r fl

private theorem finite_lmtState {K : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM K Bool State) : Finite (LmtState K State M) := by
  classical
  have h1 : Finite (Unit ⊕ Unit ⊕ Bool ⊕ Bool ⊕ Bool ⊕ Bool ⊕ Unit) := inferInstance
  have h2 : Finite (Fin K ⊕ Fin K ⊕ Fin K ⊕ Fin K ⊕ ScanId K ⊕ ScanId K ⊕ ScanId K) :=
    inferInstance
  have h3 : Finite ((Fin K × Option Bool) ⊕ (Fin K × Option Bool) ⊕ (Fin K × Option Bool)) :=
    inferInstance
  have h4 : Finite (Option Bool ⊕ Option Bool ⊕ Option Bool ⊕ Option Bool ⊕ Option Bool ⊕
      Option Bool ⊕ Option Bool ⊕ Option Bool ⊕ Option Bool) := inferInstance
  have h5 : Finite (Σ q : PaddedBdState State, Fin ((inSteps M q).length + 1) × Option Bool) :=
    Finite.of_fintype _
  have h6 : Finite (LmtStep K State × Option Bool) := Finite.of_fintype _
  have h7 : Finite
      ((Σ q : PaddedBdState State, Fin ((inSteps M q).length + 1) × Option Bool) ⊕
        (LmtStep K State × Option Bool) ⊕ (LmtStep K State × Option Bool) ⊕
        (LmtStep K State × Option Bool) ⊕ (LmtStep K State × Option Bool) ⊕
        (LmtStep K State × Option Bool) ⊕ (LmtStep K State × Option Bool)) := inferInstance
  have h8 : Finite (LmtStateEnc K State M) := inferInstance
  exact Finite.of_injective (lmtStateEnc M)
    (Function.LeftInverse.injective (g := lmtStateDec M) fun x => by cases x <;> rfl)

noncomputable instance instFiniteLmtState {K : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM K Bool State) : Finite (LmtState K State M) :=
  finite_lmtState M

/-! ### Transition function and machine definition -/

section MachineDef

variable {k : ℕ} {State : Type} [Fintype State]

/-- Target state when a scan loop `id` exits (`K = k + 1` ensures `0 : Fin K` and `Fin.last k`
exist). -/
@[expose] def scanExit (M : MultiTapeTM (k + 1) Bool State) :
    ScanId (k + 1) → LmtState (k + 1) State M
  | .extGoR i => .extMarkR i
  | .extRetL i => .scanEnter (.extGoL i)
  | .extGoL i => .extMarkL i
  | .extRetR i =>
    if h : i.val + 1 < k + 1 then .scanEnter (.extGoR ⟨i.val + 1, h⟩)
    else .peekStartR true
  | .cbGoL i f => .scanEnter (.cbScanR i f)
  | .cbScanR i f => .cbSplitIn i f
  | .cbRetTrue i f =>
    if h : i.val + 1 < k + 1 then .scanEnter (.cbGoL ⟨i.val + 1, h⟩ f)
    else .atCInit f
  | .cbRetFalseL i f => .scanEnter (.cbRetFalseR i f)
  | .cbRetFalseR i f => .scanEnter (.invRetFalseR i f)
  | .invRetTrue i f => .invMergeT i f
  | .invRetFalseR i f => .scanEnter (.invRetFalseL i f)
  | .invRetFalseL i f => .invMergeF i f
  | .invScanL i f => .scanEnter (.invGoR i f)
  | .invGoR i f =>
    if h : 0 < i.val then .scanEnter (.invRetTrue ⟨i.val - 1, by omega⟩ f)
    else .inv1StepL f

/-- Index `0 : Fin ((inSteps M .init).length + 1)`. -/
@[expose] def initZeroIdx (M : MultiTapeTM (k + 1) Bool State) :
    Fin ((inSteps M .init).length + 1) :=
  ⟨0, Nat.succ_pos _⟩

/-- Match predicate tested at `fromProbe r` / `fromUp r`: inside fence, matching input symbol,
and matching post-write data symbols. -/
@[expose] noncomputable def probeMatchBool (M : MultiTapeTM (k + 1) Bool State)
    (r : LmtStep (k + 1) State) (inp : Option Bool) (w : Fin ((k + 1) + (k + 1)) → Option Bool) :
    Bool :=
  inFenceBool w && decide (inp = r.input ∧ ∀ i : Fin (k + 1), wData w i = lmtPostWork M r i)

/-- Complete transition function of `lmtTM M emptyAns`: zero error states, every live transition
locally bijective. -/
@[expose] noncomputable def lmtTr (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool) :
    LmtState (k + 1) State M → Option Bool → (Fin ((k + 1) + (k + 1)) → Option Bool) →
      Action ((k + 1) + (k + 1)) Bool (LmtState (k + 1) State M) := fun st inp w =>
  match st with
  | .boot =>
    match inp with
    | none => noopAct (some (.haltFinal emptyAns))
    | some _ => noopAct (some .bootMark)
  | .bootMark =>
    allMarkWriteAct (fun i => cycleOptBool (wMark w i)) (some (.peekStartR false))
  | .tourDone ans =>
    match inp with
    | none =>
      if ans = emptyAns then noopAct (some .bootMark)
      else noopAct (some (.haltFinal ans))
    | some _ => noopAct (some (.haltFinal ans))
  | .haltFinal ans =>
    { inputTape := 0, workTapes := fun _ => (none, 0), output := some ans, state := none }
  | .peekStartR fromExt =>
    singleMoveAct 0 .pos (some (.peekTest fromExt))
  | .peekTest fromExt =>
    let isExt : Bool := decide (wMark w 0 = some false)
    if fromExt == isExt then noopAct (some .peekBackL)
    else noopAct (some .boot)
  | .peekBackL =>
    singleMoveAct 0 .neg (some (.scanEnter (.invRetTrue (Fin.last k) none)))
  | .extMarkR i =>
    markWriteAct i (cycleOptBoolInv (wMark w i)) (some (.extStepR i))
  | .extStepR i =>
    singleMoveAct i .pos (some (.scanEnter (.extRetL i)))
  | .extMarkL i =>
    markWriteAct i (cycleOptBoolInv (wMark w i)) (some (.extStepL i))
  | .extStepL i =>
    singleMoveAct i .neg (some (.scanEnter (.extRetR i)))
  | .scanEnter id =>
    let i := scanTape id
    if scanKeep id (wMark w i) (wData w i) then noopAct (some (scanExit M id))
    else noopAct (some (.scanMove id))
  | .scanMove id =>
    singleMoveAct (scanTape id) (scanDir id) (some (.scanTest id))
  | .scanTest id =>
    let i := scanTape id
    if scanKeep id (wMark w i) (wData w i) then noopAct (some (.scanMove id))
    else noopAct (some (scanExit M id))
  | .cbSplitIn i f =>
    if (wMark w i).isNone then noopAct (some (.scanEnter (.cbRetTrue i f)))
    else noopAct (some (.scanEnter (.cbRetFalseL i f)))
  | .invMergeT i f =>
    if (wMark w i).isNone then noopAct (some (.scanEnter (.invScanL i f)))
    else noopAct (some (.scanEnter (.cbRetTrue i f)))
  | .invMergeF i f =>
    if (wMark w i).isNone then noopAct (some (.scanEnter (.cbRetFalseL i f)))
    else noopAct (some (.scanEnter (.invScanL i f)))
  | .chk0 f =>
    if atOriginBool w then noopAct (some (.chk1StepL f))
    else noopAct (some (.atChild .init (initZeroIdx M) f))
  | .inv0 f =>
    if atOriginBool w then noopAct (some (.atChild .init (initZeroIdx M) f))
    else noopAct (some (.chk1StepL f))
  | .chk1StepL f =>
    lockstepMoveAct (-1) (fun _ => 0) (some (.chk1Test f))
  | .inv1StepL f =>
    lockstepMoveAct (-1) (fun _ => 0) (some (.inv1Test f))
  | .chk1Test f =>
    if inp.isNone then noopAct (some (.chk1BackTrue f))
    else noopAct (some (.chk1BackUp f))
  | .inv1Test f =>
    if inp.isNone then noopAct (some (.chk1BackUp f))
    else noopAct (some (.chk1BackTrue f))
  | .chk1BackTrue f =>
    lockstepMoveAct 1 (fun _ => 0) (some (.scanEnter (.cbGoL 0 f)))
  | .chk1BackUp f =>
    lockstepMoveAct 1 (fun _ => 0) (some (.inv0 f))
  | .atCInit f =>
    match f with
    | some ans => noopAct (some (.tourDone ans))
    | none => noopAct (some (.scanEnter (.extGoR 0)))
  | .atChild q idx f =>
    if hlt : idx.val < (inSteps M q).length then
      let r := (inSteps M q)[idx.val]'hlt
      if inFenceBool w then noopAct (some (.moveBack r f))
      else noopAct (some (.atChild q ⟨idx.val + 1, by omega⟩ f))
    else
      if hok : lmtInpOk q inp = true then
        let r : LmtStep (k + 1) State := ⟨q, inp, wData w, hok⟩
        let act := paddedBoundaryTr M q inp (wData w)
        dataWriteAct (fun i => (act.workTapes i).1) (some (.fromUp r f))
      else
        match q with
        | .init => noopAct (some (.chk0 f))
        | .halt ans _ => noopAct (some (.atChild q ⟨0, Nat.succ_pos _⟩ (toggleAns ans f)))
        | _ => noopAct (some (.atChild q ⟨0, Nat.succ_pos _⟩ f))
  | .fromUp r f =>
    if probeMatchBool M r inp w then noopAct (some (.moveFwd r f))
    else noopAct (some (.enterChild r f))
  | .moveFwd r f =>
    let act := r.action M
    lockstepMoveAct act.inputTape (fun i => (act.workTapes i).2) (some (.afterMoveFwd r f))
  | .afterMoveFwd r f =>
    let q' := lmtStepNext M r
    let j := stepIdx M r
    if inFenceBool w then
      noopAct (some (.atChild q' ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ f))
    else noopAct (some (.moveBack r f))
  | .moveBack r f =>
    let act := r.action M
    lockstepMoveAct (-act.inputTape) (fun i => -(act.workTapes i).2) (some (.fromProbe r f))
  | .fromProbe r f =>
    if probeMatchBool M r inp w then noopAct (some (.enterChild r f))
    else noopAct (some (.moveFwd r f))
  | .enterChild r f =>
    if inp = r.input ∧ ∀ i : Fin (k + 1), wData w i = lmtPostWork M r i then
      let nextSt : LmtState (k + 1) State M :=
        match r.state with
        | .init => .chk0 f
        | q => .atChild q ⟨0, Nat.succ_pos _⟩ f
      dataWriteAct (fun i => some (r.work i)) (some nextSt)
    else
      noopAct (some (.fromUp r f))

/-- The Lange–McKenzie–Tapp (2000) iterative-deepening reversible Euler-tour machine on
`2 * (k + 1)` work tapes. -/
@[expose] noncomputable def lmtTM (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool) :
    MultiTapeTM ((k + 1) + (k + 1)) Bool (LmtState (k + 1) State M) :=
  ofTr .boot (lmtTr M emptyAns)

@[simp] theorem lmtTM_tr (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool)
    (q : LmtState (k + 1) State M) (inp : Option Bool)
    (w : Fin ((k + 1) + (k + 1)) → Option Bool) :
    (lmtTM M emptyAns).tr q inp w = lmtTr M emptyAns q inp w :=
  tr_ofTr _ _ _ _ _

/-- Toggles the answer register `f` by `ans` when `q = .halt ans _`, and leaves `f` unchanged
otherwise. -/
@[expose] def toggleIfHalt : PaddedBdState State → Option Bool → Option Bool
  | .halt ans _, f => toggleAns ans f
  | _, f => f

/-- Congruence lemma for `LmtState.atChild` along equal control states and equal index values. -/
theorem atChild_congr {K : ℕ} {M : MultiTapeTM K Bool State} {q₁ q₂ : PaddedBdState State}
    {j₁ : Fin ((inSteps M q₁).length + 1)} {j₂ : Fin ((inSteps M q₂).length + 1)}
    {f : Option Bool} (hq : q₁ = q₂) (hj : j₁.val = j₂.val) :
    LmtState.atChild (M := M) q₁ j₁ f = LmtState.atChild q₂ j₂ f := by
  subst hq
  congr 1
  exact Fin.ext hj

end MachineDef

end Cslib.Complexity.LangeMcKenzieTapp
