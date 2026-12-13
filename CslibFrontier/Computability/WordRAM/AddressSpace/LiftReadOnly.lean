/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.AddressSpace.Lift
public import CslibFrontier.Computability.WordRAM.StoreFree

/-!
# Read-only lifting of store-free bounded word-RAM programs

This module lifts single-memory structured `Cslib.WordRAM.Code` onto any port `t : ι` of an
`AddressSpaceSig ι` without requiring `canWrite`, forwarding loads to port `t` and mapping
unreachable `store a s` leaves to `copy a a`. When the source program satisfies `IsStoreFreeCode`,
`ExecBounded` lifts into `CodeExecPeak` with identical step budget, unchanged address spaces, and
exact initial frontier peaks, needing no register-fit or port-width lower-bound hypothesis.

## Main definitions

* `Cslib.WordRAM.AddressSpace.liftReadOnlyOp`, `Cslib.WordRAM.AddressSpace.Code.ofCodeReadOnly`:
  read-only embedding of `WordRAM.Op` and `WordRAM.Code` onto an arbitrary port `t`.

## Main results

* `Cslib.WordRAM.AddressSpace.CodeExecPeak.of_execBounded_storeFree`: deterministic bounded lifting
  of store-free executions into `CodeExecPeak`.
-/

public section

namespace Cslib.WordRAM.AddressSpace

variable {ι : Type*} {σ : AddressSpaceSig ι} {B : Basis} {r : ℕ}

/-- Lift a `WordRAM.Op` onto an arbitrary port `t` of `σ`, mapping `store a s` to `copy a a` so no
`canWrite` witness is needed. -/
@[expose] def liftReadOnlyOp {ι : Type*} {σ : AddressSpaceSig ι} (t : ι) :
    WordRAM.Op B r → Op σ B r
  | .const d v => .const d v
  | .copy d s => .copy d s
  | .alu f d args => .alu f d args
  | .load d a => .load d t a
  | .store a _ => .copy a a

/-- Lift structured `WordRAM.Code` onto an arbitrary port `t` via `liftReadOnlyOp`, forwarding
`rand` to `Atom.rand` and preserving control flow. -/
@[expose] def Code.ofCodeReadOnly {ι : Type*} {σ : AddressSpaceSig ι} (t : ι)
    (c : WordRAM.Code B r) : Code σ B r :=
  c.map (fun
    | .inl o => .op (liftReadOnlyOp t o)
    | .inr (dst, src) => .rand dst src) id

private theorem exec_ofCodeReadOnly [DecidableEq ι] {w L n : ℕ} {t : ι} {c : WordRAM.Code B r}
    {s : AddressSpaceStore ι} {u y : WordRAM.Data r}
    (hL : L ≤ (s t).frontier) (hmem : ∀ a < L, Fits w ((s t).mem a))
    (hc : IsStoreFreeCode c) (hu : u.mem = (s t).mem)
    (h : ExecBoundedExact w L c u y n) :
    y.mem = (s t).mem ∧
      Cslib.Program.Exec (instructionSet w σ B r) (Code.ofCodeReadOnly t c)
        ⟨u.regs, s⟩ ⟨y.regs, s⟩ n := by
  induction h with
  | skip => exact ⟨hu, .skip⟩
  | @op o a b hb he =>
    cases o with
    | const d v =>
      obtain ⟨hv, rfl⟩ := WordRAM.Data.put_eq_some.mp he
      exact ⟨hu, Cslib.Program.Exec.op (Data.put_eq_some.mpr ⟨hv, rfl⟩)⟩
    | copy d src =>
      cases he
      exact ⟨hu, Cslib.Program.Exec.op rfl⟩
    | alu f d args =>
      obtain ⟨v, hinterp, hv, rfl⟩ := WordRAM.Op.eval_alu_eq_some.mp he
      exact ⟨hu, Cslib.Program.Exec.op
        (Option.bind_eq_some_iff.mpr ⟨v, hinterp, Data.put_eq_some.mpr ⟨hv, rfl⟩⟩)⟩
    | load d addr =>
      cases he
      have ha : a.regs addr < (s t).frontier := lt_of_lt_of_le hb hL
      refine ⟨hu, Cslib.Program.Exec.op (Option.bind_eq_some_iff.mpr ⟨(s t).mem (a.regs addr),
        by simp [AddressSpace.read?, ha],
        Data.put_eq_some.mpr ⟨hmem _ hb, by simp [Data.set, hu]⟩⟩)⟩
    | store _ _ => exact hc.elim
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨hm₁, he₁⟩ := ih₁ hc.1 hu
    obtain ⟨hm₂, he₂⟩ := ih₂ hc.2 hm₁
    exact ⟨hm₂, he₁.seq he₂⟩
  | branch_pos hcd _ ih =>
    obtain ⟨hm, he⟩ := ih hc.1 hu
    exact ⟨hm, .branch_pos ((cond_holds_congr_mem _ _ _).mpr hcd) he⟩
  | branch_neg hcd _ ih =>
    obtain ⟨hm, he⟩ := ih hc.2 hu
    exact ⟨hm, .branch_neg (mt (cond_holds_congr_mem _ _ _).mp hcd) he⟩
  | loop_exit hcd => exact ⟨hu, .loop_exit (mt (cond_holds_congr_mem _ _ _).mp hcd)⟩
  | loop_iter hcd _ _ ihb ihl =>
    obtain ⟨hm₁, he₁⟩ := ihb hc hu
    obtain ⟨hm₂, he₂⟩ := ihl hc hm₁
    exact ⟨hm₂, .loop_iter ((cond_holds_congr_mem _ _ _).mpr hcd) he₁ he₂⟩
  | loopUntil_exit hcd => exact ⟨hu, .loopUntil_exit ((cond_holds_congr_mem _ _ _).mpr hcd)⟩
  | loopUntil_iter hcd _ _ ihb ihl =>
    obtain ⟨hm₁, he₁⟩ := ihb hc hu
    obtain ⟨hm₂, he₂⟩ := ihl hc hm₁
    exact ⟨hm₂, .loopUntil_iter (mt (cond_holds_congr_mem _ _ _).mp hcd) he₁ he₂⟩

/-- Lift an `L`-bounded execution of store-free code `c` on `x.toWordRAMData t` into `CodeExecPeak`
on `Code.ofCodeReadOnly t c`, leaving every address space unchanged and recording initial frontiers
as exact peaks. No `canWrite`, register-fit, or `w ≤ width` bound is required since no store runs.
-/
theorem CodeExecPeak.of_execBounded_storeFree [DecidableEq ι] {w L T : ℕ} {t : ι}
    {c : WordRAM.Code B r} {x : Data ι r} {y : WordRAM.Data r}
    (hc : IsStoreFreeCode c) (hL : L ≤ (x.addressSpaces t).frontier)
    (hmem : ∀ a < L, Fits w ((x.addressSpaces t).mem a))
    (h : ExecBounded w L c (x.toWordRAMData t) y T) :
    CodeExecPeak (σ := σ) w (Code.ofCodeReadOnly t c) x
      (fun z peak => z = ⟨y.regs, x.addressSpaces⟩ ∧
        ∀ i, peak i = (x.addressSpaces i).frontier) T :=
  let ⟨_, hn, hex⟩ := h
  (of_program_exec (exec_ofCodeReadOnly (σ := σ) hL hmem hc rfl hex).2).mono
    (fun _ _ ⟨hz, hp⟩ => ⟨hz, congrFun hp⟩) hn

/-! ## Boundary witness -/

section Examples

private def exROSig : AddressSpaceSig Unit := fun () => .readOnly

private def exROInit : Data Unit 2 :=
  Data.init fun () => AddressSpace.ofList 2 [3]

-- Boundary: loads from a `.readOnly` port whose cell width `2` is strictly below `w = 8`.
private example : CodeExecPeak (σ := exROSig) (B := .exact) 8
    (Code.ofCodeReadOnly () (.op (.load 1 0))) exROInit
    (fun z pk => z.regs 1 = 3 ∧ z.addressSpaces = exROInit.addressSpaces ∧ pk () = 1) 1 := by
  have hb : ExecBounded (B := .exact) 8 1 (.op (.load 1 0)) (exROInit.toWordRAMData ())
      ((exROInit.toWordRAMData ()).set 1 3) 1 :=
    ExecBounded.load (by decide)
  exact (CodeExecPeak.of_execBounded_storeFree (σ := exROSig) (L := 1) (c := .op (.load 1 0))
    trivial le_rfl
    (fun a ha => by
      have : a = 0 := by omega
      subst this
      decide) hb).mono (fun _ _ ⟨hz, hpk⟩ => hz ▸ ⟨rfl, rfl, hpk ()⟩) le_rfl

end Examples

end Cslib.WordRAM.AddressSpace

end
