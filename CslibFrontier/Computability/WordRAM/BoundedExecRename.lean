/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.BoundedExec

/-!
# Register-Renaming Transport for Frontier-Bounded Word-RAM Executions

Transports `Op.BoundedAccess`, `ExecBoundedExact`, and `ExecBounded` along any injective register
renaming `f : Fin r → Fin r'`, matching `ExecWithin.rename`
(`CslibFrontier.Computability.WordRAM.Structured`) for frontier-bounded executions without
duplicating the `Op.BoundedAccess` case split across callers.

## Main results

* `Cslib.WordRAM.Op.boundedAccess_rename_iff`: `Op.BoundedAccess` commutes with `Op.rename`.
* `Cslib.WordRAM.ExecBoundedExact.rename`: injective register renaming for `ExecBoundedExact`.
* `Cslib.WordRAM.ExecBounded.rename`: injective register renaming for `ExecBounded`.
-/

public section

namespace Cslib.WordRAM

/-- Memory-access bound checks commute with register renaming `Op.rename`. -/
theorem Op.boundedAccess_rename_iff {B : Basis} {r r' L : ℕ} {f : Fin r → Fin r'}
    (o : Op B r) (x : Data r') :
    (o.rename f).BoundedAccess L x ↔ o.BoundedAccess L (x.comap f) := by
  cases o <;> rfl

/-- Rename registers in an `ExecBoundedExact` execution along an injective map `f`. -/
theorem ExecBoundedExact.rename {B : Basis} {r r' w L n : ℕ} {f : Fin r → Fin r'}
    (hf : f.Injective) {c : Code B r} {x' : Data r'} {y : Data r}
    (h : ExecBoundedExact w L c (x'.comap f) y n) :
    ExecBoundedExact w L (c.rename f) x' (y.extend f x') n := by
  have hmap : Program.Exec (boundedInstructionSet w L B r') (c.rename f)
      ((x'.comap f).extend f x') (y.extend f x') n := by
    apply Program.Exec.map (I := boundedInstructionSet w L B r)
      (J := boundedInstructionSet w L B r')
      (state := fun u : Data r => u.extend f x')
      (op := GenericOp.rename f) (test := Cond.rename f) _ _ h
    · rintro (o | draw) u v he
      · obtain ⟨hb, ho⟩ := boundedInstructionSet_eval_eq_some.mp he
        refine boundedInstructionSet_eval_eq_some.mpr ⟨?_, ?_⟩
        · exact (Op.boundedAccess_rename_iff o _).mpr
            (by simpa only [Data.comap_extend hf] using hb)
        · simp [Op.eval_rename hf, Data.comap_extend hf, ho, Data.extend_extend hf]
      · cases he
    · intro cond u
      change (Cond.rename f cond).Holds (u.extend f x') ↔ cond.Holds u
      rw [Cond.holds_rename, Data.comap_extend hf]
  rwa [Data.extend_comap hf x'] at hmap

/-- Rename registers in an `ExecBounded` execution along an injective map `f`. -/
theorem ExecBounded.rename {B : Basis} {r r' w L T : ℕ} {f : Fin r → Fin r'}
    (hf : f.Injective) {c : Code B r} {x' : Data r'} {y : Data r}
    (h : ExecBounded w L c (x'.comap f) y T) :
    ExecBounded w L (c.rename f) x' (y.extend f x') T :=
  let ⟨n, hn, he⟩ := h
  ⟨n, hn, he.rename hf⟩

end Cslib.WordRAM
