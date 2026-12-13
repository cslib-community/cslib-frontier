/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.FourRussians.Defs
public import CslibFrontier.Computability.WordRAM.FourRussians.Expand

/-!
# Shared Macro-Expansion and Register-Clearing Lowering Helpers

Provides shared register-clearing, register-only predicate lifting, input-width-cap macro
expansion, and custom-op evaluation unpacking infrastructure shared by
`CslibFrontier.Computability.WordRAM.FourRussians.Lowering.FriendlyCompat` and
`CslibFrontier.Computability.WordRAM.FourRussians.Lowering`, without importing `Compile`.

## Main definitions

* `Cslib.WordRAM.FourRussians.clearMappedCode`: sequence zeroing a mapped block of registers.

## Main results

* `Cslib.WordRAM.FourRussians.clearMappedCode_not_readsWidth`,
  `Cslib.WordRAM.FourRussians.clearMappedCode_execBounded`: width independence and bounded
  execution specification for `clearMappedCode`.
* `Cslib.WordRAM.FourRussians.isRegOnlyCode_allOps`,
  `Cslib.WordRAM.FourRussians.isRegOnlyOp_mem_eq`: `Code.AllOps` lifting and memory
  preservation for register-only operations.
* `Cslib.WordRAM.FourRussians.expandCode_capBitOps`,
  `Cslib.WordRAM.FourRussians.pairData_bounded`,
  `Cslib.WordRAM.FourRussians.expandCode_extendBitOps_execBounded`: cap-stripping agreement,
  two-register initial boundedness, and invariant-preserving macro-expansion simulation.
* `Cslib.WordRAM.FourRussians.extendBitOps_interp_inr`,
  `Cslib.WordRAM.FourRussians.extendBitOps_aluInr_some`: custom-operation evaluation unpacking
  for `extendBitOps`.
-/

public section

namespace Cslib.WordRAM.FourRussians

open Cslib.WordRAM

/-- Zero the mapped registers `f 0, ..., f (m - 1)` in sequence. -/
@[expose] def clearMappedCode {N : ℕ} : {m : ℕ} → (Fin m → Fin N) → Code .standard N
  | 0, _ => .skip
  | m + 1, f =>
    .seq (clearMappedCode (fun j : Fin m => f j.castSucc)) (.op (.const (f (Fin.last m)) 0))

/-- Register clearing with `clearMappedCode` never inspects the machine word width. -/
theorem clearMappedCode_not_readsWidth {N : ℕ} :
    ∀ {m : ℕ} (f : Fin m → Fin N), ¬(clearMappedCode f).ReadsWidth
  | 0, _ => id
  | _ + 1, _ => not_or.mpr ⟨clearMappedCode_not_readsWidth _, id⟩

/-- Executing `clearMappedCode f` clears every mapped register in `m` steps while preserving memory
and all unmapped registers. -/
theorem clearMappedCode_execBounded {N w L : ℕ} :
    ∀ {m : ℕ} (f : Fin m → Fin N) (d : Data N),
      ∃ y, ExecBounded w L (clearMappedCode f) d y m ∧ y.mem = d.mem ∧
        (∀ j : Fin m, y.regs (f j) = 0) ∧
        (∀ reg : Fin N, (∀ j : Fin m, f j ≠ reg) → y.regs reg = d.regs reg)
  | 0, _, d => ⟨d, ExecBoundedExact.skip.within, rfl, fun j => j.elim0, fun _ _ => rfl⟩
  | m + 1, f, d => by
    obtain ⟨y₁, hy₁, hm₁, h0, hpres⟩ :=
      clearMappedCode_execBounded (fun j : Fin m => f j.castSucc) d
    refine ⟨y₁.set (f (Fin.last m)) 0, hy₁.seq (.const (fits_zero w)), hm₁,
      Fin.lastCases (by simp [Data.set]) fun k => by
        by_cases hfl : f k.castSucc = f (Fin.last m) <;> simp [Data.set, hfl, h0 k],
      fun reg hne => by simp [Data.set, Function.update_of_ne (hne (Fin.last m)).symm,
        hpres reg fun k => hne k.castSucc]⟩

/-- Every operation in an `IsRegOnlyCode` program satisfies `IsRegOnlyOp`. -/
theorem isRegOnlyCode_allOps {B : Basis} {r : ℕ} {c : Code B r} (h : IsRegOnlyCode c) :
    Code.AllOps IsRegOnlyOp c := by
  induction c with
  | skip => trivial
  | rand => exact h.elim
  | op => exact h
  | seq _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | branch _ _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | loop _ _ ih | loopUntil _ _ ih => exact ih h

/-- Evaluating a register-only operation leaves machine memory unchanged. -/
theorem isRegOnlyOp_mem_eq {B : Basis} {r w : ℕ} {o : Op B r} {z u : Data r}
    (ho : IsRegOnlyOp o) (heo : o.eval w z = some u) : u.mem = z.mem :=
  funext fun a => Op.eval_modifies heo a (by
    cases o <;> simp_all [IsRegOnlyOp, Op.probes, Probe.writes])

/-- Expanding `capBitOps kMax c` matches expanding `c` when the per-operation compilers agree on
every operation constructor. -/
theorem expandCode_capBitOps {B : Basis} {q r r' : ℕ} {ops : Fin q → BitOp}
    {cF : Op (extendBitOps B ops (fun _ => none)) r → Code .standard r'}
    {cC : (kMax : ℕ) → Op (extendBitOps B ops (fun _ => some kMax)) r → Code .standard r'}
    (h1 : ∀ kMax d v, cC kMax (.const d v) = cF (.const d v))
    (h2 : ∀ kMax d s, cC kMax (.copy d s) = cF (.copy d s))
    (h3 : ∀ kMax f d args, cC kMax (.alu (.inl f) d args) = cF (.alu (.inl f) d args))
    (h4 : ∀ kMax i d args, cC kMax (.alu (.inr i) d args) = cF (.alu (.inr i) d args))
    (h5 : ∀ kMax d a, cC kMax (.load d a) = cF (.load d a))
    (h6 : ∀ kMax a s, cC kMax (.store a s) = cF (.store a s))
    (liftReg : Fin r → Fin r') (kMax : ℕ) (c : Code (extendBitOps B ops (fun _ => none)) r) :
    expandCode (cC kMax) liftReg (capBitOps kMax c) = expandCode cF liftReg c := by
  induction c with
  | skip | rand _ _ => rfl
  | op o =>
    cases o with
    | const d v => exact h1 kMax d v
    | copy d s => exact h2 kMax d s
    | alu f d args => cases f with | inl f => exact h3 _ f _ _ | inr i => exact h4 _ i _ _
    | load d a => exact h5 kMax d a
    | store a s => exact h6 kMax a s
  | seq _ _ ih1 ih2 => exact congrArg₂ Code.seq ih1 ih2
  | branch _ _ _ ih1 ih2 => exact congrArg₂ (Code.branch _) ih1 ih2
  | loop _ _ ih => exact congrArg (Code.loop _) ih
  | loopUntil _ _ ih => exact congrArg (Code.loopUntil _) ih

/-- Placing two word-fitting values into registers `a, b` of an otherwise zero register file
produces a `Data.Bounded w` state whenever memory entries fit in `w`. -/
theorem pairData_bounded {r w : ℕ} (a b : Fin r) {va vb : ℕ} {mem : ℕ → ℕ}
    (ha : Fits w va) (hb : Fits w vb) (hm : ∀ addr, Fits w (mem addr)) :
    ({ regs := Function.update (Function.update (fun _ => 0) a va) b vb,
       mem := mem } : Data r).Bounded w :=
  ⟨fun i => by
    by_cases h1 : i = b
    · simpa [h1] using hb
    by_cases h2 : i = a
    · simpa [h2, show a ≠ b from h2 ▸ h1] using ha
    simp [h1, h2, fits_zero], hm⟩

private theorem expandCode_stdOp_execBounded {q r N w lim K : ℕ} {ops : Fin q → BitOp}
    {caps? : Fin q → Option ℕ} (regMap : Fin r → Fin N) (emb : Data r → Data N)
    (compileOp : Op (extendBitOps .standard ops caps?) r → Code .standard N)
    (hK : 1 ≤ K) (hconst : ∀ d v, compileOp (.const d v) = .op (.const (regMap d) v))
    (hcopy : ∀ d s, compileOp (.copy d s) = .op (.copy (regMap d) (regMap s)))
    (halu_std : ∀ g d args,
      compileOp (.alu (Sum.inl g) d args) = .op (.alu g (regMap d) (regMap ∘ args)))
    (hreg : ∀ z a, (emb z).regs (regMap a) = z.regs a)
    (hset : ∀ z a v, emb (z.set a v) = (emb z).set (regMap a) v)
    (o : Op (extendBitOps .standard ops caps?) r) (z u : Data r)
    (ho : IsRegOnlyOp o) (hno : ∀ i d args, o ≠ .alu (Sum.inr i) d args)
    (heo : o.eval w z = some u) :
    ExecBounded w lim (compileOp o) (emb z) (emb u) K := by
  cases o with
  | const d v =>
    simp only [Op.eval_const, Data.put] at heo
    split_ifs at heo with hv
    obtain rfl := Option.some.inj heo
    exact hconst d v ▸ (hset z d v).symm ▸ (ExecBounded.const hv).mono hK
  | copy d s =>
    obtain rfl := Option.some.inj (by simpa [Op.eval] using heo)
    rw [hcopy d s, hset, ← hreg z s]
    exact ExecBounded.copy.mono hK
  | load _ _ | store _ _ => exact ho.elim
  | alu f d args =>
    cases f with
    | inl g =>
      let args' : Fin (Basis.standard.Arity g) → Fin r := args
      rcases Option.bind_eq_some_iff.mp
        (show (Op.alu g d args' : Op .standard r).eval w z = some u from heo) with ⟨val, hv, hp⟩
      dsimp only [Data.put] at hp
      split_ifs at hp with hfit
      obtain rfl := Option.some.inj hp
      have hval : (emb z).regs ∘ (regMap ∘ args') = z.regs ∘ args' :=
        funext fun a => hreg z (args' a)
      have heo' : (Op.alu g (regMap d) (regMap ∘ args') : Op .standard N).eval w (emb z) =
          some (emb (z.set d val)) := by
        change (Basis.standard.interp w g ((emb z).regs ∘ (regMap ∘ args'))).bind
          (Data.put w (emb z) (regMap d)) = some (emb (z.set d val))
        rw [hval, hv]
        simpa [Data.put, hfit] using congrArg some (hset z d val).symm
      exact halu_std g d args ▸ (ExecBounded.op (B := .standard)
        (Op.BoundedAccess.of_isRegOnly (by simp [IsRegOnlyOp])) heo').mono hK
    | inr i => exact (hno i d args rfl).elim

/-- Lift an invariant-preserving `ExecBounded` execution of a register-only `extendBitOps` program
across `expandCode` given bounded compilation of custom `Sum.inr` operations. -/
theorem expandCode_extendBitOps_execBounded {q r N w lim K : ℕ} {ops : Fin q → BitOp}
    {caps? : Fin q → Option ℕ} (regMap : Fin r → Fin N) (emb : Data r → Data N)
    (Inv : Data r → Prop)
    (compileOp : Op (extendBitOps .standard ops caps?) r → Code .standard N)
    (hK : 1 ≤ K) (hconst : ∀ d v, compileOp (.const d v) = .op (.const (regMap d) v))
    (hcopy : ∀ d s, compileOp (.copy d s) = .op (.copy (regMap d) (regMap s)))
    (halu_std : ∀ g d args,
      compileOp (.alu (Sum.inl g) d args) = .op (.alu g (regMap d) (regMap ∘ args)))
    (hreg : ∀ z a, (emb z).regs (regMap a) = z.regs a)
    (hset : ∀ z a v, emb (z.set a v) = (emb z).set (regMap a) v)
    (hinv : ∀ (o : Op (extendBitOps .standard ops caps?) r) z u,
      IsRegOnlyOp o → Inv z → o.eval w z = some u → Inv u)
    (hinr : ∀ i d args z u, Inv z →
      (Op.alu (Sum.inr i) d args : Op (extendBitOps .standard ops caps?) r).eval w z = some u →
      ∃ y, ExecBounded w lim (compileOp (.alu (Sum.inr i) d args)) (emb z) y K ∧
        y = emb u ∧ Inv u)
    {c : Code (extendBitOps .standard ops caps?) r} {x y : Data r} {T : ℕ}
    (hc : Code.AllOps IsRegOnlyOp c) (hx : Inv x) (hex : ExecBounded w 0 c x y T) :
    ∃ y', ExecBounded w lim (expandCode compileOp regMap c) (emb x) y' (K * T) ∧
      y' = emb y ∧ Inv y := by
  obtain ⟨hex', hy⟩ := expandCode_execBounded_inv (L' := lim) (liftReg := regMap) emb
    (fun z => Inv z) IsRegOnlyOp hK
    (fun t z => by
      simp only [Cond.holds_rename]
      cases t <;> simp [Cond.Holds, Data.comap, hreg])
    (fun o z u ho _ hz heo => by
      have hiu : Inv u := hinv o z u ho hz heo
      cases o with
      | alu f d args =>
        cases f with
        | inl g =>
          exact ⟨expandCode_stdOp_execBounded regMap emb compileOp hK hconst hcopy halu_std
            hreg hset _ z u ho (fun _ _ _ h => by cases h) heo, hiu⟩
        | inr i =>
          obtain ⟨_, hstep, rfl, hiu'⟩ := hinr i d args z u hz heo
          exact ⟨hstep, hiu'⟩
      | const _ _ | copy _ _ | load _ _ | store _ _ =>
        exact ⟨expandCode_stdOp_execBounded regMap emb compileOp hK hconst hcopy halu_std
          hreg hset _ z u ho (fun _ _ _ h => by cases h) heo, hiu⟩)
    hc hx hex
  exact ⟨_, hex', rfl, hy⟩

/-- Extract the input-width cap bound, second-argument bound, and evaluated `BitOp` value from
a successful custom `extendBitOps` interpretation. -/
theorem extendBitOps_interp_inr {B : Basis} {q w : ℕ} {ops : Fin q → BitOp}
    {caps? : Fin q → Option ℕ} {i : Fin q} {k x v : ℕ}
    (h : (extendBitOps B ops caps?).interp w (.inr i) ![k, x] = some v) :
    (∀ cap, caps? i = some cap → k ≤ cap) ∧ ∃ hx : x < 2 ^ k, v = ops i k ⟨x, hx⟩ := by
  dsimp only [extendBitOps] at h
  split_ifs at h with hc
  exact ⟨fun cap hcap => of_decide_eq_true (by
    rw [hcap] at hc
    exact hc.1), hc.2, (Option.some.inj h).symm⟩

/-- Unpack a successful evaluation of `.alu (Sum.inr i) d args` in a uniformly capped
`extendBitOps` basis into input cap, range proof, word fit, and state update. -/
theorem extendBitOps_aluInr_some {q nReg w cap : ℕ} {ops : Fin q → BitOp}
    {i : Fin q} {d : Fin nReg}
    {args : Fin ((extendBitOps .standard ops (fun _ => some cap)).Arity (Sum.inr i)) → Fin nReg}
    {z u : Data nReg}
    (heo : (Op.alu (Sum.inr i) d args :
      Op (extendBitOps .standard ops (fun _ => some cap)) nReg).eval w z = some u) :
    let i0 : Fin ((extendBitOps .standard ops (fun _ => some cap)).Arity (Sum.inr i)) :=
      ⟨0, by simp [extendBitOps]⟩
    let i1 : Fin ((extendBitOps .standard ops (fun _ => some cap)).Arity (Sum.inr i)) :=
      ⟨1, by simp [extendBitOps]⟩
    z.regs (args i0) ≤ cap ∧
      ∃ h : z.regs (args i1) < 2 ^ z.regs (args i0),
        Fits w (ops i (z.regs (args i0)) ⟨z.regs (args i1), h⟩) ∧
        u = z.set d (ops i (z.regs (args i0)) ⟨z.regs (args i1), h⟩) := by
  intro i0 i1
  rcases Option.bind_eq_some_iff.mp heo with ⟨val, hval, hput⟩
  rw [show z.regs ∘ args = ![z.regs (args i0), z.regs (args i1)] from
    funext fun j => by fin_cases j <;> rfl] at hval
  obtain ⟨hcap, hx, rfl⟩ := extendBitOps_interp_inr hval
  dsimp only [Data.put] at hput
  split_ifs at hput with hfit
  exact ⟨hcap cap rfl, hx, hfit, (Option.some.inj hput).symm⟩

end Cslib.WordRAM.FourRussians
