/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.CostedIR.WordRAM.Compile.Core
import CslibFrontier.Computability.WordRAM.SymbolicExec -- shake: keep
import CslibFrontier.Foundations.Data.List.Forall2

/-!
# Loop execution lemmas for `CostedIR` compilation

Proves `CompileSpec` for the six list-loop constructors (`take`, `appendL`, `findB`, `anyB`,
`mapB`, `foldrB`) and runtime-bounded `whileB` of `CostedIR.Expr`, building on the core compiler
layout and sequencing helpers in `CslibFrontier.Computability.CostedIR.WordRAM.Compile.Core` and
the certified Word-RAM list subroutines in
`CslibFrontier.Computability.CostedIR.WordRAM.Compile.ListOps`.

## Main results

- `compile_take`, `compile_appendL`: `CompileSpec` for prefix `take` and list `appendL`.
- `compile_findB`, `compile_anyB`: `CompileSpec` for short-circuiting `find?` and `any`.
- `compile_mapB`, `compile_foldrB`: `CompileSpec` for list `map` and `foldr`.
- `compile_whileB`: `CompileSpec` for runtime-bounded state-machine iteration `whileB`.
-/

public section

namespace Cslib.Computability.CostedIR

open Cslib Cslib.WordRAM

section Helpers

variable {B : Type} {S : SortInterp B} {O : OpSig B} {OI : OpsInterp S O}
  {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}

private theorem foldrCostAt_append_singleton {α β : Type} {fVal : α → β → β}
    {fCost : α → β → ℕ} (z : β) (a : α) :
    ∀ ys : List α,
      foldrCostAt fVal fCost z (ys ++ [a]) = fCost a z + 1 + foldrCostAt fVal fCost (fVal a z) ys
  | [] => by simp only [List.nil_append, foldrCostAt, List.foldr_nil]; omega
  | y :: ys => by
    have ih := foldrCostAt_append_singleton (fVal := fVal) (fCost := fCost) z a ys
    rw [List.cons_append, foldrCostAt, foldrCostAt, ih, List.foldr_append, List.foldr_cons,
      List.foldr_nil]
    omega

private theorem foldrWidthAt_append_singleton {α β : Type} {fVal : α → β → β}
    {fW : ℕ → α → β → ℕ} (W : ℕ) (z : β) (a : α) :
    ∀ ys : List α,
      foldrWidthAt fVal fW W z (ys ++ [a]) =
        foldrWidthAt fVal fW (fW W a z) (fVal a z) ys
  | [] => rfl
  | y :: ys => by
    simp only [List.cons_append, foldrWidthAt, foldrWidthAt_append_singleton W z a ys,
      List.foldr_append, List.foldr_cons, List.foldr_nil]

private theorem length_le_foldrCostAt {α β : Type} {fVal : α → β → β}
    {fCost : α → β → ℕ} (z : β) : ∀ xs : List α, xs.length ≤ foldrCostAt fVal fCost z xs
  | [] => le_rfl
  | _ :: xs => by
    have := length_le_foldrCostAt (fVal := fVal) (fCost := fCost) z xs
    simp only [List.length_cons, foldrCostAt]; omega

private theorem find?_elim_bool {α : Type} (l : List α) (p : α → Bool) :
    (l.find? p).elim false (fun _ => true) = l.any p := by
  rw [← List.isSome_find?]
  cases l.find? p <;> rfl

private theorem option_elim_some {α : Type} (o : Option α) : o.elim none some = o := by
  cases o <;> rfl

private theorem valRep_list_nil_eq_zero {w hp : ℕ} {BRep : BaseRepr S w} {mem : ℕ → ℕ}
    {t : Ty B} {ptr : ℕ} (h : ValRep BRep hp mem (.list t) [] ptr) : ptr = 0 := by
  cases h
  rfl

private theorem valRep_list_cons_pos {w hp : ℕ} {BRep : BaseRepr S w} {mem : ℕ → ℕ}
    {t : Ty B} {a : t.denote S} {xs : List (t.denote S)} {ptr : ℕ}
    (h : ValRep BRep hp mem (.list t) (a :: xs) ptr) : 1 ≤ ptr := by
  cases h
  assumption

private theorem foldrB_congr (hord : LawfulMapEqFamily OI keyOrd)
    (hcompat : OpsMapCompatible OI keyOrd) {Γ : List (Ty B)} {t u : Ty B}
    (f : Expr O (t :: u :: Γ) u) (huf : UsesKeyOrd keyOrd f)
    {ρ : Env S Γ} (hwf : EnvWellFormed OI keyOrd ρ)
    {l₁ l₂ : List (t.denote S)} {z₁ z₂ : u.denote S} (W' : ℕ)
    (hl : List.Forall₂ (fun a b => WellFormedVal OI keyOrd t a ∧ WellFormedVal OI keyOrd t b ∧
      SemEquiv OI keyOrd t a b) l₁ l₂)
    (hz₁ : WellFormedVal OI keyOrd u z₁) (hz₂ : WellFormedVal OI keyOrd u z₂)
    (hz : SemEquiv OI keyOrd u z₁ z₂) :
    foldrWidthAt (fun a acc => f.eval OI (.cons a (.cons acc ρ)))
        (fun W'' a acc => f.widthAt OI W'' (.cons a (.cons acc ρ))) W' z₁ l₁ =
      foldrWidthAt (fun a acc => f.eval OI (.cons a (.cons acc ρ)))
        (fun W'' a acc => f.widthAt OI W'' (.cons a (.cons acc ρ))) W' z₂ l₂ ∧
    foldrCostAt (fun a acc => f.eval OI (.cons a (.cons acc ρ)))
        (fun a acc => f.costAt OI (.cons a (.cons acc ρ))) z₁ l₁ =
      foldrCostAt (fun a acc => f.eval OI (.cons a (.cons acc ρ)))
        (fun a acc => f.costAt OI (.cons a (.cons acc ρ))) z₂ l₂ ∧
    SemEquiv OI keyOrd u
      (l₁.foldr (fun a acc => f.eval OI (.cons a (.cons acc ρ))) z₁)
      (l₂.foldr (fun a acc => f.eval OI (.cons a (.cons acc ρ))) z₂) := by
  let Q := fun c d => WellFormedVal OI keyOrd u c ∧ WellFormedVal OI keyOrd u d ∧
    SemEquiv OI keyOrd u c d
  have hQstep : ∀ a b c d,
      (WellFormedVal OI keyOrd t a ∧ WellFormedVal OI keyOrd t b ∧ SemEquiv OI keyOrd t a b) →
      Q c d → Q (f.eval OI (.cons a (.cons c ρ))) (f.eval OI (.cons b (.cons d ρ))) :=
    fun a b c d =>
      Expr.eval_foldr_step_congr hord hcompat f huf hwf hwf (EnvEquiv.refl hwf)
        (Expr.eval_congr_envEquiv hord hcompat f huf) (x := a) (y := b) (a := c) (b := d)
  refine ⟨foldrWidthAt_congr W' hl ⟨hz₁, hz₂, hz⟩ hQstep
      fun W'' _ _ _ _ ⟨ha, hb, hab⟩ ⟨hc, hd, hcd⟩ =>
        Expr.widthAt_congr_envEquiv hord hcompat f huf W''
          (ρ₁ := .cons _ (.cons _ ρ)) (ρ₂ := .cons _ (.cons _ ρ))
          ⟨ha, hc, hwf⟩ ⟨hb, hd, hwf⟩ ⟨hab, hcd, EnvEquiv.refl hwf⟩,
    foldrCostAt_congr hl ⟨hz₁, hz₂, hz⟩ hQstep fun _ _ _ _ ⟨ha, hb, hab⟩ ⟨hc, hd, hcd⟩ =>
      Expr.costAt_congr_envEquiv hord hcompat f huf
        (ρ₁ := .cons _ (.cons _ ρ)) (ρ₂ := .cons _ (.cons _ ρ))
        ⟨ha, hc, hwf⟩ ⟨hb, hd, hwf⟩ ⟨hab, hcd, EnvEquiv.refl hwf⟩,
    (List.rel_foldr (P := Q) (fun {a b} hab {c d} hcd => hQstep a b c d hab hcd)
      ⟨hz₁, hz₂, hz⟩ hl).2.2⟩

private theorem whileB_congr (hord : LawfulMapEqFamily OI keyOrd)
    (hcompat : OpsMapCompatible OI keyOrd) {Γ : List (Ty B)} {s : Ty B}
    (step : Expr O (s :: Γ) (.opt s)) (hus : UsesKeyOrd keyOrd step)
    {ρ : Env S Γ} (hwf : EnvWellFormed OI keyOrd ρ) (n W' : ℕ) {a b : s.denote S}
    (ha : WellFormedVal OI keyOrd s a) (hb : WellFormedVal OI keyOrd s b)
    (hab : SemEquiv OI keyOrd s a b) :
    whileWidthAt (fun x => step.eval OI (.cons x ρ))
        (fun W'' x => step.widthAt OI W'' (.cons x ρ)) W' n a =
      whileWidthAt (fun x => step.eval OI (.cons x ρ))
        (fun W'' x => step.widthAt OI W'' (.cons x ρ)) W' n b ∧
    whileCostAt (fun x => step.eval OI (.cons x ρ))
        (fun x => step.costAt OI (.cons x ρ)) n a =
      whileCostAt (fun x => step.eval OI (.cons x ρ))
        (fun x => step.costAt OI (.cons x ρ)) n b ∧
    SemEquiv OI keyOrd s
      (whileEval (fun x => step.eval OI (.cons x ρ)) n a)
      (whileEval (fun x => step.eval OI (.cons x ρ)) n b) := by
  have hstep := Expr.eval_while_step_congr hord hcompat step hus hwf hwf (EnvEquiv.refl hwf)
    (Expr.eval_congr_envEquiv hord hcompat step hus)
  refine ⟨whileWidthAt_congr hstep
      (fun W'' x y ⟨hx, hy, hxy⟩ =>
        Expr.widthAt_congr_envEquiv hord hcompat step hus W''
          (ρ₁ := .cons x ρ) (ρ₂ := .cons y ρ) ⟨hx, hwf⟩ ⟨hy, hwf⟩ ⟨hxy, EnvEquiv.refl hwf⟩)
      n W' ⟨ha, hb, hab⟩,
    whileCostAt_congr hstep
      (fun x y ⟨hx, hy, hxy⟩ =>
        Expr.costAt_congr_envEquiv hord hcompat step hus
          (ρ₁ := .cons x ρ) (ρ₂ := .cons y ρ) ⟨hx, hwf⟩ ⟨hy, hwf⟩ ⟨hxy, EnvEquiv.refl hwf⟩)
      n ⟨ha, hb, hab⟩,
    (whileEval_congr hstep n ⟨ha, hb, hab⟩).2.2⟩

end Helpers

section LoopLemmas

variable {B : Type} {S : SortInterp B} {O : OpSig B} {OI : OpsInterp S O}
  {BRep : ∀ w, BaseRepr S w} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
  {rOp rMap totalSlots : ℕ}
  (R : UniformOpsRealization OI BRep rOp) (M : MapOpsRealization OI BRep keyOrd rMap)

private theorem below_ne_slot {Γ : List (Ty B)}
    {env : RegEnv Γ (totalRegs rOp rMap totalSlots)} {n k : ℕ} (hbelow : env.Below n)
    (hk : k < totalSlots) (hle : n ≤ k) {s : Ty B} (v : Var Γ s) :
    env.get v ≠ slotReg k hk := by
  obtain ⟨j, hj, hlt, heq⟩ := hbelow v
  exact heq ▸ slotReg_ne_of_ne hj hk (by omega)

private theorem revInto_scratch {t : Ty B} {w : ℕ} {xs ys : List (t.denote S)}
    (x : Data (totalRegs rOp rMap totalSlots))
    (hpos : 1 ≤ x.regs rHp) (hz : x.regs rZero = 0) (ho : x.regs rOne = 1)
    (hxs : ValRep (BRep w) (x.regs rHp) x.mem (.list t) xs (x.regs rTmp0))
    (hys : ValRep (BRep w) (x.regs rHp) x.mem (.list t) ys (x.regs rTmp2))
    (hvxs : ValMapValid OI keyOrd (BRep w) (x.regs rHp) x.mem (.list t) xs (x.regs rTmp0))
    (hvys : ValMapValid OI keyOrd (BRep w) (x.regs rHp) x.mem (.list t) ys (x.regs rTmp2))
    (hfitHp : Fits w (x.regs rHp + 3 * xs.length))
    (hfitLen : Fits w (ys.length + xs.length)) :
    ∃ y, ExecWithin w (revIntoCode rHp rTmp0 rTmp2 rTmp3 rTmp4 rTmp5 rZero rOne)
        x y (20 * xs.length + 2) ∧
      y.regs rHp = x.regs rHp + 3 * xs.length ∧ y.regs rZero = 0 ∧ y.regs rOne = 1 ∧
      PrefixFrame (x.regs rHp) (x.regs rHp) (y.regs rHp) x.mem y.mem ∧
      ValRep (BRep w) (y.regs rHp) y.mem (.list t) (xs.reverse ++ ys) (y.regs rTmp2) ∧
      ValMapValid OI keyOrd (BRep w) (y.regs rHp) y.mem (.list t)
        (xs.reverse ++ ys) (y.regs rTmp2) ∧
      y.regs rTmp1 = x.regs rTmp1 ∧
      ∀ (k : ℕ) (hk : k < totalSlots), y.regs (slotReg k hk) = x.regs (slotReg k hk) := by
  obtain ⟨y, he, hhp, hyz, hyo, hext, hacc, haccV⟩ :=
    revIntoCode_execWithin (BRep := BRep w)
      (P := fun hp mem => ValMapValid OI keyOrd (BRep w) hp mem t)
      (fun hext => ValMapValid.frame hext) (xs := xs) (ys := ys)
      rHp rTmp0 rTmp2 rTmp3 rTmp4 rTmp5 rZero rOne nodup_scratch8 x hpos hz ho
      hxs hys hvxs hvys hfitHp hfitLen
  refine ⟨y, he, hhp, hyz, hyo, hext, hacc, haccV,
    he.regs_eq (revIntoCode_preserves rHp rTmp0 rTmp2 rTmp3 rTmp4 rTmp5 rZero rOne
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])),
    fun k hk => he.regs_eq (revIntoCode_preserves rHp rTmp0 rTmp2 rTmp3 rTmp4 rTmp5 rZero rOne
      (lt_ten_ne_slot (by simp) k hk).symm (lt_ten_ne_slot (by simp) k hk).symm
      (lt_ten_ne_slot (by simp) k hk).symm (lt_ten_ne_slot (by simp) k hk).symm
      (lt_ten_ne_slot (by simp) k hk).symm (lt_ten_ne_slot (by simp) k hk).symm)⟩

private theorem rev_to_dst {t : Ty B} {w : ℕ} {xs : List (t.denote S)}
    (src dst : Fin (totalRegs rOp rMap totalSlots))
    (hdstHp : rHp ≠ dst) (hdstZ : rZero ≠ dst) (hdstO : rOne ≠ dst) (hdstT1 : rTmp1 ≠ dst)
    (x : Data (totalRegs rOp rMap totalSlots))
    (hpos : 1 ≤ x.regs rHp) (hz : x.regs rZero = 0) (ho : x.regs rOne = 1)
    (hxs : ValRep (BRep w) (x.regs rHp) x.mem (.list t) xs (x.regs src))
    (hvxs : ValMapValid OI keyOrd (BRep w) (x.regs rHp) x.mem (.list t) xs (x.regs src))
    (hfitHp : Fits w (x.regs rHp + 3 * xs.length)) (hfitLen : Fits w xs.length) :
    ∃ y, ExecWithin w (ram[
          rTmp0 ← src; rTmp2 ← #0;
          ⟪revIntoCode rHp rTmp0 rTmp2 rTmp3 rTmp4 rTmp5 rZero rOne⟫;
          dst ← rTmp2 ]) x y (20 * xs.length + 5) ∧
      (∀ {post T z}, ExecWithin w post y z T →
        ExecWithin w (ram[
          rTmp0 ← src; rTmp2 ← #0;
          ⟪revIntoCode rHp rTmp0 rTmp2 rTmp3 rTmp4 rTmp5 rZero rOne⟫;
          dst ← rTmp2; ⟪post⟫ ]) x z (20 * xs.length + 5 + T)) ∧
      y.regs rHp = x.regs rHp + 3 * xs.length ∧ y.regs rZero = 0 ∧ y.regs rOne = 1 ∧
      PrefixFrame (x.regs rHp) (x.regs rHp) (y.regs rHp) x.mem y.mem ∧
      ValRep (BRep w) (y.regs rHp) y.mem (.list t) xs.reverse (y.regs dst) ∧
      ValMapValid OI keyOrd (BRep w) (y.regs rHp) y.mem (.list t) xs.reverse (y.regs dst) ∧
      y.regs rTmp1 = x.regs rTmp1 ∧
      ∀ (k : ℕ) (hk : k < totalSlots), slotReg k hk ≠ dst →
        y.regs (slotReg k hk) = x.regs (slotReg k hk) := by
  set y₁ := (x.set rTmp0 (x.regs src)).set rTmp2 0
  have hy₁r : ∀ j, j ≠ rTmp2 → j ≠ rTmp0 → y₁.regs j = x.regs j := fun _ h2 h0 =>
    (Data.set_regs_of_ne h2 0).trans (Data.set_regs_of_ne h0 _)
  have hy₁hp : y₁.regs rHp = x.regs rHp := hy₁r rHp (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
  have hy₁t0 : y₁.regs rTmp0 = x.regs src :=
    (Data.set_regs_of_ne (by simp [Fin.ext_iff]) 0).trans (Data.set_regs_self x rTmp0 _)
  obtain ⟨y₂, heRev, hy₂hp, hy₂z, hy₂o, hext, hy₂acc, hy₂accV, hy₂t1, hy₂slots⟩ :=
    revInto_scratch (OI := OI) (keyOrd := keyOrd) (BRep := BRep) (xs := xs) (ys := []) y₁
      (hy₁hp ▸ hpos) ((hy₁r rZero (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])).trans hz)
      ((hy₁r rOne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])).trans ho)
      (hy₁hp ▸ hy₁t0.symm ▸ hxs) ((Data.set_regs_self _ rTmp2 0).symm ▸ .nil)
      (hy₁hp ▸ hy₁t0.symm ▸ hvxs) trivial (hy₁hp ▸ hfitHp)
      (by simpa only [List.length_nil, Nat.zero_add] using hfitLen)
  rw [hy₁hp] at hy₂hp hext
  simp only [List.append_nil] at hy₂acc hy₂accV
  set y₃ := y₂.set dst (y₂.regs rTmp2)
  have hy₃hp : y₃.regs rHp = y₂.regs rHp := Data.set_regs_of_ne hdstHp _
  refine ⟨y₃, (ExecWithin.copy.seq ((ExecWithin.const (fits_zero w)).seq
      (heRev.seq ExecWithin.copy))).mono (by omega),
    fun h => (ExecWithin.copy.seq ((ExecWithin.const (fits_zero w)).seq
      (heRev.seq (ExecWithin.copy.seq h)))).mono (by omega),
    hy₃hp.trans hy₂hp, (Data.set_regs_of_ne hdstZ _).trans hy₂z,
    (Data.set_regs_of_ne hdstO _).trans hy₂o, hy₃hp ▸ hext,
    hy₃hp ▸ (Data.set_regs_self y₂ dst _).symm ▸ hy₂acc,
    hy₃hp ▸ (Data.set_regs_self y₂ dst _).symm ▸ hy₂accV,
    ((Data.set_regs_of_ne hdstT1 _).trans hy₂t1).trans
      (hy₁r rTmp1 (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])),
    fun k hk hkd => ((Data.set_regs_of_ne hkd _).trans (hy₂slots k hk)).trans
      (hy₁r _ (lt_ten_ne_slot (by simp) k hk).symm (lt_ten_ne_slot (by simp) k hk).symm)⟩

/-! ## 1. Prefix Take (`compile_take`) and List Append (`compile_appendL`) -/

/-- Compiled `.take` satisfies `CompileSpec`. -/
theorem compile_take {Γ : List (Ty B)} {t : Ty B} (n : Expr O Γ .nat)
    (l : Expr O Γ (.list t)) (hu : UsesKeyOrd keyOrd (.take n l))
    (env : RegEnv Γ (totalRegs rOp rMap totalSlots)) (next : ℕ)
    (h : next + (Expr.take n l).regSlots ≤ totalSlots)
    (specN : CompileSpec R M n hu.left env next (by simp only [Expr.regSlots] at h; omega))
    (specL : CompileSpec R M l hu.right env (next + 1) (by simp only [Expr.regSlots] at h; omega)) :
    CompileSpec R M (.take n l) hu env next h := by
  intro w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep hW hSp
  have hnext : next < totalSlots := by simp only [Expr.regSlots] at h; omega
  have hS : 6 ≤ compileSpaceFactor R M := le_max_left ..
  have hT : 64 ≤ compileTimeFactor R M := le_max_left ..
  let s0 : Fin (totalRegs rOp rMap totalSlots) := slotReg next hnext
  let d : ℕ := min (n.eval OI ρ) (l.eval OI ρ).length
  have hcost : (Expr.take n l).costAt OI ρ = n.costAt OI ρ + l.costAt OI ρ + d + 1 := rfl
  have hSall : compileSpaceFactor R M * (Expr.take n l).costAt OI ρ =
      compileSpaceFactor R M * (n.costAt OI ρ + l.costAt OI ρ) +
        compileSpaceFactor R M * d + compileSpaceFactor R M := by
    rw [hcost, Nat.mul_add, Nat.mul_add, Nat.mul_one]
  have hSd : 6 * d ≤ compileSpaceFactor R M * d := Nat.mul_le_mul_right d hS
  have hTd : 43 * d ≤ compileTimeFactor R M * d := Nat.mul_le_mul_right d (by omega)
  have hSp' := hSall ▸ hSp
  have hten : ∀ (i : Fin (totalRegs rOp rMap totalSlots)), i.val < 10 → i ≠ s0 :=
    fun _ hi => lt_ten_ne_slot hi next hnext
  obtain ⟨z, he, hpost⟩ := eval_two_seq_cont R M (Tpost := 43 * d + 14) hnext hbelow specN specL
    (ram[ rTmp0 ← rRes; rTmp1 ← s0; rTmp2 ← #0;
          ⟪revTakeIntoCode rHp rTmp0 rTmp1 rTmp2 rTmp3 rTmp4 rTmp5 rZero rOne⟫;
          rTmp0 ← rTmp2; rTmp2 ← #0;
          ⟪revIntoCode rHp rTmp0 rTmp2 rTmp3 rTmp4 rTmp5 rZero rOne⟫;
          rRes ← rTmp2 ])
    (P := fun z => CompilePost R M (.take n l) w W x z ρ)
    hbdd hpos hz ho hwf hfit hrep
    (by simp only [Expr.widthAt] at hW; omega) (by simp only [Expr.widthAt] at hW; omega) (by fits)
    (fun y vn' vl' _ hposy hzy hoy hexty hspy _ hwfl heqn heql _ hfitl hrepn _ hrepl hvall _ => by
      dsimp only [SemEquiv] at heqn
      have hdEq : min vl'.length vn' = d := by
        rw [heql.length_eq, heqn, Nat.min_comm]
      have hfitD : Fits w d := hdEq ▸ hrepn.2.of_le (Nat.min_le_right ..)
      have hrevLen : (vl'.take vn').reverse.length = d := by
        rw [List.length_reverse, List.length_take, Nat.min_comm, hdEq]
      apply WP.exists_execWithin
      wram_exec [hten, s0]
      refine WP.name fun y₃ hy₃ => ?_
      have hy₃hp : y₃.regs rHp = y.regs rHp := by wram_simp [hy₃, hten, s0]
      have hy₃mem : y₃.mem = y.mem := by
        rw [hy₃]
        rfl
      have hy₃t0 : y₃.regs rTmp0 = y.regs rRes := by wram_simp [hy₃, hten, s0]
      have hy₃t1 : y₃.regs rTmp1 = vn' := by
        have h1 : y₃.regs rTmp1 = y.regs s0 := by wram_simp [hy₃, hten, s0]
        exact h1.trans hrepn.1
      have hy₃t2 : y₃.regs rTmp2 = 0 := by wram_simp [hy₃, hten, s0]
      obtain ⟨y₄, heTake, hy₄hp, -, hy₄z, hy₄o, hext4, hy₄acc, hy₄accV⟩ :=
        revTakeIntoCode_execWithin (BRep := BRep w)
          (P := fun hp mem => ValMapValid OI keyOrd (BRep w) hp mem t)
          (fun hext => ValMapValid.frame hext) (xs := vl') (ys := [])
          rHp rTmp0 rTmp1 rTmp2 rTmp3 rTmp4 rTmp5 rZero rOne nodup_scratch9 y₃
          (hy₃hp ▸ hposy) (by wram_simp [hy₃, hten, s0, hzy]) (by wram_simp [hy₃, hten, s0, hoy])
          hy₃t1 hrepn.2
          (hy₃hp ▸ hy₃mem ▸ hy₃t0.symm ▸ hrepl) (hy₃t2.symm ▸ .nil)
          (hy₃hp ▸ hy₃mem ▸ hy₃t0.symm ▸ hvall) trivial
          (by
            rw [hy₃hp, hdEq]
            fits)
          (by simpa only [List.length_nil, Nat.zero_add, hdEq] using hfitD)
      rw [hy₃hp] at hy₄hp hext4
      rw [hdEq] at hy₄hp
      rw [hy₃mem] at hext4
      simp only [List.append_nil] at hy₄acc hy₄accV
      obtain ⟨z, heRev, -, hzHp, -, -, hext6, hzAcc, hzAccV, -, -⟩ :=
        rev_to_dst (OI := OI) (keyOrd := keyOrd) (BRep := BRep) (xs := (vl'.take vn').reverse)
          rTmp2 rRes (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) y₄ (by omega) hy₄z hy₄o hy₄acc hy₄accV
          (by
            rw [hy₄hp, hrevLen]
            fits) (hrevLen ▸ hfitD)
      rw [hrevLen] at hzHp
      simp only [List.reverse_reverse] at hzAcc hzAccV
      refine WP.of_execWithin heTake (WP.of_execWithin heRev ⟨by
          rw [hdEq, hrevLen]
          omega,
        vl'.take vn', (hexty.trans_frontier hext4).trans_frontier hext6,
        by omega, fun a ha => hwfl a (List.mem_of_mem_take ha),
        by
          simp only [Expr.eval, ← heqn]
          exact List.forall₂_take _ heql,
        Ty.fits_mono (by simp only [Expr.widthAt]; exact le_max_right ..) _ _
          (Ty.fits_of_sublist (List.take_sublist _ _) hfitl),
        hzAcc, hzAccV⟩))
  exact ⟨z, he.mono (by rw [hcost]; simp only [Nat.mul_add, Nat.mul_one]; linarith), hpost⟩

/-- Compiled `.appendL` satisfies `CompileSpec`. -/
theorem compile_appendL {Γ : List (Ty B)} {t : Ty B} (a b : Expr O Γ (.list t))
    (hu : UsesKeyOrd keyOrd (.appendL a b))
    (env : RegEnv Γ (totalRegs rOp rMap totalSlots)) (next : ℕ)
    (h : next + (Expr.appendL a b).regSlots ≤ totalSlots)
    (specA : CompileSpec R M a hu.left env next (by simp only [Expr.regSlots] at h; omega))
    (specB : CompileSpec R M b hu.right env (next + 1) (by simp only [Expr.regSlots] at h; omega)) :
    CompileSpec R M (.appendL a b) hu env next h := by
  intro w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep hW hSp
  have hnext : next < totalSlots := by simp only [Expr.regSlots] at h; omega
  have hS : 6 ≤ compileSpaceFactor R M := le_max_left ..
  have hT : 64 ≤ compileTimeFactor R M := le_max_left ..
  let s0 : Fin (totalRegs rOp rMap totalSlots) := slotReg next hnext
  have hSall : compileSpaceFactor R M * (Expr.appendL a b).costAt OI ρ =
      compileSpaceFactor R M * (a.costAt OI ρ + b.costAt OI ρ) +
        compileSpaceFactor R M * (a.eval OI ρ).length + compileSpaceFactor R M := by
    simp only [Expr.costAt, Nat.mul_add, Nat.mul_one]
  have hSp' := hSall ▸ hSp
  have hSa : 6 * (a.eval OI ρ).length ≤ compileSpaceFactor R M * (a.eval OI ρ).length :=
    Nat.mul_le_mul_right _ hS
  have hTa : 40 * (a.eval OI ρ).length ≤ compileTimeFactor R M * (a.eval OI ρ).length :=
    Nat.mul_le_mul_right _ (by omega)
  have hten : ∀ (i : Fin (totalRegs rOp rMap totalSlots)), i.val < 10 → i ≠ s0 :=
    fun _ hi => lt_ten_ne_slot hi next hnext
  obtain ⟨z, he, hpost⟩ := eval_two_seq_cont R M
    (Tpost := 40 * (a.eval OI ρ).length + 10) hnext hbelow specA specB
    (ram[ rTmp1 ← rRes; rTmp0 ← s0; rTmp2 ← #0;
          ⟪revIntoCode rHp rTmp0 rTmp2 rTmp3 rTmp4 rTmp5 rZero rOne⟫;
          rTmp0 ← rTmp2; rTmp2 ← rTmp1;
          ⟪revIntoCode rHp rTmp0 rTmp2 rTmp3 rTmp4 rTmp5 rZero rOne⟫;
          rRes ← rTmp2 ])
    (P := fun z => CompilePost R M (.appendL a b) w W x z ρ)
    hbdd hpos hz ho hwf hfit hrep
    (by simp only [Expr.widthAt] at hW; omega) (by simp only [Expr.widthAt] at hW; omega) (by fits)
    (fun y va' vb' _ hposy hzy hoy hexty hspy hwfa hwfb heqa heqb hfita hfitb hrepa hvala
        hrepb hvalb _ => by
      have hlenA : va'.length = (a.eval OI ρ).length := heqa.length_eq
      have hlenB : vb'.length = (b.eval OI ρ).length := heqb.length_eq
      have hfitSum : Fits w (va'.length + vb'.length) :=
        fits_of_bitLength_le (by
          rw [hlenA, hlenB]
          simp only [Expr.widthAt] at hW
          omega)
      set y₁ := y.set rTmp1 (y.regs rRes)
      have hy₁hp : y₁.regs rHp = y.regs rHp := by wram_simp [y₁]
      have hy₁s0 : y₁.regs s0 = y.regs s0 := by wram_simp [y₁, hten]
      obtain ⟨y₃, -, heRev1, hy₃hp, hy₃z, hy₃o, hext3, hy₃t0, hy₃t0V, hy₃t1, -⟩ :=
        rev_to_dst (OI := OI) (keyOrd := keyOrd) (BRep := BRep) (xs := va') s0 rTmp0
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) y₁ (hy₁hp ▸ hposy) (by wram_simp [y₁, hzy])
          (by wram_simp [y₁, hoy]) (hy₁hp ▸ hy₁s0.symm ▸ hrepa) (hy₁hp ▸ hy₁s0.symm ▸ hvala)
          (by
            rw [hy₁hp, hlenA]
            fits) (by fits)
      rw [hy₁hp] at hy₃hp hext3
      have hy₃t1' : y₃.regs rTmp1 = y.regs rRes := hy₃t1.trans (Data.set_regs_self y rTmp1 _)
      set y₄ := y₃.set rTmp2 (y₃.regs rTmp1)
      have hy₄hp : y₄.regs rHp = y₃.regs rHp := by wram_simp [y₄]
      have hy₄t0 : y₄.regs rTmp0 = y₃.regs rTmp0 := by wram_simp [y₄]
      have hy₄t2 : y₄.regs rTmp2 = y.regs rRes := (Data.set_regs_self y₃ rTmp2 _).trans hy₃t1'
      obtain ⟨y₅, heRev2, hy₅hp, -, -, hext5, hy₅acc, hy₅accV, -, -⟩ :=
        revInto_scratch (OI := OI) (keyOrd := keyOrd) (BRep := BRep)
          (xs := va'.reverse) (ys := vb') y₄ (by omega)
          (by wram_simp [y₄, hy₃z]) (by wram_simp [y₄, hy₃o])
          (hy₄hp ▸ hy₄t0.symm ▸ hy₃t0)
          (hy₄hp ▸ hy₄t2.symm ▸ ValRep.frame hext3 hrepb)
          (hy₄hp ▸ hy₄t0.symm ▸ hy₃t0V)
          (hy₄hp ▸ hy₄t2.symm ▸ ValMapValid.frame hext3 hrepb hvalb)
          (by
            rw [hy₄hp, hy₃hp, List.length_reverse, hlenA]
            fits)
          (by
            simp only [List.length_reverse]
            fits)
      rw [hy₄hp] at hy₅hp hext5
      rw [List.length_reverse] at hy₅hp
      simp only [List.reverse_reverse] at hy₅acc hy₅accV
      obtain ⟨heC, hzHp, hzRes, hzMem⟩ := copy_to_res (w := w) y₅ rTmp2
      refine ⟨_, (ExecWithin.copy.seq (heRev1 (ExecWithin.copy.seq (heRev2.seq heC)))).mono (by
          simp only [List.length_reverse, hlenA]
          omega),
        va' ++ vb', (hexty.trans_frontier hext3).trans_frontier (hzHp ▸ hzMem ▸ hext5),
        by omega, fun e he' => (List.mem_append.1 he').elim (hwfa e) (hwfb e),
        List.rel_append heqa heqb,
        by simpa only [Expr.widthAt, hlenA, hlenB] using Ty.fits_append hfita hfitb,
        hzHp ▸ hzMem ▸ hzRes.symm ▸ hy₅acc, hzHp ▸ hzMem ▸ hzRes.symm ▸ hy₅accV⟩)
  exact ⟨z, he.mono (by simp only [Expr.costAt, Nat.mul_add, Nat.mul_one]; linarith), hpost⟩

/-! ## 2. Shared Loop-Control Helpers -/

private theorem init_cur_zero_cont {Γ : List (Ty B)} {t : Ty B} {w Tpost : ℕ}
    {env : RegEnv Γ (totalRegs rOp rMap totalSlots)} {next : ℕ}
    (hnext : next < totalSlots) (hbelow : env.Below next)
    (dst : Fin (totalRegs rOp rMap totalSlots))
    (hdstHp : rHp ≠ dst) (hdstZ : rZero ≠ dst) (hdstO : rOne ≠ dst)
    (hdstCur : slotReg next hnext ≠ dst)
    (hdstEnv : ∀ (k : ℕ) (hk : k < totalSlots), k < next → slotReg k hk ≠ dst)
    (x₁ : Data (totalRegs rOp rMap totalSlots)) {ρ : Env S Γ} {vl' : List (t.denote S)}
    (post : Code .standard (totalRegs rOp rMap totalSlots))
    {P : Data (totalRegs rOp rMap totalSlots) → Prop}
    (hbdd1 : x₁.Bounded w) (hz1 : x₁.regs rZero = 0) (ho1 : x₁.regs rOne = 1)
    (hrep1 : EnvRep OI keyOrd (BRep w) (x₁.regs rHp) x₁.mem env x₁.regs ρ)
    (hrepl : ValRep (BRep w) (x₁.regs rHp) x₁.mem (.list t) vl' (x₁.regs rRes))
    (hvall : ValMapValid OI keyOrd (BRep w) (x₁.regs rHp) x₁.mem (.list t) vl' (x₁.regs rRes))
    (hpost : ∀ x₂ : Data _,
      x₂.Bounded w → x₂.regs rHp = x₁.regs rHp → x₂.regs rZero = 0 → x₂.regs rOne = 1 →
      x₂.mem = x₁.mem → x₂.regs dst = 0 →
      ValRep (BRep w) (x₂.regs rHp) x₂.mem (.list t) vl' (x₂.regs (slotReg next hnext)) →
      ValMapValid OI keyOrd (BRep w) (x₂.regs rHp) x₂.mem (.list t) vl'
        (x₂.regs (slotReg next hnext)) →
      EnvRep OI keyOrd (BRep w) (x₂.regs rHp) x₂.mem env x₂.regs ρ →
      ∃ z, ExecWithin w post x₂ z Tpost ∧ P z) :
    let sCur := slotReg next hnext
    ∃ z, ExecWithin (B := .standard) w
      (ram[ sCur ← rRes; dst ← #0; ⟪post⟫ ]) x₁ z (2 + Tpost) ∧ P z := by
  dsimp only
  set x₂ := (x₁.set (slotReg next hnext) (x₁.regs rRes)).set dst 0
  have hx₂ : ∀ j, j ≠ dst → j ≠ slotReg next hnext → x₂.regs j = x₁.regs j :=
    fun _ h1 h2 => (Data.set_regs_of_ne h1 0).trans (Data.set_regs_of_ne h2 _)
  have hhp : x₂.regs rHp = x₁.regs rHp := hx₂ rHp hdstHp (lt_ten_ne_slot (by simp) next hnext)
  have hcur : x₂.regs (slotReg next hnext) = x₁.regs rRes :=
    (Data.set_regs_of_ne hdstCur 0).trans (Data.set_regs_self x₁ _ _)
  obtain ⟨z, heP, hPz⟩ := hpost x₂ ((hbdd1.set (hbdd1.1 rRes)).set (fits_zero w))
    hhp ((hx₂ rZero hdstZ (lt_ten_ne_slot (by simp) next hnext)).trans hz1)
    ((hx₂ rOne hdstO (lt_ten_ne_slot (by simp) next hnext)).trans ho1) rfl
    (Data.set_regs_self _ dst 0) (hhp ▸ hcur ▸ hrepl) (hhp ▸ hcur ▸ hvall)
    (hrep1.frame_regs hbelow (hhp ▸ PrefixFrame.refl le_rfl) fun k hk hlt =>
      hx₂ _ (hdstEnv k hk hlt) (slotReg_ne_of_ne hk hnext (by omega)))
  exact ⟨z, (ExecWithin.copy.seq ((ExecWithin.const (fits_zero w)).seq heP)).mono (by omega), hPz⟩

private theorem pop_and_eval_cont {Γ : List (Ty B)} {t u : Ty B}
    {body : Expr O (t :: Γ) u} {hub : UsesKeyOrd keyOrd body}
    {env : RegEnv Γ (totalRegs rOp rMap totalSlots)} {next elemIdx nextBody : ℕ}
    (hnext : next < totalSlots) (helem : elemIdx < totalSlots)
    (hne : next ≠ elemIdx) (hnextLt : next < nextBody) (helemLt : elemIdx < nextBody)
    {hBody : nextBody + body.regSlots ≤ totalSlots}
    (hbelow : env.Below nextBody)
    (hneCur : ∀ {s} (v : Var Γ s), env.get v ≠ slotReg next hnext)
    (hneElem : ∀ {s} (v : Var Γ s), env.get v ≠ slotReg elemIdx helem)
    (specBody : CompileSpec R M body hub (RegEnv.cons (slotReg elemIdx helem) env) nextBody hBody)
    {w W' Tpost : ℕ} {st : Data (totalRegs rOp rMap totalSlots)} (ρ : Env S Γ)
    {a : t.denote S} {xs'' : List (t.denote S)}
    (post : Code .standard (totalRegs rOp rMap totalSlots))
    {P : Data (totalRegs rOp rMap totalSlots) → Prop}
    (hbdd : st.Bounded w) (hpos : 1 ≤ st.regs rHp) (hz : st.regs rZero = 0) (ho : st.regs rOne = 1)
    (hwf : EnvWellFormed OI keyOrd ρ) (hfit : Env.Fits S W' ρ)
    (hawf : WellFormedVal OI keyOrd t a) (hafit : t.Fits S W' a)
    (hrepEnv : EnvRep OI keyOrd (BRep w) (st.regs rHp) st.mem env st.regs ρ)
    (hcur : ValRep (BRep w) (st.regs rHp) st.mem (.list t) (a :: xs'')
      (st.regs (slotReg next hnext)))
    (hcurVal : ValMapValid OI keyOrd (BRep w) (st.regs rHp) st.mem (.list t) (a :: xs'')
      (st.regs (slotReg next hnext)))
    (hW : body.widthAt OI W' (.cons a ρ) ≤ w)
    (hSp : Fits w (st.regs rHp + compileSpaceFactor R M * body.costAt OI (.cons a ρ)))
    (hpost : ∀ (st₄ : Data _) (v' : u.denote S),
      st₄.Bounded w → 1 ≤ st₄.regs rHp → st₄.regs rZero = 0 → st₄.regs rOne = 1 →
      PrefixFrame (st.regs rHp) (st.regs rHp) (st₄.regs rHp) st.mem st₄.mem →
      st₄.regs rHp ≤ st.regs rHp + compileSpaceFactor R M * body.costAt OI (.cons a ρ) →
      ValRep (BRep w) (st₄.regs rHp) st₄.mem (.list t) xs'' (st₄.regs (slotReg next hnext)) →
      ValMapValid OI keyOrd (BRep w) (st₄.regs rHp) st₄.mem (.list t) xs''
        (st₄.regs (slotReg next hnext)) →
      ValRep (BRep w) (st₄.regs rHp) st₄.mem t a (st₄.regs (slotReg elemIdx helem)) →
      ValMapValid OI keyOrd (BRep w) (st₄.regs rHp) st₄.mem t a
        (st₄.regs (slotReg elemIdx helem)) →
      EnvRep OI keyOrd (BRep w) (st₄.regs rHp) st₄.mem env st₄.regs ρ →
      WellFormedVal OI keyOrd u v' →
      SemEquiv OI keyOrd u v' (body.eval OI (.cons a ρ)) →
      u.Fits S (body.widthAt OI W' (.cons a ρ)) v' →
      ValRep (BRep w) (st₄.regs rHp) st₄.mem u v' (st₄.regs rRes) →
      ValMapValid OI keyOrd (BRep w) (st₄.regs rHp) st₄.mem u v' (st₄.regs rRes) →
      (∀ (k : ℕ) (hk : k < totalSlots), k < nextBody → k ≠ next → k ≠ elemIdx →
        st₄.regs (slotReg k hk) = st.regs (slotReg k hk)) →
      ∃ z, ExecWithin w post st₄ z Tpost ∧ P z) :
    let sCur := slotReg next hnext
    let sElem := slotReg elemIdx helem
    ∃ z, ExecWithin w (ram[
          sElem ← *sCur;
          ⟪readAt rTmp0 sCur sCur rOne⟫;
          ⟪compileExpr R M body hub (RegEnv.cons sElem env) nextBody hBody⟫;
          ⟪post⟫ ])
        st z (3 + compileTimeFactor R M * body.costAt OI (.cons a ρ) + Tpost) ∧ P z := by
  dsimp only
  let sCur := slotReg (rOp := rOp) (rMap := rMap) next hnext
  let sElem := slotReg (rOp := rOp) (rMap := rMap) elemIdx helem
  have hcurEl : sCur ≠ sElem := slotReg_ne_of_ne hnext helem hne
  obtain ⟨st₂, hePop, hbdd2, hst₂mem, hst₂, haRep, haVal, htlRep, htlVal⟩ :=
    load_cons_exec sCur sElem sCur hcurEl hcurEl.symm
      (lt_ten_ne_slot (by simp) elemIdx helem) (lt_ten_ne_slot (by simp) elemIdx helem).symm
      st hbdd ho (by fits) hcur hcurVal
  have hst₂lt : ∀ i : Fin _, i.val < 3 → st₂.regs i = st.regs i := fun i hi =>
    hst₂ i (lt_ten_ne_slot (by omega) elemIdx helem) (lt_ten_ne_slot (by omega) next hnext)
      (Fin.ne_of_val_ne (Nat.ne_of_lt (Nat.lt_succ_of_lt hi)))
  have hst₂hp : st₂.regs rHp = st.regs rHp := hst₂lt rHp (by simp)
  have hst₂z : st₂.regs rZero = 0 := (hst₂lt rZero (by simp)).trans hz
  have hst₂o : st₂.regs rOne = 1 := (hst₂lt rOne (by simp)).trans ho
  have hbelowB : (RegEnv.cons (t := t) sElem env).Below nextBody :=
    RegEnv.Below.cons hbelow helem helemLt
  have hrep₂ : EnvRep OI keyOrd (BRep w) (st₂.regs rHp) st₂.mem
      (RegEnv.cons sElem env) st₂.regs (.cons a ρ) :=
    EnvRep.cons (hst₂hp ▸ hst₂mem ▸ haRep) (hst₂hp ▸ hst₂mem ▸ haVal) fun v => by
      obtain ⟨k, hk, _, heq⟩ := hbelow v
      have hvEq : st₂.regs (env.get v) = st.regs (env.get v) :=
        hst₂ (env.get v) (hneElem v) (hneCur v) (heq ▸ (lt_ten_ne_slot (by simp) k hk).symm)
      exact ⟨hst₂hp ▸ hst₂mem ▸ hvEq.symm ▸ (hrepEnv v).1,
        hst₂hp ▸ hst₂mem ▸ hvEq.symm ▸ (hrepEnv v).2⟩
  obtain ⟨st₄, he4, v', hext4, hsp4, hwfv, heqv, hfitv, hrepv, hvalv⟩ :=
    specBody w W' st₂ (.cons a ρ) hbelowB hbdd2 (hst₂hp ▸ hpos) hst₂z hst₂o
      ⟨hawf, hwf⟩ ⟨hafit, hfit⟩ hrep₂ hW (hst₂hp ▸ hSp)
  obtain ⟨hbdd4, hz4, ho4, hrep4, hslots4⟩ :=
    compileExpr_post R M hbelowB hbdd2 hst₂z hst₂o he4 hext4 hrep₂
  have hext4' : PrefixFrame (st.regs rHp) (st.regs rHp) (st₄.regs rHp) st.mem st₄.mem :=
    hst₂hp ▸ hst₂mem ▸ hext4
  obtain ⟨z, heP, hPz⟩ := hpost st₄ v' hbdd4 (hpos.trans hext4'.le) hz4 ho4 hext4'
    (hst₂hp ▸ hsp4)
    (hslots4 next hnext hnextLt ▸ ValRep.frame hext4' htlRep)
    (hslots4 next hnext hnextLt ▸ ValMapValid.frame hext4' htlRep htlVal)
    (hrep4 .zero).1 (hrep4 .zero).2 (fun v => hrep4 (.succ v)) hwfv heqv hfitv hrepv hvalv
    (fun k hk hlt h1 h2 => (hslots4 k hk hlt).trans
      (hst₂ _ (slotReg_ne_of_ne hk helem h2) (slotReg_ne_of_ne hk hnext h1)
        (lt_ten_ne_slot (by simp) k hk).symm))
  exact ⟨z, (hePop (he4.seq heP)).mono (by omega), hPz⟩

/-! ## 3. Short-Circuiting List Scans (`compile_findB`, `compile_anyB`) -/

private theorem scan_loop_ind {Γ : List (Ty B)} {t retTy : Ty B}
    (p : Expr O (t :: Γ) .bool) (hup : UsesKeyOrd keyOrd p)
    (env : RegEnv Γ (totalRegs rOp rMap totalSlots)) {next : ℕ}
    (hnext : next < totalSlots) (hnext1 : next + 1 < totalSlots)
    (hp : next + 2 + p.regSlots ≤ totalSlots) (hbelow : env.Below next)
    (specP : CompileSpec R M p hup (RegEnv.cons (slotReg (next + 1) hnext1) env) (next + 2) hp)
    (hitCode : Code .standard (totalRegs rOp rMap totalSlots))
    (retMiss : retTy.denote S) (retHit : t.denote S → retTy.denote S) (hitSp : ℕ)
    {w Wl : ℕ} {ρ : Env S Γ}
    (hwf : EnvWellFormed OI keyOrd ρ) (hfit : Env.Fits S Wl ρ)
    (hMissRep : ∀ hp' mem', ValRep (BRep w) hp' mem' retTy retMiss 0)
    (hMissVal : ∀ hp' mem', ValMapValid OI keyOrd (BRep w) hp' mem' retTy retMiss 0)
    (hHitSpLe : hitSp ≤ compileSpaceFactor R M)
    (hHitExec : ∀ (st₄ : Data _) (a : t.denote S),
      st₄.Bounded w → 1 ≤ st₄.regs rHp → st₄.regs rZero = 0 → st₄.regs rOne = 1 →
      st₄.regs rRes = 1 → Fits w (st₄.regs rHp + hitSp) →
      ValRep (BRep w) (st₄.regs rHp) st₄.mem t a (st₄.regs (slotReg (next + 1) hnext1)) →
      ValMapValid OI keyOrd (BRep w) (st₄.regs rHp) st₄.mem t a
        (st₄.regs (slotReg (next + 1) hnext1)) →
      ∃ st₆, ExecWithin w hitCode st₄ st₆ 6 ∧
        st₆.regs rHp ≤ st₄.regs rHp + hitSp ∧ st₆.regs rZero = 0 ∧
        st₆.regs (slotReg next hnext) = 0 ∧
        PrefixFrame (st₄.regs rHp) (st₄.regs rHp) (st₆.regs rHp) st₄.mem st₆.mem ∧
        ValRep (BRep w) (st₆.regs rHp) st₆.mem retTy (retHit a) (st₆.regs rRes) ∧
        ValMapValid OI keyOrd (BRep w) (st₆.regs rHp) st₆.mem retTy (retHit a) (st₆.regs rRes)) :
    let sCur := slotReg next hnext
    let sElem := slotReg (next + 1) hnext1
    let pVal := fun a => p.eval OI (.cons a ρ)
    let pCost := fun a => p.costAt OI (.cons a ρ)
    let pW := fun W' a => p.widthAt OI W' (.cons a ρ)
    let loopCode : Code .standard (totalRegs rOp rMap totalSlots) :=
      ram[ while rZero < sCur do [
             sElem ← *sCur;
             ⟪readAt rTmp0 sCur sCur rOne⟫;
             ⟪compileExpr R M p hup (RegEnv.cons sElem env) (next + 2) hp⟫;
             if rRes = rZero then [ ⟪.skip⟫ ] else [ ⟪hitCode⟫ ] ] ]
    ∀ (xs : List (t.denote S)) (st : Data (totalRegs rOp rMap totalSlots)),
      st.Bounded w → 1 ≤ st.regs rHp → st.regs rZero = 0 → st.regs rOne = 1 →
      st.regs rRes = 0 →
      ValRep (BRep w) (st.regs rHp) st.mem (.list t) xs (st.regs sCur) →
      ValMapValid OI keyOrd (BRep w) (st.regs rHp) st.mem (.list t) xs (st.regs sCur) →
      EnvRep OI keyOrd (BRep w) (st.regs rHp) st.mem env st.regs ρ →
      (∀ a ∈ xs, WellFormedVal OI keyOrd t a ∧ t.Fits S Wl a) →
      findWidthAt pVal pW Wl xs ≤ w →
      Fits w (st.regs rHp + compileSpaceFactor R M * findCostAt pVal pCost xs) →
      ∃ y, ExecWithin w loopCode st y (compileTimeFactor R M * findCostAt pVal pCost xs + 2) ∧
        PrefixFrame (st.regs rHp) (st.regs rHp) (y.regs rHp) st.mem y.mem ∧
        y.regs rHp ≤ st.regs rHp + compileSpaceFactor R M * findCostAt pVal pCost xs ∧
        ValRep (BRep w) (y.regs rHp) y.mem retTy ((xs.find? pVal).elim retMiss retHit)
          (y.regs rRes) ∧
        ValMapValid OI keyOrd (BRep w) (y.regs rHp) y.mem retTy
          ((xs.find? pVal).elim retMiss retHit) (y.regs rRes) := by
  intro sCur sElem pVal pCost pW loopCode xs
  have hT : 64 ≤ compileTimeFactor R M := le_max_left ..
  induction xs with
  | nil =>
    intro st _ _ hz _ hres0 hcur _ _ _ _ _
    have hcur0 : st.regs sCur = 0 := valRep_list_nil_eq_zero hcur
    exact ⟨st, ExecWithin.loop_exit (by simp [Cond.Holds, hz, hcur0]), PrefixFrame.refl le_rfl,
      le_rfl, hres0.symm ▸ hMissRep _ _, hres0.symm ▸ hMissVal _ _⟩
  | cons a xs' ih =>
    intro st hbdd hpos hz ho _ hcur hcurVal hrepEnv hxs hW hSp
    have hcurPos : 1 ≤ st.regs sCur := valRep_list_cons_pos hcur
    have hcond : (Cond.lt rZero sCur).Holds st := by simp [Cond.Holds, hz]; omega
    have haP := hxs a List.mem_cons_self
    have hWp : pW Wl a ≤ w := by simp only [findWidthAt] at hW; split at hW <;> omega
    have hSp' : Fits w (st.regs rHp + (compileSpaceFactor R M * pCost a +
        (compileSpaceFactor R M +
          compileSpaceFactor R M * (if pVal a then 0 else findCostAt pVal pCost xs')))) := by
      simpa only [findCostAt, Nat.mul_add, Nat.mul_one, Nat.add_assoc] using hSp
    obtain ⟨st', heBody, z, heTail, hextZ, hspZ, hrepZ, hvalZ⟩ :=
      pop_and_eval_cont R M hnext hnext1 (by omega) (by omega) (by omega)
        (hbelow.mono (by omega)) (below_ne_slot hbelow hnext le_rfl)
        (below_ne_slot hbelow hnext1 (by omega)) specP (W' := Wl) (Tpost := 8) ρ
        (ram[ if rRes = rZero then [ ⟪.skip⟫ ] else [ ⟪hitCode⟫ ] ])
        (P := fun st' => ∃ y,
          ExecWithin w loopCode st' y
            (compileTimeFactor R M * (if pVal a then 0 else findCostAt pVal pCost xs') + 2) ∧
          PrefixFrame (st.regs rHp) (st.regs rHp) (y.regs rHp) st.mem y.mem ∧
          y.regs rHp ≤ st.regs rHp + compileSpaceFactor R M * findCostAt pVal pCost (a :: xs') ∧
          ValRep (BRep w) (y.regs rHp) y.mem retTy (((a :: xs').find? pVal).elim retMiss retHit)
            (y.regs rRes) ∧
          ValMapValid OI keyOrd (BRep w) (y.regs rHp) y.mem retTy
            (((a :: xs').find? pVal).elim retMiss retHit) (y.regs rRes))
        hbdd hpos hz ho hwf hfit haP.1 haP.2 hrepEnv hcur hcurVal hWp (by fits)
        (fun st₄ b' hbdd4 hpos4 hz4 ho4 hext4 hsp4 hcur4 hcurVal4 ha4 haVal4 henv4 _ heqb
            _ hrepb _ _ => by
          dsimp only [SemEquiv] at heqb
          cases b' with
          | false =>
            dsimp only [ValRep] at hrepb
            have hpa : pVal a = false := heqb.symm
            have hW' : findWidthAt pVal pW Wl xs' ≤ w := by
              simp only [findWidthAt, hpa, Bool.false_eq_true, ↓reduceIte] at hW; omega
            have hSpF :
                Fits w (st₄.regs rHp + compileSpaceFactor R M * findCostAt pVal pCost xs') := by
              simp only [hpa, Bool.false_eq_true, ↓reduceIte] at hSp'
              fits
            obtain ⟨y, heLoop, hextL, hspL, hrepL, hvalL⟩ := ih st₄ hbdd4 hpos4 hz4 ho4 hrepb
              hcur4 hcurVal4 henv4 (fun b hb => hxs b (List.mem_cons_of_mem _ hb)) hW' hSpF
            refine ⟨st₄, (ExecWithin.branch_pos (by simp [Cond.Holds, hrepb, hz4])
                (Cslib.Program.ExecWithin.skip (T := 0))).mono (by omega),
              y, by simp only [hpa, Bool.false_eq_true, ↓reduceIte]; exact heLoop,
              hext4.trans_frontier hextL,
              by
                dsimp only [pCost] at hspL ⊢
                simp only [findCostAt, hpa, Bool.false_eq_true, ↓reduceIte, Nat.mul_add]
                omega,
              by simpa only [List.find?_cons, hpa] using hrepL,
              by simpa only [List.find?_cons, hpa] using hvalL⟩
          | true =>
            dsimp only [ValRep] at hrepb
            have hpa : pVal a = true := heqb.symm
            obtain ⟨st₆, heHit, hhp6, hz6, hcur6, hext6, hrep6, hval6⟩ :=
              hHitExec st₄ a hbdd4 hpos4 hz4 ho4 hrepb (by fits) ha4 haVal4
            refine ⟨st₆, ExecWithin.branch_neg (by simp [Cond.Holds, hrepb, hz4]) heHit,
              st₆, by
                simp only [hpa, ↓reduceIte, Nat.mul_zero, Nat.zero_add]
                exact ExecWithin.loop_exit (by simp [Cond.Holds, hz6, sCur, hcur6]),
              hext4.trans_frontier hext6,
              by
                dsimp only [pCost]
                simp only [findCostAt, hpa, ↓reduceIte, Nat.add_zero, Nat.mul_add, Nat.mul_one]
                omega,
              by simpa only [List.find?_cons, hpa, Option.elim_some] using hrep6,
              by simpa only [List.find?_cons, hpa, Option.elim_some] using hval6⟩)
    refine ⟨z, (ExecWithin.loop_iter hcond heBody heTail).mono ?_, hextZ, hspZ, hrepZ, hvalZ⟩
    dsimp only [pCost]
    simp only [findCostAt, Nat.mul_add, Nat.mul_one]
    split <;> omega

private theorem scan_loop_exec (hord : LawfulMapEqFamily OI keyOrd)
    (hcompat : OpsMapCompatible OI keyOrd) {Γ : List (Ty B)} {t retTy : Ty B}
    (l : Expr O Γ (.list t)) (p : Expr O (t :: Γ) .bool)
    (hul : UsesKeyOrd keyOrd l) (hup : UsesKeyOrd keyOrd p)
    (env : RegEnv Γ (totalRegs rOp rMap totalSlots)) {next : ℕ}
    (hnext : next < totalSlots) (hnext1 : next + 1 < totalSlots)
    (hl : next + l.regSlots ≤ totalSlots) (hp : next + 2 + p.regSlots ≤ totalSlots)
    (specL : CompileSpec R M l hul env next hl)
    (specP : CompileSpec R M p hup (RegEnv.cons (slotReg (next + 1) hnext1) env) (next + 2) hp)
    (hitCode : Code .standard (totalRegs rOp rMap totalSlots))
    (retMiss : retTy.denote S) (retHit : t.denote S → retTy.denote S) (hitSp : ℕ)
    {w W : ℕ} {x : Data (totalRegs rOp rMap totalSlots)} {ρ : Env S Γ}
    (hbelow : env.Below next) (hbdd : x.Bounded w)
    (hpos : 1 ≤ x.regs rHp) (hz : x.regs rZero = 0) (ho : x.regs rOne = 1)
    (hwf : EnvWellFormed OI keyOrd ρ) (hfit : Env.Fits S W ρ)
    (hrep : EnvRep OI keyOrd (BRep w) (x.regs rHp) x.mem env x.regs ρ)
    (hW : findWidthAt (fun a => p.eval OI (.cons a ρ))
      (fun W' a => p.widthAt OI W' (.cons a ρ)) (l.widthAt OI W ρ) (l.eval OI ρ) ≤ w)
    (hSp : Fits w (x.regs rHp + compileSpaceFactor R M * (l.costAt OI ρ +
      findCostAt (fun a => p.eval OI (.cons a ρ)) (fun a => p.costAt OI (.cons a ρ))
        (l.eval OI ρ) + 1)))
    (hMissRep : ∀ hp' mem', ValRep (BRep w) hp' mem' retTy retMiss 0)
    (hMissVal : ∀ hp' mem', ValMapValid OI keyOrd (BRep w) hp' mem' retTy retMiss 0)
    (hHitSpLe : hitSp ≤ compileSpaceFactor R M)
    (hHitExec : ∀ (st₄ : Data _) (a : t.denote S),
      st₄.Bounded w → 1 ≤ st₄.regs rHp → st₄.regs rZero = 0 → st₄.regs rOne = 1 →
      st₄.regs rRes = 1 → Fits w (st₄.regs rHp + hitSp) →
      ValRep (BRep w) (st₄.regs rHp) st₄.mem t a (st₄.regs (slotReg (next + 1) hnext1)) →
      ValMapValid OI keyOrd (BRep w) (st₄.regs rHp) st₄.mem t a
        (st₄.regs (slotReg (next + 1) hnext1)) →
      ∃ st₆, ExecWithin w hitCode st₄ st₆ 6 ∧
        st₆.regs rHp ≤ st₄.regs rHp + hitSp ∧ st₆.regs rZero = 0 ∧
        st₆.regs (slotReg next hnext) = 0 ∧
        PrefixFrame (st₄.regs rHp) (st₄.regs rHp) (st₆.regs rHp) st₄.mem st₆.mem ∧
        ValRep (BRep w) (st₆.regs rHp) st₆.mem retTy (retHit a) (st₆.regs rRes) ∧
        ValMapValid OI keyOrd (BRep w) (st₆.regs rHp) st₆.mem retTy (retHit a) (st₆.regs rRes)) :
    let sCur := slotReg next hnext
    let sElem := slotReg (next + 1) hnext1
    let pVal := fun a => p.eval OI (.cons a ρ)
    let pCost := fun a => p.costAt OI (.cons a ρ)
    ∃ y vl',
      ExecWithin w (ram[
        ⟪compileExpr R M l hul env next hl⟫;
        sCur ← rRes; rRes ← #0;
        while rZero < sCur do [
          sElem ← *sCur;
          ⟪readAt rTmp0 sCur sCur rOne⟫;
          ⟪compileExpr R M p hup (RegEnv.cons sElem env) (next + 2) hp⟫;
          if rRes = rZero then [ ⟪.skip⟫ ] else [ ⟪hitCode⟫ ] ] ])
        x y (compileTimeFactor R M * (l.costAt OI ρ + findCostAt pVal pCost (l.eval OI ρ) + 1)) ∧
      PrefixFrame (x.regs rHp) (x.regs rHp) (y.regs rHp) x.mem y.mem ∧
      y.regs rHp ≤ x.regs rHp + compileSpaceFactor R M *
        (l.costAt OI ρ + findCostAt pVal pCost (l.eval OI ρ) + 1) ∧
      WellFormedVal OI keyOrd (.list t) vl' ∧
      SemEquiv OI keyOrd (.list t) vl' (l.eval OI ρ) ∧
      (Ty.list t).Fits S (l.widthAt OI W ρ) vl' ∧
      ValRep (BRep w) (y.regs rHp) y.mem retTy ((vl'.find? pVal).elim retMiss retHit)
        (y.regs rRes) ∧
      ValMapValid OI keyOrd (BRep w) (y.regs rHp) y.mem retTy
        ((vl'.find? pVal).elim retMiss retHit) (y.regs rRes) := by
  intro sCur sElem pVal pCost
  have hT : 64 ≤ compileTimeFactor R M := le_max_left ..
  have hWl : l.widthAt OI W ρ ≤ w :=
    (le_findWidthAt (fun W' a => p.le_widthAt OI W' (.cons a ρ)) _ _).trans hW
  have hSall : compileSpaceFactor R M * (l.costAt OI ρ + findCostAt pVal pCost (l.eval OI ρ) + 1) =
      compileSpaceFactor R M * l.costAt OI ρ +
        compileSpaceFactor R M * findCostAt pVal pCost (l.eval OI ρ) + compileSpaceFactor R M := by
    simp only [Nat.mul_add, Nat.mul_one]
  have hSp' := hSall ▸ hSp
  obtain ⟨x₁, heL, vl', hext1, hsp1, hwfl, heql, hfitl, hrepl, hvall⟩ :=
    specL w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep hWl (by fits)
  obtain ⟨hbdd1, hz1, ho1, hrep1, -⟩ :=
    compileExpr_post R M hbelow hbdd hz ho heL hext1 hrep
  have hwfP := WellFormedVal.forall₂ hwfl (Expr.eval_wellFormed hord hcompat l hul hwf) heql
  have hfcEq : findCostAt pVal pCost vl' = findCostAt pVal pCost (l.eval OI ρ) :=
    findCostAt_congr hwfP
      (fun _ _ ⟨ha, hb, hab⟩ =>
        Expr.eval_congr_envEquiv hord hcompat p hup ⟨ha, hwf⟩ ⟨hb, hwf⟩ ⟨hab, EnvEquiv.refl hwf⟩)
      (fun _ _ ⟨ha, hb, hab⟩ =>
        Expr.costAt_congr_envEquiv hord hcompat p hup ⟨ha, hwf⟩ ⟨hb, hwf⟩ ⟨hab, EnvEquiv.refl hwf⟩)
  have hfwEq : findWidthAt pVal (fun W' a => p.widthAt OI W' (.cons a ρ)) (l.widthAt OI W ρ) vl' =
      findWidthAt pVal (fun W' a => p.widthAt OI W' (.cons a ρ)) (l.widthAt OI W ρ) (l.eval OI ρ) :=
    findWidthAt_congr _ hwfP
      (fun _ _ ⟨ha, hb, hab⟩ =>
        Expr.eval_congr_envEquiv hord hcompat p hup ⟨ha, hwf⟩ ⟨hb, hwf⟩ ⟨hab, EnvEquiv.refl hwf⟩)
      (fun _ _ ⟨ha, hb, hab⟩ =>
        Expr.widthAt_congr_envEquiv hord hcompat p hup _ ⟨ha, hwf⟩ ⟨hb, hwf⟩
          ⟨hab, EnvEquiv.refl hwf⟩)
  obtain ⟨y, heRest, hextY, hspY, hrepY, hvalY⟩ := init_cur_zero_cont
    (Tpost := compileTimeFactor R M * findCostAt pVal pCost vl' + 2) hnext hbelow rRes
    (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
    (lt_ten_ne_slot (by simp) next hnext).symm
    (fun k hk _ => (lt_ten_ne_slot (by simp) k hk).symm) x₁
    (ram[ while rZero < sCur do [
            sElem ← *sCur;
            ⟪readAt rTmp0 sCur sCur rOne⟫;
            ⟪compileExpr R M p hup (RegEnv.cons sElem env) (next + 2) hp⟫;
            if rRes = rZero then [ ⟪.skip⟫ ] else [ ⟪hitCode⟫ ] ] ])
    (P := fun y => PrefixFrame (x.regs rHp) (x.regs rHp) (y.regs rHp) x.mem y.mem ∧
      y.regs rHp ≤ x.regs rHp + compileSpaceFactor R M *
        (l.costAt OI ρ + findCostAt pVal pCost (l.eval OI ρ) + 1) ∧
      ValRep (BRep w) (y.regs rHp) y.mem retTy ((vl'.find? pVal).elim retMiss retHit)
        (y.regs rRes) ∧
      ValMapValid OI keyOrd (BRep w) (y.regs rHp) y.mem retTy
        ((vl'.find? pVal).elim retMiss retHit) (y.regs rRes))
    hbdd1 hz1 ho1 hrep1 hrepl hvall
    (fun x₂ hbdd2 hhp2 hz2 ho2 hmem2 hres2 hcur2 hcurVal2 hrep2 => by
      obtain ⟨y, heLoop, hextL, hspL, hrepL, hvalL⟩ :=
        scan_loop_ind R M p hup env hnext hnext1 hp hbelow specP hitCode retMiss retHit hitSp
          hwf (Env.fits_mono (l.le_widthAt OI W ρ) ρ hfit) hMissRep hMissVal hHitSpLe hHitExec
          vl' x₂ hbdd2 (hhp2 ▸ hpos.trans hext1.le) hz2 ho2 hres2 hcur2 hcurVal2 hrep2
          (fun a ha => ⟨hwfl a ha, hfitl.2 a ha⟩) (hfwEq.trans_le hW)
          (by
            rw [hhp2, hfcEq]
            fits)
      exact ⟨y, heLoop, hext1.trans_frontier (hhp2 ▸ hmem2 ▸ hextL),
        by
          rw [hhp2, hfcEq] at hspL
          rw [hSall]
          omega,
        hrepL, hvalL⟩)
  exact ⟨y, vl', (heL.seq heRest).mono (by
    rw [hfcEq]
    simp only [Nat.mul_add, Nat.mul_one]
    omega), hextY, hspY, hwfl, heql, hfitl, hrepY, hvalY⟩

/-- Compiled `.findB` satisfies `CompileSpec`. -/
theorem compile_findB (hord : LawfulMapEqFamily OI keyOrd) (hcompat : OpsMapCompatible OI keyOrd)
    {Γ : List (Ty B)} {t : Ty B} (l : Expr O Γ (.list t)) (p : Expr O (t :: Γ) .bool)
    (hu : UsesKeyOrd keyOrd (.findB l p))
    (env : RegEnv Γ (totalRegs rOp rMap totalSlots)) (next : ℕ)
    (h : next + (Expr.findB l p).regSlots ≤ totalSlots)
    (specL : CompileSpec R M l hu.left env next (by simp only [Expr.regSlots] at h; omega))
    (specP : CompileSpec R M p hu.right
      (RegEnv.cons (slotReg (next + 1) (by simp only [Expr.regSlots] at h; omega)) env) (next + 2)
      (by simp only [Expr.regSlots] at h; omega)) :
    CompileSpec R M (.findB l p) hu env next h := by
  intro w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep hW hSp
  have hnext : next < totalSlots := by simp only [Expr.regSlots] at h; omega
  have hnext1 : next + 1 < totalSlots := by simp only [Expr.regSlots] at h; omega
  have hS : 6 ≤ compileSpaceFactor R M := le_max_left ..
  let sCur : Fin (totalRegs rOp rMap totalSlots) := slotReg next hnext
  let sElem : Fin (totalRegs rOp rMap totalSlots) := slotReg (next + 1) hnext1
  have hten : ∀ (i : Fin (totalRegs rOp rMap totalSlots)), i.val < 10 → i ≠ sCur :=
    fun _ hi => lt_ten_ne_slot hi next hnext
  obtain ⟨y, vl', he, hext, hsp, hwfl, heql, hfitl, hrepY, hvalY⟩ :=
    scan_loop_exec R M hord hcompat (retTy := .opt t) l p hu.left hu.right env hnext hnext1
      (by simp only [Expr.regSlots] at h; omega) (by simp only [Expr.regSlots] at h; omega)
      specL specP (ram[ ⟪allocWords rHp rRes rTmp0 rOne ![sElem]⟫; sCur ← #0 ]) none some 1
      hbelow hbdd hpos hz ho hwf hfit hrep hW hSp (fun _ _ => rfl) (fun _ _ => trivial) (by omega)
      (fun st₄ a _ hpos4 hz4 ho4 _ hfitAlloc ha4 haVal4 => by
        obtain ⟨st₅, heAlloc, hhp5, hz5, hext5, hopt5, hoptVal5⟩ :=
          allocSome_scratch sElem (lt_ten_ne_slot (by simp) (next + 1) hnext1).symm
            st₄ hpos4 hz4 ho4 hfitAlloc ha4 haVal4
        set st₆ := st₅.set sCur 0
        have hhp6 : st₆.regs rHp = st₅.regs rHp := by wram_simp [st₆, hten]
        have hres6 : st₆.regs rRes = st₅.regs rRes := by wram_simp [st₆, hten]
        exact ⟨st₆, heAlloc.within.seq (ExecWithin.const (fits_zero w)), by omega,
          by wram_simp [st₆, hten, hz5], by wram_simp [st₆], hhp6 ▸ hext5,
          hhp6 ▸ hres6 ▸ hopt5, hhp6 ▸ hres6 ▸ hoptVal5⟩)
  let target := vl'.find? fun a => p.eval OI (.cons a ρ)
  have heqt : SemEquiv OI keyOrd (.opt t) target ((Expr.findB l p).eval OI ρ) := by
    have hwfP := WellFormedVal.forall₂ hwfl (Expr.eval_wellFormed hord hcompat l hu.left hwf) heql
    rcases hwfP.find? (fun a b ⟨ha, hb, hab⟩ =>
      Expr.eval_congr_envEquiv hord hcompat p hu.right (ρ₁ := .cons a ρ) (ρ₂ := .cons b ρ)
        ⟨ha, hwf⟩ ⟨hb, hwf⟩ ⟨hab, EnvEquiv.refl hwf⟩) with h | ⟨a, b, h₁, h₂, hab⟩
    · exact Or.inl h
    · exact Or.inr ⟨a, b, h₁, h₂, hab.2.2⟩
  exact ⟨y, he, target, hext, hsp, fun a ha => hwfl a (List.mem_of_find?_eq_some ha), heqt,
    Ty.fits_opt_iff.2 fun a ha =>
      Ty.fits_mono (le_findWidthAt (fun W' b => p.le_widthAt OI W' (.cons b ρ)) _ _) _ _
        (hfitl.2 a (List.mem_of_find?_eq_some ha)),
    by rwa [option_elim_some] at hrepY, by rwa [option_elim_some] at hvalY⟩

/-- Compiled `.anyB` satisfies `CompileSpec`. -/
theorem compile_anyB (hord : LawfulMapEqFamily OI keyOrd) (hcompat : OpsMapCompatible OI keyOrd)
    {Γ : List (Ty B)} {t : Ty B} (l : Expr O Γ (.list t)) (p : Expr O (t :: Γ) .bool)
    (hu : UsesKeyOrd keyOrd (.anyB l p))
    (env : RegEnv Γ (totalRegs rOp rMap totalSlots)) (next : ℕ)
    (h : next + (Expr.anyB l p).regSlots ≤ totalSlots)
    (specL : CompileSpec R M l hu.left env next (by simp only [Expr.regSlots] at h; omega))
    (specP : CompileSpec R M p hu.right
      (RegEnv.cons (slotReg (next + 1) (by simp only [Expr.regSlots] at h; omega)) env) (next + 2)
      (by simp only [Expr.regSlots] at h; omega)) :
    CompileSpec R M (.anyB l p) hu env next h := by
  intro w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep hW hSp
  have hnext : next < totalSlots := by simp only [Expr.regSlots] at h; omega
  have hnext1 : next + 1 < totalSlots := by simp only [Expr.regSlots] at h; omega
  let sCur : Fin (totalRegs rOp rMap totalSlots) := slotReg next hnext
  have hten : ∀ (i : Fin (totalRegs rOp rMap totalSlots)), i.val < 10 → i ≠ sCur :=
    fun _ hi => lt_ten_ne_slot hi next hnext
  obtain ⟨y, vl', he, hext, hsp, hwfl, heql, -, hrepY, -⟩ :=
    scan_loop_exec R M hord hcompat (retTy := .bool) l p hu.left hu.right env hnext hnext1
      (by simp only [Expr.regSlots] at h; omega) (by simp only [Expr.regSlots] at h; omega)
      specL specP (ram[ sCur ← #0 ]) false (fun _ => true) 0
      hbelow hbdd hpos hz ho hwf hfit hrep hW hSp (fun _ _ => rfl) (fun _ _ => trivial)
      (Nat.zero_le _)
      (fun st₄ _ _ _ hz4 _ hres1 _ _ _ => by
        set st₅ := st₄.set sCur 0
        have hhp5 : st₅.regs rHp = st₄.regs rHp := by wram_simp [st₅, hten]
        have hres5 : st₅.regs rRes = 1 := by wram_simp [st₅, hten, hres1]
        exact ⟨st₅, (ExecWithin.const (fits_zero w)).mono (by omega), by omega,
          by wram_simp [st₅, hten, hz4], by wram_simp [st₅], hhp5 ▸ PrefixFrame.refl le_rfl,
          hres5, trivial⟩)
  let target := vl'.any fun a => p.eval OI (.cons a ρ)
  have heqt : SemEquiv OI keyOrd .bool target ((Expr.anyB l p).eval OI ρ) :=
    (WellFormedVal.forall₂ hwfl (Expr.eval_wellFormed hord hcompat l hu.left hwf) heql).any_eq
      fun a b ⟨ha, hb, hab⟩ =>
        Expr.eval_congr_envEquiv hord hcompat p hu.right ⟨ha, hwf⟩ ⟨hb, hwf⟩
          ⟨hab, EnvEquiv.refl hwf⟩
  exact ⟨y, he, target, hext, hsp, trivial, heqt, trivial, by rwa [find?_elim_bool] at hrepY,
    trivial⟩

/-! ## 4. List Map (`compile_mapB`) -/

private theorem mapB_loop_ind {Γ : List (Ty B)} {t u : Ty B}
    (f : Expr O (t :: Γ) u) (huf : UsesKeyOrd keyOrd f)
    (env : RegEnv Γ (totalRegs rOp rMap totalSlots)) {next : ℕ}
    (hnext : next < totalSlots) (hnext1 : next + 1 < totalSlots) (hnext2 : next + 2 < totalSlots)
    (hf : next + 3 + f.regSlots ≤ totalSlots) (hbelow : env.Below next)
    (specF : CompileSpec R M f huf (RegEnv.cons (slotReg (next + 2) hnext2) env) (next + 3) hf)
    {w Wl Wtot : ℕ} {ρ : Env S Γ}
    (hwf : EnvWellFormed OI keyOrd ρ) (hfit : Env.Fits S Wl ρ) :
    let sCur := slotReg next hnext
    let sAcc := slotReg (next + 1) hnext1
    let sElem := slotReg (next + 2) hnext2
    let fCost := fun a => f.costAt OI (.cons a ρ)
    let loopCode : Code .standard (totalRegs rOp rMap totalSlots) :=
      ram[ while rZero < sCur do [
             sElem ← *sCur;
             ⟪readAt rTmp0 sCur sCur rOne⟫;
             ⟪compileExpr R M f huf (RegEnv.cons sElem env) (next + 3) hf⟫;
             ⟪allocCons rHp sAcc rTmp0 rTmp1 rZero rOne rRes sAcc⟫ ] ]
    ∀ (xs : List (t.denote S)) (ys ysSpec : List (u.denote S))
      (st : Data (totalRegs rOp rMap totalSlots)),
      st.Bounded w → 1 ≤ st.regs rHp → st.regs rZero = 0 → st.regs rOne = 1 →
      ValRep (BRep w) (st.regs rHp) st.mem (.list t) xs (st.regs sCur) →
      ValMapValid OI keyOrd (BRep w) (st.regs rHp) st.mem (.list t) xs (st.regs sCur) →
      ValRep (BRep w) (st.regs rHp) st.mem (.list u) ys (st.regs sAcc) →
      ValMapValid OI keyOrd (BRep w) (st.regs rHp) st.mem (.list u) ys (st.regs sAcc) →
      EnvRep OI keyOrd (BRep w) (st.regs rHp) st.mem env st.regs ρ →
      (∀ a ∈ xs, WellFormedVal OI keyOrd t a ∧ t.Fits S Wl a) →
      WellFormedVal OI keyOrd (.list u) ys →
      List.Forall₂ (SemEquiv OI keyOrd u) ys ysSpec →
      (∀ b ∈ ys, u.Fits S Wtot b) →
      mapWidthAt (fun W' a => f.widthAt OI W' (.cons a ρ)) Wl xs ≤ Wtot →
      Wtot ≤ w →
      Fits w (ys.length + xs.length) →
      Fits w (st.regs rHp + compileSpaceFactor R M * mapCostAt fCost xs) →
      ∃ y T ysFinal,
        ExecWithin w loopCode st y T ∧
        T + 20 * xs.length ≤ compileTimeFactor R M * mapCostAt fCost xs + 2 ∧
        1 ≤ y.regs rHp ∧ y.regs rZero = 0 ∧ y.regs rOne = 1 ∧
        PrefixFrame (st.regs rHp) (st.regs rHp) (y.regs rHp) st.mem y.mem ∧
        y.regs rHp + 3 * xs.length ≤ st.regs rHp + compileSpaceFactor R M * mapCostAt fCost xs ∧
        WellFormedVal OI keyOrd (.list u) ysFinal ∧
        List.Forall₂ (SemEquiv OI keyOrd u) ysFinal
          ((xs.map fun a => f.eval OI (.cons a ρ)).reverse ++ ysSpec) ∧
        (∀ b ∈ ysFinal, u.Fits S Wtot b) ∧
        ValRep (BRep w) (y.regs rHp) y.mem (.list u) ysFinal (y.regs sAcc) ∧
        ValMapValid OI keyOrd (BRep w) (y.regs rHp) y.mem (.list u) ysFinal (y.regs sAcc) := by
  intro sCur sAcc sElem fCost loopCode xs
  have hS : 6 ≤ compileSpaceFactor R M := le_max_left ..
  have hT : 64 ≤ compileTimeFactor R M := le_max_left ..
  induction xs with
  | nil =>
    intro ys ysSpec st _ hpos hz ho hcur _ hacc haccVal _ _ hwfys hysEq hfitys _ _ _ _
    have hcur0 : st.regs sCur = 0 := valRep_list_nil_eq_zero hcur
    exact ⟨st, 2, ys, ExecWithin.loop_exit (by simp [Cond.Holds, hz, hcur0]), by simp [mapCostAt],
      hpos, hz, ho, PrefixFrame.refl le_rfl, by simp [mapCostAt], hwfys,
      by simpa only [List.map_nil, List.reverse_nil, List.nil_append] using hysEq,
      hfitys, hacc, haccVal⟩
  | cons a xs' ih =>
    intro ys ysSpec st hbdd hpos hz ho hcur hcurVal hacc haccVal hrepEnv hxs hwfys hysEq
      hfitys hWtot hW hfitLen hSp
    have hcurPos : 1 ≤ st.regs sCur := valRep_list_cons_pos hcur
    have hcond : (Cond.lt rZero sCur).Holds st := by simp [Cond.Holds, hz]; omega
    have haP := hxs a List.mem_cons_self
    have hWf : f.widthAt OI Wl (.cons a ρ) ≤ Wtot := by simp only [mapWidthAt] at hWtot; omega
    have hSp' : Fits w (st.regs rHp + (compileSpaceFactor R M * fCost a +
        (compileSpaceFactor R M + compileSpaceFactor R M * mapCostAt fCost xs'))) := by
      simpa only [mapCostAt, Nat.mul_add, Nat.mul_one, Nat.add_assoc] using hSp
    obtain ⟨st₅, heBody, y, T', ysFinal, heTail, hT', hyPos, hyz, hyo, hextZ, hyHp, hwfFin,
        hEqFin, hFitFin, hyAcc, hyAccVal⟩ :=
      pop_and_eval_cont R M hnext hnext2 (by omega) (by omega) (by omega)
        (hbelow.mono (by omega)) (below_ne_slot hbelow hnext le_rfl)
        (below_ne_slot hbelow hnext2 (by omega)) specF (W' := Wl) (Tpost := 15) ρ
        (allocCons rHp sAcc rTmp0 rTmp1 rZero rOne rRes sAcc)
        (P := fun st₅ => ∃ y T' ysFinal,
          ExecWithin w loopCode st₅ y T' ∧
          T' + 20 * xs'.length ≤ compileTimeFactor R M * mapCostAt fCost xs' + 2 ∧
          1 ≤ y.regs rHp ∧ y.regs rZero = 0 ∧ y.regs rOne = 1 ∧
          PrefixFrame (st.regs rHp) (st.regs rHp) (y.regs rHp) st.mem y.mem ∧
          y.regs rHp + 3 * (a :: xs').length ≤
            st.regs rHp + compileSpaceFactor R M * mapCostAt fCost (a :: xs') ∧
          WellFormedVal OI keyOrd (.list u) ysFinal ∧
          List.Forall₂ (SemEquiv OI keyOrd u) ysFinal
            (((a :: xs').map fun x => f.eval OI (.cons x ρ)).reverse ++ ysSpec) ∧
          (∀ b ∈ ysFinal, u.Fits S Wtot b) ∧
          ValRep (BRep w) (y.regs rHp) y.mem (.list u) ysFinal (y.regs sAcc) ∧
          ValMapValid OI keyOrd (BRep w) (y.regs rHp) y.mem (.list u) ysFinal (y.regs sAcc))
        hbdd hpos hz ho hwf hfit haP.1 haP.2 hrepEnv hcur hcurVal (hWf.trans hW) (by fits)
        (fun st₄ y' hbdd4 hpos4 hz4 ho4 hext4 hsp4 hcur4 hcurVal4 _ _ henv4 hwfy' heqy'
            hfity' hrepy' hvaly' hslots4 => by
          have hsAcc4 := hslots4 (next + 1) hnext1 (by omega) (by omega) (by omega)
          obtain ⟨st₅, heCons, hhp5, hz5, ho5, hext5, hacc5, haccVal5, hslots5⟩ :=
            allocCons_scratch sAcc rRes (Or.inr (by simp [sAcc, slotReg]; omega)) (Or.inl rfl) st₄
              hpos4 hz4 ho4 (by fits) (by simp only [List.length_cons] at hfitLen; fits)
              hrepy' (hsAcc4 ▸ ValRep.frame hext4 hacc) hvaly'
              (hsAcc4 ▸ ValMapValid.frame hext4 hacc haccVal)
          have hcur5 := hslots5 next hnext (slotReg_ne_of_ne hnext hnext1 (by omega))
          obtain ⟨y, T', ysFinal, heTail, hT', hyPos, hyz, hyo, hextT, hspT, hwfFin, hEqFin,
              hFitFin, hyAcc, hyAccVal⟩ :=
            ih (y' :: ys) (f.eval OI (.cons a ρ) :: ysSpec) st₅ (heCons.bounded hbdd4)
              (by omega) hz5 ho5 (hcur5 ▸ ValRep.frame hext5 hcur4)
              (hcur5 ▸ ValMapValid.frame hext5 hcur4 hcurVal4) hacc5 haccVal5
              (henv4.frame_regs hbelow hext5 fun k hk hlt =>
                hslots5 k hk (slotReg_ne_of_ne hk hnext1 (by omega)))
              (fun b hb => hxs b (List.mem_cons_of_mem _ hb))
              (fun b hb => (List.mem_cons.1 hb).elim (fun hEq => hEq ▸ hwfy') (hwfys b))
              (.cons heqy' hysEq)
              (fun b hb => (List.mem_cons.1 hb).elim
                (fun hEq => hEq ▸ Ty.fits_mono hWf _ _ hfity') (hfitys b))
              (by simp only [mapWidthAt] at hWtot; omega) hW
              (by simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using hfitLen)
              (by fits)
          exact ⟨st₅, heCons, y, T', ysFinal, heTail, hT', hyPos, hyz, hyo,
            (hext4.trans_frontier hext5).trans_frontier hextT,
            by
              dsimp only [fCost] at hspT ⊢
              simp only [List.length_cons, mapCostAt, Nat.mul_add, Nat.mul_one]
              omega,
            hwfFin,
            by simpa only [List.map_cons, List.reverse_cons, List.append_assoc,
              List.singleton_append] using hEqFin,
            hFitFin, hyAcc, hyAccVal⟩)
    exact ⟨y, _, ysFinal, ExecWithin.loop_iter hcond heBody heTail,
      by
        dsimp only [fCost] at hT' ⊢
        simp only [List.length_cons, mapCostAt, Nat.mul_add, Nat.mul_one]
        omega,
      hyPos, hyz, hyo, hextZ, hyHp, hwfFin, hEqFin, hFitFin, hyAcc, hyAccVal⟩

/-- Compiled `.mapB` satisfies `CompileSpec`. -/
theorem compile_mapB (hord : LawfulMapEqFamily OI keyOrd) (hcompat : OpsMapCompatible OI keyOrd)
    {Γ : List (Ty B)} {t u : Ty B} (l : Expr O Γ (.list t)) (f : Expr O (t :: Γ) u)
    (hu : UsesKeyOrd keyOrd (.mapB l f))
    (env : RegEnv Γ (totalRegs rOp rMap totalSlots)) (next : ℕ)
    (h : next + (Expr.mapB l f).regSlots ≤ totalSlots)
    (specL : CompileSpec R M l hu.left env next (by simp only [Expr.regSlots] at h; omega))
    (specF : CompileSpec R M f hu.right
      (RegEnv.cons (slotReg (next + 2) (by simp only [Expr.regSlots] at h; omega)) env) (next + 3)
      (by simp only [Expr.regSlots] at h; omega)) :
    CompileSpec R M (.mapB l f) hu env next h := by
  intro w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep hW hSp
  have h3 : 3 ≤ (Expr.mapB l f).regSlots := le_max_of_le_right (Nat.le_add_right 3 _)
  have hnext : next < totalSlots := by omega
  have hnext1 : next + 1 < totalSlots := by omega
  have hnext2 : next + 2 < totalSlots := by omega
  have hT : 64 ≤ compileTimeFactor R M := le_max_left ..
  have hWl : l.widthAt OI W ρ ≤ w :=
    (le_mapWidthAt (fun W' a => f.le_widthAt OI W' (.cons a ρ)) _ _).trans hW
  obtain ⟨x₁, heL, vl', hext1, hsp1, hwfl, heql, hfitl, hrepl, hvall⟩ :=
    specL w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep hWl
      (hSp.of_le (Nat.add_le_add_left (Nat.mul_le_mul_left _
        ((Nat.le_add_right ..).trans (Nat.le_add_right ..))) _))
  obtain ⟨hbdd1, hz1, ho1, hrep1, -⟩ :=
    compileExpr_post R M hbelow hbdd hz ho heL hext1 hrep
  have hwfP := WellFormedVal.forall₂ hwfl (Expr.eval_wellFormed hord hcompat l hu.left hwf) heql
  have hmcEq : mapCostAt (fun a => f.costAt OI (.cons a ρ)) vl' =
      mapCostAt (fun a => f.costAt OI (.cons a ρ)) (l.eval OI ρ) :=
    mapCostAt_congr hwfP fun _ _ ⟨ha, hb, hab⟩ =>
      Expr.costAt_congr_envEquiv hord hcompat f hu.right ⟨ha, hwf⟩ ⟨hb, hwf⟩
        ⟨hab, EnvEquiv.refl hwf⟩
  have hmwEq : mapWidthAt (fun W' a => f.widthAt OI W' (.cons a ρ)) (l.widthAt OI W ρ) vl' =
      (Expr.mapB l f).widthAt OI W ρ :=
    mapWidthAt_congr _ hwfP fun _ _ ⟨ha, hb, hab⟩ =>
      Expr.widthAt_congr_envEquiv hord hcompat f hu.right _ ⟨ha, hwf⟩ ⟨hb, hwf⟩
        ⟨hab, EnvEquiv.refl hwf⟩
  have hcostM : ∀ k : ℕ, k * (Expr.mapB l f).costAt OI ρ =
      k * l.costAt OI ρ + k * mapCostAt (fun a => f.costAt OI (.cons a ρ)) vl' + k := fun k => by
    rw [hmcEq]
    simp only [Expr.costAt, Nat.mul_add, Nat.mul_one]
  have hSc := hcostM (compileSpaceFactor R M)
  have hTc := hcostM (compileTimeFactor R M)
  have hSp' := hSc ▸ hSp
  let sCur : Fin (totalRegs rOp rMap totalSlots) := slotReg next hnext
  let sAcc : Fin (totalRegs rOp rMap totalSlots) := slotReg (next + 1) hnext1
  let sElem : Fin (totalRegs rOp rMap totalSlots) := slotReg (next + 2) hnext2
  obtain ⟨z, heRest, hpost⟩ := init_cur_zero_cont
    (Tpost := compileTimeFactor R M * mapCostAt (fun a => f.costAt OI (.cons a ρ)) vl' + 7)
    hnext hbelow sAcc (lt_ten_ne_slot (by simp) (next + 1) hnext1)
    (lt_ten_ne_slot (by simp) (next + 1) hnext1) (lt_ten_ne_slot (by simp) (next + 1) hnext1)
    (slotReg_ne_of_ne hnext hnext1 (by omega))
    (fun k hk hlt => slotReg_ne_of_ne hk hnext1 (by omega)) x₁
    (ram[ while rZero < sCur do [
            sElem ← *sCur;
            ⟪readAt rTmp0 sCur sCur rOne⟫;
            ⟪compileExpr R M f hu.right (RegEnv.cons sElem env) (next + 3)
              (by simp only [Expr.regSlots] at h; omega)⟫;
            ⟪allocCons rHp sAcc rTmp0 rTmp1 rZero rOne rRes sAcc⟫ ];
          rTmp0 ← sAcc; rTmp2 ← #0;
          ⟪revIntoCode rHp rTmp0 rTmp2 rTmp3 rTmp4 rTmp5 rZero rOne⟫;
          rRes ← rTmp2 ])
    (P := fun z => CompilePost R M (.mapB l f) w W x z ρ)
    hbdd1 hz1 ho1 hrep1 hrepl hvall
    (fun x₂ hbdd2 hhp2 hz2 ho2 hmem2 hacc2 hcur2 hcurVal2 hrep2 => by
      have hfitLen : Fits w vl'.length := fits_of_bitLength_le (hfitl.1.trans hWl)
      obtain ⟨y, Tloop, ys', heLoop, hTloop, hyPos, hyz, hyo, hextL, hyHp, hwfys, hysEq,
          hfitys, hyAcc, hyAccVal⟩ :=
        mapB_loop_ind R M f hu.right env hnext hnext1 hnext2
          (by simp only [Expr.regSlots] at h; omega) hbelow specF
          (Wtot := (Expr.mapB l f).widthAt OI W ρ) hwf
          (Env.fits_mono (l.le_widthAt OI W ρ) ρ hfit) vl' [] [] x₂ hbdd2
          (hhp2 ▸ hpos.trans hext1.le) hz2 ho2 hcur2 hcurVal2 (hacc2.symm ▸ .nil)
          trivial hrep2 (fun a ha => ⟨hwfl a ha, hfitl.2 a ha⟩) nofun .nil nofun
          (le_of_eq hmwEq) hW (by simpa using hfitLen) (by rw [hhp2]; fits)
      have hysLen : ys'.length = vl'.length := by simpa using hysEq.length_eq
      obtain ⟨y₃, heRev, -, hy₃hp, -, -, hextRev, hy₃acc, hy₃accV, -, -⟩ :=
        rev_to_dst (OI := OI) (keyOrd := keyOrd) (BRep := BRep) (xs := ys') sAcc rRes
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) y hyPos hyz hyo hyAcc hyAccVal
          (by
            rw [hysLen]
            fits) (hysLen.symm ▸ hfitLen)
      have heqMap : SemEquiv OI keyOrd (.list u) ys'.reverse ((Expr.mapB l f).eval OI ρ) := by
        let _ : Trans (SemEquiv OI keyOrd u) (SemEquiv OI keyOrd u) (SemEquiv OI keyOrd u) :=
          ⟨SemEquiv.trans⟩
        exact List.Forall₂.trans
          (by simpa only [List.append_nil, List.reverse_reverse] using List.rel_reverse hysEq)
          (List.rel_map (fun {a b} ⟨ha, hb, hab⟩ =>
            Expr.eval_congr_envEquiv hord hcompat f hu.right (ρ₁ := .cons a ρ)
              (ρ₂ := .cons b ρ) ⟨ha, hwf⟩ ⟨hb, hwf⟩ ⟨hab, EnvEquiv.refl hwf⟩) hwfP)
      exact ⟨y₃, (heLoop.seq heRev).mono (by omega), ys'.reverse,
        (hext1.trans_frontier (hhp2 ▸ hmem2 ▸ hextL)).trans_frontier hextRev,
        by omega, fun b hb => hwfys b (List.mem_reverse.1 hb), heqMap,
        ⟨by
          rw [List.length_reverse, hysLen]
          exact hfitl.1.trans (le_mapWidthAt (fun W' a => f.le_widthAt OI W' (.cons a ρ)) _ _),
         fun b hb => hfitys b (List.mem_reverse.1 hb)⟩,
        hy₃acc, hy₃accV⟩)
  exact ⟨z, (heL.seq heRest).mono (by omega), hpost⟩

/-! ## 5. Right Fold (`compile_foldrB`) -/

private theorem foldrB_loop_ind (hord : LawfulMapEqFamily OI keyOrd)
    (hcompat : OpsMapCompatible OI keyOrd) {Γ : List (Ty B)} {t u : Ty B}
    (f : Expr O (t :: u :: Γ) u) (huf : UsesKeyOrd keyOrd f)
    (env : RegEnv Γ (totalRegs rOp rMap totalSlots)) {next : ℕ}
    (hnext : next < totalSlots) (hnext1 : next + 1 < totalSlots) (hnext2 : next + 2 < totalSlots)
    (hf : next + 3 + f.regSlots ≤ totalSlots) (hbelow : env.Below next)
    (specF : CompileSpec R M f huf
      (RegEnv.cons (slotReg (next + 2) hnext2) (RegEnv.cons (slotReg (next + 1) hnext1) env))
      (next + 3) hf)
    {w hpBound : ℕ} {ρ : Env S Γ}
    (hwf : EnvWellFormed OI keyOrd ρ) (hfitHpBound : Fits w hpBound) :
    let sCur := slotReg next hnext
    let sAcc := slotReg (next + 1) hnext1
    let sElem := slotReg (next + 2) hnext2
    let fVal := fun x acc => f.eval OI (.cons x (.cons acc ρ))
    let fCost := fun x acc => f.costAt OI (.cons x (.cons acc ρ))
    let fW := fun W' x acc => f.widthAt OI W' (.cons x (.cons acc ρ))
    let loopCode : Code .standard (totalRegs rOp rMap totalSlots) :=
      ram[ while rZero < sCur do [
             sElem ← *sCur;
             ⟪readAt rTmp0 sCur sCur rOne⟫;
             ⟪compileExpr R M f huf (RegEnv.cons sElem (RegEnv.cons sAcc env)) (next + 3) hf⟫;
             sAcc ← rRes ] ]
    ∀ (rs : List (t.denote S)) (W' : ℕ) (acc' : u.denote S)
      (st : Data (totalRegs rOp rMap totalSlots)),
      st.Bounded w → 1 ≤ st.regs rHp → st.regs rZero = 0 → st.regs rOne = 1 →
      Env.Fits S W' ρ →
      (∀ a ∈ rs, WellFormedVal OI keyOrd t a ∧ t.Fits S W' a) →
      WellFormedVal OI keyOrd u acc' → u.Fits S W' acc' →
      ValRep (BRep w) (st.regs rHp) st.mem (.list t) rs (st.regs sCur) →
      ValMapValid OI keyOrd (BRep w) (st.regs rHp) st.mem (.list t) rs (st.regs sCur) →
      ValRep (BRep w) (st.regs rHp) st.mem u acc' (st.regs sAcc) →
      ValMapValid OI keyOrd (BRep w) (st.regs rHp) st.mem u acc' (st.regs sAcc) →
      EnvRep OI keyOrd (BRep w) (st.regs rHp) st.mem env st.regs ρ →
      foldrWidthAt fVal fW W' acc' rs.reverse ≤ w →
      st.regs rHp + compileSpaceFactor R M * foldrCostAt fVal fCost acc' rs.reverse ≤
        hpBound + 3 * rs.length →
      ∃ y T final,
        ExecWithin w loopCode st y T ∧
        T + 20 * rs.length ≤ compileTimeFactor R M * foldrCostAt fVal fCost acc' rs.reverse + 2 ∧
        PrefixFrame (st.regs rHp) (st.regs rHp) (y.regs rHp) st.mem y.mem ∧
        y.regs rHp ≤ hpBound ∧
        WellFormedVal OI keyOrd u final ∧
        SemEquiv OI keyOrd u final (rs.reverse.foldr fVal acc') ∧
        u.Fits S (foldrWidthAt fVal fW W' acc' rs.reverse) final ∧
        ValRep (BRep w) (y.regs rHp) y.mem u final (y.regs sAcc) ∧
        ValMapValid OI keyOrd (BRep w) (y.regs rHp) y.mem u final (y.regs sAcc) := by
  intro sCur sAcc sElem fVal fCost fW loopCode rs
  have hS : 6 ≤ compileSpaceFactor R M := le_max_left ..
  have hT : 64 ≤ compileTimeFactor R M := le_max_left ..
  have hbelowA : (RegEnv.cons (t := u) sAcc env).Below (next + 3) :=
    RegEnv.Below.cons (hbelow.mono (by omega)) hnext1 (by omega)
  have hneCur : ∀ {s} (v : Var (u :: Γ) s), (RegEnv.cons sAcc env).get v ≠ sCur := by
    rintro _ (_ | v)
    · exact slotReg_ne_of_ne hnext1 hnext (by omega)
    · exact below_ne_slot hbelow hnext le_rfl v
  have hneElem : ∀ {s} (v : Var (u :: Γ) s), (RegEnv.cons sAcc env).get v ≠ sElem := by
    rintro _ (_ | v)
    · exact slotReg_ne_of_ne hnext1 hnext2 (by omega)
    · exact below_ne_slot hbelow hnext2 (by omega) v
  induction rs with
  | nil =>
    intro W' acc' st _ _ hz _ _ _ hwfAcc hfitAcc hcur _ hacc haccVal _ _ hroom
    have hcur0 : st.regs sCur = 0 := valRep_list_nil_eq_zero hcur
    have hroom' : st.regs rHp ≤ hpBound := by
      simpa only [List.reverse_nil, foldrCostAt, List.length_nil, Nat.mul_zero, Nat.add_zero]
        using hroom
    exact ⟨st, 2, acc', ExecWithin.loop_exit (by simp [Cond.Holds, hz, hcur0]),
      by simp [foldrCostAt], PrefixFrame.refl le_rfl, hroom',
      hwfAcc, SemEquiv.refl hwfAcc, hfitAcc, hacc, haccVal⟩
  | cons a rs' ih =>
    intro W' acc' st hbdd hpos hz ho hfitEnv hrs hwfAcc hfitAcc hcur hcurVal hacc haccVal
      hrepEnv hW hroom
    have hcurPos : 1 ≤ st.regs sCur := valRep_list_cons_pos hcur
    have hcond : (Cond.lt rZero sCur).Holds st := by simp [Cond.Holds, hz]; omega
    have haP := hrs a List.mem_cons_self
    have hWrev : foldrWidthAt fVal fW W' acc' (a :: rs').reverse =
        foldrWidthAt fVal fW (fW W' a acc') (fVal a acc') rs'.reverse := by
      rw [List.reverse_cons, foldrWidthAt_append_singleton]
    have hCrev : foldrCostAt fVal fCost acc' (a :: rs').reverse =
        fCost a acc' + 1 + foldrCostAt fVal fCost (fVal a acc') rs'.reverse := by
      rw [List.reverse_cons, foldrCostAt_append_singleton]
    have hWf : fW W' a acc' ≤ w := by
      rw [hWrev] at hW
      exact (le_foldrWidthAt (fun W'' x b => f.le_widthAt OI W'' (.cons x (.cons b ρ))) _ _
        _).trans hW
    have hlenCost : rs'.length ≤ foldrCostAt fVal fCost (fVal a acc') rs'.reverse := by
      simpa only [List.length_reverse] using length_le_foldrCostAt (fVal := fVal) (fCost := fCost)
        (fVal a acc') rs'.reverse
    have hSpF : Fits w (st.regs rHp + compileSpaceFactor R M * fCost a acc') := by
      have h3r : 3 * rs'.length ≤
          compileSpaceFactor R M * foldrCostAt fVal fCost (fVal a acc') rs'.reverse :=
        Nat.mul_le_mul (by omega) hlenCost
      simp only [hCrev, List.length_cons, Nat.mul_add, Nat.mul_one] at hroom
      fits
    obtain ⟨st₄, heBody, y, T', final, heTail, hT', hextZ, hhpY, hwfFin, heqFin, hfitFin,
        hyAcc, hyAccVal⟩ :=
      pop_and_eval_cont R M hnext hnext2 (by omega) (by omega) (by omega) hbelowA hneCur hneElem
        specF (W' := W') (Tpost := 1) (.cons acc' ρ) (ram[ sAcc ← rRes ])
        (P := fun st₄ => ∃ y T' final,
          ExecWithin w loopCode st₄ y T' ∧
          T' + 20 * rs'.length ≤
            compileTimeFactor R M * foldrCostAt fVal fCost (fVal a acc') rs'.reverse + 2 ∧
          PrefixFrame (st.regs rHp) (st.regs rHp) (y.regs rHp) st.mem y.mem ∧
          y.regs rHp ≤ hpBound ∧
          WellFormedVal OI keyOrd u final ∧
          SemEquiv OI keyOrd u final ((a :: rs').reverse.foldr fVal acc') ∧
          u.Fits S (foldrWidthAt fVal fW W' acc' (a :: rs').reverse) final ∧
          ValRep (BRep w) (y.regs rHp) y.mem u final (y.regs sAcc) ∧
          ValMapValid OI keyOrd (BRep w) (y.regs rHp) y.mem u final (y.regs sAcc))
        hbdd hpos hz ho ⟨hwfAcc, hwf⟩ ⟨hfitAcc, hfitEnv⟩ haP.1 haP.2
        (EnvRep.cons hacc haccVal hrepEnv) hcur hcurVal hWf hSpF
        (fun st₃ acc'' hbdd3 hpos3 hz3 ho3 hext3 hsp3 hcur3 hcurVal3 _ _ henv3 hwfAcc''
            heqAcc'' hfitAcc'' hrepAcc'' hvalAcc'' _ => by
          obtain ⟨heS, hbdd4, hhp4, hz4, ho4, hmem4, -, hacc4, haccVal4, henv4, hslots4⟩ :=
            save_res_slot (hbelow.mono (by omega)) hnext1 hbdd3 hz3 ho3
              (fun v => henv3 (.succ v)) hrepAcc'' hvalAcc''
          have hcur4Eq := hslots4 next hnext (by omega)
          have hwfRs : WellFormedVal OI keyOrd (.list t) rs'.reverse :=
            fun b hb => (hrs b (List.mem_cons_of_mem _ (List.mem_reverse.1 hb))).1
          have hrsRefl := WellFormedVal.forall₂ hwfRs hwfRs (SemEquiv.refl (t := .list t) hwfRs)
          have hwfNext : WellFormedVal OI keyOrd u (fVal a acc') :=
            Expr.eval_wellFormed hord hcompat f huf ⟨haP.1, hwfAcc, hwf⟩
          obtain ⟨hWcong, hCcong, hfoldEq⟩ :=
            foldrB_congr hord hcompat f huf hwf (fW W' a acc') hrsRefl hwfAcc'' hwfNext heqAcc''
          dsimp only [fVal, fCost, fW] at hWrev hCrev hW hroom hsp3 hWcong hCcong ⊢
          have hWle : W' ≤ f.widthAt OI W' (.cons a (.cons acc' ρ)) :=
            f.le_widthAt OI W' (.cons a (.cons acc' ρ))
          obtain ⟨y, T', final, heTail, hT', hextT, hhpY, hwfFin, heqFin, hfitFin, hyAcc,
              hyAccVal⟩ :=
            ih (f.widthAt OI W' (.cons a (.cons acc' ρ))) acc'' _ hbdd4 (hhp4 ▸ hpos3) hz4 ho4
              (Env.fits_mono hWle ρ hfitEnv)
              (fun b hb => let hbP := hrs b (List.mem_cons_of_mem _ hb)
                ⟨hbP.1, Ty.fits_mono hWle _ _ hbP.2⟩)
              hwfAcc'' hfitAcc'' (hhp4 ▸ hmem4 ▸ hcur4Eq.symm ▸ hcur3)
              (hhp4 ▸ hmem4 ▸ hcur4Eq.symm ▸ hcurVal3) hacc4 haccVal4 henv4
              (hWcong.trans_le (hWrev ▸ hW))
              (by
                rw [hCcong, hhp4]
                simp only [hCrev, List.length_cons, Nat.mul_add, Nat.mul_one] at hroom
                omega)
          refine ⟨_, heS, y, T', final, heTail, hCcong ▸ hT',
            hext3.trans_frontier (hhp4 ▸ hmem4 ▸ hextT), hhpY, hwfFin,
            by
              rw [List.reverse_cons, List.foldr_append, List.foldr_cons, List.foldr_nil]
              exact heqFin.trans hfoldEq,
            hWrev.symm ▸ hWcong ▸ hfitFin, hyAcc, hyAccVal⟩)
    exact ⟨y, _, final, ExecWithin.loop_iter hcond heBody heTail,
      by
        dsimp only [fVal, fCost] at hCrev hT' ⊢
        simp only [hCrev, List.length_cons, Nat.mul_add, Nat.mul_one]
        omega,
      hextZ, hhpY, hwfFin, heqFin, hfitFin, hyAcc, hyAccVal⟩

/-- Compiled `.foldrB` satisfies `CompileSpec`. -/
theorem compile_foldrB (hord : LawfulMapEqFamily OI keyOrd) (hcompat : OpsMapCompatible OI keyOrd)
    {Γ : List (Ty B)} {t u : Ty B} (l : Expr O Γ (.list t)) (z : Expr O Γ u)
    (f : Expr O (t :: u :: Γ) u) (hu : UsesKeyOrd keyOrd (.foldrB l z f))
    (env : RegEnv Γ (totalRegs rOp rMap totalSlots)) (next : ℕ)
    (h : next + (Expr.foldrB l z f).regSlots ≤ totalSlots)
    (specL : CompileSpec R M l hu.left env next (by simp only [Expr.regSlots] at h; omega))
    (specZ : CompileSpec R M z hu.right.left env (next + 1)
      (by simp only [Expr.regSlots] at h; omega))
    (specF : CompileSpec R M f hu.right.right
      (RegEnv.cons (slotReg (next + 2) (by simp only [Expr.regSlots] at h; omega))
        (RegEnv.cons (slotReg (next + 1) (by simp only [Expr.regSlots] at h; omega)) env))
      (next + 3) (by simp only [Expr.regSlots] at h; omega)) :
    CompileSpec R M (.foldrB l z f) hu env next h := by
  intro w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep hW hSp
  have hnext : next < totalSlots := by simp only [Expr.regSlots] at h; omega
  have hnext1 : next + 1 < totalSlots := by simp only [Expr.regSlots] at h; omega
  have hnext2 : next + 2 < totalSlots := by simp only [Expr.regSlots] at h; omega
  have hS : 6 ≤ compileSpaceFactor R M := le_max_left ..
  have hT : 64 ≤ compileTimeFactor R M := le_max_left ..
  have hW0 : max (l.widthAt OI W ρ) (z.widthAt OI W ρ) ≤ w :=
    (le_foldrWidthAt (fun W' a acc => f.le_widthAt OI W' (.cons a (.cons acc ρ))) _ _ _).trans hW
  let sCur : Fin (totalRegs rOp rMap totalSlots) := slotReg next hnext
  let sAcc : Fin (totalRegs rOp rMap totalSlots) := slotReg (next + 1) hnext1
  let sElem : Fin (totalRegs rOp rMap totalSlots) := slotReg (next + 2) hnext2
  let fVal := fun a acc => f.eval OI (.cons a (.cons acc ρ))
  let fCost := fun a acc => f.costAt OI (.cons a (.cons acc ρ))
  have hSall : compileSpaceFactor R M * (Expr.foldrB l z f).costAt OI ρ =
      compileSpaceFactor R M * (l.costAt OI ρ + z.costAt OI ρ) +
        compileSpaceFactor R M * foldrCostAt fVal fCost (z.eval OI ρ) (l.eval OI ρ) +
        compileSpaceFactor R M := by
    simp only [Expr.costAt, fVal, fCost, Nat.mul_add, Nat.mul_one]
  have hSp' := hSall ▸ hSp
  obtain ⟨zEnd, heAll, hpost⟩ := eval_two_seq_cont R M
    (Tpost := compileTimeFactor R M * foldrCostAt fVal fCost (z.eval OI ρ) (l.eval OI ρ) + 10)
    hnext hbelow specL specZ
    (ram[ sAcc ← rRes; rTmp0 ← sCur; rTmp2 ← #0;
          ⟪revIntoCode rHp rTmp0 rTmp2 rTmp3 rTmp4 rTmp5 rZero rOne⟫;
          sCur ← rTmp2;
          while rZero < sCur do [
            sElem ← *sCur;
            ⟪readAt rTmp0 sCur sCur rOne⟫;
            ⟪compileExpr R M f hu.right.right (RegEnv.cons sElem (RegEnv.cons sAcc env)) (next + 3)
              (by simp only [Expr.regSlots] at h; omega)⟫;
            sAcc ← rRes ];
          rRes ← sAcc ])
    (P := fun st => CompilePost R M (.foldrB l z f) w W x st ρ)
    hbdd hpos hz ho hwf hfit hrep (by omega) (by omega) (by fits)
    (fun y vl' vz' hbddY hposY hzY hoY hextY hspY hwfl hwfz heql heqz hfitl hfitz hrepl hvall
        hrepz hvalz hrepY => by
      have hwfP := WellFormedVal.forall₂ hwfl
        (Expr.eval_wellFormed hord hcompat l hu.left hwf) heql
      obtain ⟨hWeq, hCeq, hfoldEq⟩ :=
        foldrB_congr hord hcompat f hu.right.right hwf
          (max (l.widthAt OI W ρ) (z.widthAt OI W ρ)) hwfP hwfz
          (Expr.eval_wellFormed hord hcompat z hu.right.left hwf) heqz
      have hlenLe : vl'.length ≤ foldrCostAt fVal fCost vz' vl' := length_le_foldrCostAt vz' vl'
      have h3l : 3 * vl'.length ≤ compileSpaceFactor R M *
          foldrCostAt fVal fCost (z.eval OI ρ) (l.eval OI ρ) := by
        dsimp only [fVal, fCost]
        rw [← hCeq]
        exact Nat.mul_le_mul (by omega) hlenLe
      have hfitLen : Fits w vl'.length := fits_of_bitLength_le (hfitl.1.trans (by omega))
      obtain ⟨heS, hbdd1, hy1hp, hy1z, hy1o, hy1mem, -, hy1acc, hy1accV, hy1env, hy1slots⟩ :=
        save_res_slot (hbelow.mono (by omega)) hnext1 hbddY hzY hoY hrepY hrepz hvalz
      have hy1cur := hy1slots next hnext (by omega)
      obtain ⟨y₄, heRev, heRevCont, hy₄hp, hy₄z, hy₄o, hext4, hy₄cur, hy₄curV, -, hy₄slots⟩ :=
        rev_to_dst (OI := OI) (keyOrd := keyOrd) (BRep := BRep) (xs := vl') sCur sCur
          (lt_ten_ne_slot (by simp) next hnext) (lt_ten_ne_slot (by simp) next hnext)
          (lt_ten_ne_slot (by simp) next hnext) (lt_ten_ne_slot (by simp) next hnext) _
          (hy1hp ▸ hposY) hy1z hy1o (hy1hp ▸ hy1mem ▸ hy1cur.symm ▸ hrepl)
          (hy1hp ▸ hy1mem ▸ hy1cur.symm ▸ hvall) (hy1hp ▸ by fits) hfitLen
      have hy₄accEq := hy₄slots (next + 1) hnext1 (slotReg_ne_of_ne hnext1 hnext (by omega))
      obtain ⟨y₅, Tloop, final, heLoop, hTloop, hext5, hhp5, hwfFin, heqFin, hfitFin,
          hy₅acc, hy₅accVal⟩ :=
        foldrB_loop_ind R M hord hcompat f hu.right.right env hnext hnext1 hnext2
          (by simp only [Expr.regSlots] at h; omega) hbelow specF hwf hSp
          vl'.reverse (max (l.widthAt OI W ρ) (z.widthAt OI W ρ)) vz' y₄ (heRev.bounded hbdd1)
          (by omega) hy₄z hy₄o
          (Env.fits_mono ((l.le_widthAt OI W ρ).trans (le_max_left ..)) ρ hfit)
          (fun a ha => ⟨hwfl a (List.mem_reverse.1 ha),
            Ty.fits_mono (le_max_left ..) _ _ (hfitl.2 a (List.mem_reverse.1 ha))⟩)
          hwfz (Ty.fits_mono (le_max_right ..) _ _ hfitz) hy₄cur hy₄curV
          (hy₄accEq.symm ▸ ValRep.frame hext4 hy1acc)
          (hy₄accEq.symm ▸ ValMapValid.frame hext4 hy1acc hy1accV)
          (hy1env.frame_regs hbelow hext4 fun k hk hlt =>
            hy₄slots k hk (slotReg_ne_of_ne hk hnext (by omega)))
          (by
            rw [List.reverse_reverse, hWeq]
            exact hW)
          (by
            dsimp only [fVal, fCost] at hCeq hSall ⊢
            rw [List.reverse_reverse, List.length_reverse, hy₄hp, hy1hp, hCeq, hSall]
            omega)
      obtain ⟨heC, hy₆hp, hy₆res, hy₆mem⟩ := copy_to_res (w := w) y₅ sAcc
      refine ⟨_, (heS.seq (heRevCont (heLoop.seq heC))).mono (by
          dsimp only [fVal, fCost] at hCeq hTloop ⊢
          rw [List.reverse_reverse, List.length_reverse, hCeq] at hTloop
          omega),
        final, (hextY.trans_frontier (hy1hp ▸ hy1mem ▸ hext4)).trans_frontier
          (hy₆hp ▸ hy₆mem ▸ hext5),
        hy₆hp ▸ hhp5, hwfFin,
        SemEquiv.trans (by simpa only [List.reverse_reverse] using heqFin) hfoldEq,
        by simpa only [List.reverse_reverse, Expr.widthAt, hWeq] using hfitFin,
        hy₆hp ▸ hy₆mem ▸ hy₆res.symm ▸ hy₅acc, hy₆hp ▸ hy₆mem ▸ hy₆res.symm ▸ hy₅accVal⟩)
  exact ⟨zEnd, heAll.mono
    (by simp only [fVal, fCost, Expr.costAt, Nat.mul_add, Nat.mul_one]; omega), hpost⟩

/-! ## 6. Runtime-Bounded State-Machine Iteration (`compile_whileB`) -/

private theorem whileB_loop_ind (hord : LawfulMapEqFamily OI keyOrd)
    (hcompat : OpsMapCompatible OI keyOrd) {Γ : List (Ty B)} {s : Ty B}
    (step : Expr O (s :: Γ) (.opt s)) (hus : UsesKeyOrd keyOrd step)
    (env : RegEnv Γ (totalRegs rOp rMap totalSlots)) {next : ℕ}
    (hnext : next < totalSlots) (hnext1 : next + 1 < totalSlots)
    (hs : next + 2 + step.regSlots ≤ totalSlots) (hbelow : env.Below next)
    (specStep : CompileSpec R M step hus
      (RegEnv.cons (slotReg (next + 1) hnext1) env) (next + 2) hs)
    {w : ℕ} {ρ : Env S Γ} (hwf : EnvWellFormed OI keyOrd ρ) :
    let sCount := slotReg next hnext
    let sState := slotReg (next + 1) hnext1
    let sVal := fun a => step.eval OI (.cons a ρ)
    let sCost := fun a => step.costAt OI (.cons a ρ)
    let sW := fun W' a => step.widthAt OI W' (.cons a ρ)
    let loopCode : Code .standard (totalRegs rOp rMap totalSlots) :=
      ram[ while rZero < sCount do [
             sCount ← sCount - rOne;
             ⟪compileExpr R M step hus (RegEnv.cons sState env) (next + 2) hs⟫;
             if rRes = rZero then [ sCount ← #0 ]
             else [ sState ← *rRes ] ] ]
    ∀ (n W' : ℕ) (cur : s.denote S) (st : Data (totalRegs rOp rMap totalSlots)),
      st.Bounded w → 1 ≤ st.regs rHp → st.regs rZero = 0 → st.regs rOne = 1 →
      st.regs sCount = n → Fits w n →
      Env.Fits S W' ρ → WellFormedVal OI keyOrd s cur → s.Fits S W' cur →
      ValRep (BRep w) (st.regs rHp) st.mem s cur (st.regs sState) →
      ValMapValid OI keyOrd (BRep w) (st.regs rHp) st.mem s cur (st.regs sState) →
      EnvRep OI keyOrd (BRep w) (st.regs rHp) st.mem env st.regs ρ →
      whileWidthAt sVal sW W' n cur ≤ w →
      Fits w (st.regs rHp + compileSpaceFactor R M * whileCostAt sVal sCost n cur) →
      ∃ y final,
        ExecWithin w loopCode st y (compileTimeFactor R M * whileCostAt sVal sCost n cur + 2) ∧
        PrefixFrame (st.regs rHp) (st.regs rHp) (y.regs rHp) st.mem y.mem ∧
        y.regs rHp ≤ st.regs rHp + compileSpaceFactor R M * whileCostAt sVal sCost n cur ∧
        WellFormedVal OI keyOrd s final ∧
        SemEquiv OI keyOrd s final (whileEval sVal n cur) ∧
        s.Fits S (whileWidthAt sVal sW W' n cur) final ∧
        ValRep (BRep w) (y.regs rHp) y.mem s final (y.regs sState) ∧
        ValMapValid OI keyOrd (BRep w) (y.regs rHp) y.mem s final (y.regs sState) := by
  intro sCount sState sVal sCost sW loopCode n
  have hT : 64 ≤ compileTimeFactor R M := le_max_left ..
  have hten : ∀ (i : Fin (totalRegs rOp rMap totalSlots)), i.val < 10 →
      ∀ (k : ℕ) (hk : k < totalSlots), i ≠ slotReg k hk := fun _ hi k hk => lt_ten_ne_slot hi k hk
  have hs01 : sCount ≠ sState := slotReg_ne_of_ne hnext hnext1 (by omega)
  have hbelowS : (RegEnv.cons (t := s) sState env).Below (next + 2) :=
    RegEnv.Below.cons (hbelow.mono (by omega)) hnext1 (by omega)
  induction n with
  | zero =>
    intro W' cur st _ _ hz _ hcnt _ _ hcurWf hcurFit hcurRep hcurVal _ _ _
    exact ⟨st, cur, ExecWithin.loop_exit (by simp [Cond.Holds, hz, hcnt]),
      PrefixFrame.refl le_rfl, le_rfl, hcurWf, SemEquiv.refl hcurWf, hcurFit, hcurRep, hcurVal⟩
  | succ m ih =>
    intro W' cur st hbdd hpos hz ho hcnt hfitN hfitEnv hcurWf hcurFit hcurRep hcurVal
      hrepEnv hW hSp
    have hcond : (Cond.lt rZero sCount).Holds st := by simp [Cond.Holds, hz, hcnt]
    have hfitM : Fits w m := by fits
    have hWstep : sW W' cur ≤ w := by
      simp only [whileWidthAt] at hW
      cases hval : sVal cur with
      | none =>
        rw [hval] at hW
        exact hW
      | some _ =>
        rw [hval] at hW
        exact (le_whileWidthAt (fun W'' a => step.le_widthAt OI W'' (.cons a ρ)) m _ _).trans hW
    have hsub : Fits w (BinOp.sub.eval (st.regs sCount) (st.regs rOne)) := by
      rw [BinOp.eval, hcnt, ho, Nat.add_sub_cancel]
      exact hfitM
    set st₁ := st.set sCount (BinOp.sub.eval (st.regs sCount) (st.regs rOne))
    have he1 : ExecWithin w (.op (.bin .sub sCount sCount rOne)) st st₁ 1 := (Exec.bin hsub).within
    have hst₁hp : st₁.regs rHp = st.regs rHp := by wram_simp [st₁, hten, sCount]
    have hst₁z : st₁.regs rZero = 0 := by wram_simp [st₁, hten, sCount, hz]
    have hst₁o : st₁.regs rOne = 1 := by wram_simp [st₁, hten, sCount, ho]
    have hst₁st : st₁.regs sState = st.regs sState := by wram_simp [st₁, hs01.symm]
    have hrep₁ : EnvRep OI keyOrd (BRep w) (st₁.regs rHp) st₁.mem (RegEnv.cons sState env)
        st₁.regs (.cons cur ρ) :=
      EnvRep.cons (hst₁hp ▸ hst₁st ▸ hcurRep) (hst₁hp ▸ hst₁st ▸ hcurVal)
        (hst₁hp ▸ hrepEnv.set_slot hbelow hnext le_rfl _)
    have hSpStep : Fits w (st₁.regs rHp + compileSpaceFactor R M * sCost cur) := by
      rw [hst₁hp]
      cases hval : sVal cur <;> simp only [whileCostAt, hval, Nat.add_zero, Nat.mul_add] at hSp <;>
        fits
    obtain ⟨st₂, he2, optNext, hext2, hsp2, hwfOpt, heqOpt, hfitOpt, hrepOpt, hvalOpt⟩ :=
      specStep w W' st₁ (.cons cur ρ) hbelowS (he1.bounded hbdd) (hst₁hp ▸ hpos) hst₁z hst₁o
        ⟨hcurWf, hwf⟩ ⟨hcurFit, hfitEnv⟩ hrep₁ hWstep hSpStep
    obtain ⟨hbdd2, hz2, ho2, hrep2, hslots2⟩ :=
      compileExpr_post R M hbelowS (he1.bounded hbdd) hst₁z hst₁o he2 hext2 hrep₁
    have hext2' : PrefixFrame (st.regs rHp) (st.regs rHp) (st₂.regs rHp) st.mem st₂.mem :=
      hst₁hp ▸ hext2
    cases optNext with
    | none =>
      have hnone : sVal cur = none := heqOpt.elim And.right fun ⟨_, _, h1, _, _⟩ => nomatch h1
      set st₃ := st₂.set sCount 0
      have hhp3 : st₃.regs rHp = st₂.regs rHp := by wram_simp [st₃, hten, sCount]
      have hst3 : st₃.regs sState = st₂.regs sState := by wram_simp [st₃, hs01.symm]
      dsimp only [sVal, sCost, sW] at hnone hsp2 ⊢
      refine ⟨st₃, cur, (ExecWithin.loop_once hcond
          (he1.seq (he2.seq (ExecWithin.branch_pos
            (by simp [Cond.Holds, show st₂.regs rRes = 0 from hrepOpt, hz2])
            (ExecWithin.const (d := sCount) (fits_zero w)))))
          (by simp [Cond.Holds])).mono (by
          simp only [whileCostAt, hnone, Nat.add_zero, Nat.mul_add, Nat.mul_one]
          omega),
        hhp3 ▸ hext2',
        by simp only [whileCostAt, hnone, Nat.add_zero, Nat.mul_add, Nat.mul_one] at hsp2 ⊢; omega,
        hcurWf,
        by
          simp only [whileEval, hnone]
          exact SemEquiv.refl hcurWf,
        by
          simp only [whileWidthAt, hnone]
          exact Ty.fits_mono (step.le_widthAt OI W' (.cons cur ρ)) _ _ hcurFit,
        hhp3 ▸ hst3 ▸ (hrep2 .zero).1, hhp3 ▸ hst3 ▸ (hrep2 .zero).2⟩
    | some cur' =>
      obtain ⟨nextSpec, hsome, heqNext⟩ : ∃ nextSpec, sVal cur = some nextSpec ∧
          SemEquiv OI keyOrd s cur' nextSpec := by
        rcases heqOpt with ⟨h1, _⟩ | ⟨_, b, h1, h2, hab⟩
        · exact nomatch h1
        · cases h1
          exact ⟨b, h2, hab⟩
      have hresNe : st₂.regs rRes ≠ 0 := by
        obtain ⟨hposR, _⟩ := hrepOpt
        omega
      obtain ⟨heLoad, hcur'Rep⟩ := ValRep.load_some (BRep := BRep w) sState rRes st₂ hrepOpt
      set st₃ := st₂.set sState (st₂.mem (st₂.regs rRes))
      have hhp3 : st₃.regs rHp = st₂.regs rHp := by wram_simp [st₃, hten, sState]
      have hcnt3 : st₃.regs sCount = m := by
        rw [show st₃.regs sCount = st₂.regs sCount by wram_simp [st₃, hs01],
          hslots2 next hnext (by omega)]
        wram_simp [st₁, BinOp.eval, hcnt, ho]
      have hwfSpec : WellFormedVal OI keyOrd s nextSpec :=
        Expr.eval_wellFormed hord hcompat step hus (ρ := .cons cur ρ) ⟨hcurWf, hwf⟩ nextSpec hsome
      obtain ⟨hWcong, hCcong, hEcong⟩ :=
        whileB_congr hord hcompat step hus hwf m (sW W' cur) (hwfOpt cur' rfl) hwfSpec heqNext
      have henv2 : EnvRep OI keyOrd (BRep w) (st₂.regs rHp) st₂.mem env st₂.regs ρ :=
        fun v => hrep2 (.succ v)
      simp only [whileWidthAt, hsome] at hW
      simp only [whileCostAt, hsome, Nat.mul_add, Nat.mul_one] at hSp
      dsimp only [sVal, sCost, sW] at hsome hW hSp hWcong hCcong ⊢
      obtain ⟨y, final, heTail, hextT, hspT, hwfFin, heqFin, hfitFin, hyRep, hyVal⟩ :=
        ih (step.widthAt OI W' (.cons cur ρ)) cur' st₃ (heLoad.within.bounded hbdd2)
          (hhp3 ▸ hpos.trans hext2'.le) (by wram_simp [st₃, hten, sState, hz2])
          (by wram_simp [st₃, hten, sState, ho2]) hcnt3 hfitM
          (Env.fits_mono (step.le_widthAt OI W' (.cons cur ρ)) ρ hfitEnv) (hwfOpt cur' rfl)
          hfitOpt (hhp3 ▸ (Data.set_regs_self st₂ sState _).symm ▸ hcur'Rep)
          (hhp3 ▸ (Data.set_regs_self st₂ sState _).symm ▸ hvalOpt)
          (hhp3 ▸ henv2.set_slot hbelow hnext1 (by omega) _) (hWcong.trans_le hW)
          (by
            rw [hhp3, hCcong]
            fits)
      refine ⟨y, final, (ExecWithin.loop_iter hcond
          (he1.seq (he2.seq (ExecWithin.branch_neg (by simp [Cond.Holds, hresNe, hz2])
            heLoad.within))) heTail).mono (by
          rw [hCcong]
          simp only [whileCostAt, hsome, Nat.mul_add, Nat.mul_one]
          omega),
        hext2'.trans_frontier (hhp3 ▸ hextT),
        by
          rw [hCcong] at hspT
          simp only [whileCostAt, hsome, Nat.mul_add]
          omega,
        hwfFin,
        by
          simp only [whileEval, hsome]
          exact heqFin.trans hEcong,
        by
          simp only [whileWidthAt, hsome, ← hWcong]
          exact hfitFin,
        hyRep, hyVal⟩

/-- Compiled `.whileB` satisfies `CompileSpec`. -/
theorem compile_whileB (hord : LawfulMapEqFamily OI keyOrd) (hcompat : OpsMapCompatible OI keyOrd)
    {Γ : List (Ty B)} {s : Ty B} (b : Expr O Γ .nat) (init : Expr O Γ s)
    (step : Expr O (s :: Γ) (.opt s)) (hu : UsesKeyOrd keyOrd (.whileB b init step))
    (env : RegEnv Γ (totalRegs rOp rMap totalSlots)) (next : ℕ)
    (h : next + (Expr.whileB b init step).regSlots ≤ totalSlots)
    (specB : CompileSpec R M b hu.left env next (by simp only [Expr.regSlots] at h; omega))
    (specInit : CompileSpec R M init hu.right.left env (next + 1)
      (by simp only [Expr.regSlots] at h; omega))
    (specStep : CompileSpec R M step hu.right.right
      (RegEnv.cons (slotReg (next + 1) (by simp only [Expr.regSlots] at h; omega)) env)
      (next + 2) (by simp only [Expr.regSlots] at h; omega)) :
    CompileSpec R M (.whileB b init step) hu env next h := by
  intro w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep hW hSp
  have hnext : next < totalSlots := by simp only [Expr.regSlots] at h; omega
  have hnext1 : next + 1 < totalSlots := by simp only [Expr.regSlots] at h; omega
  have hT : 64 ≤ compileTimeFactor R M := le_max_left ..
  let sCount : Fin (totalRegs rOp rMap totalSlots) := slotReg next hnext
  let sState : Fin (totalRegs rOp rMap totalSlots) := slotReg (next + 1) hnext1
  let sVal := fun a => step.eval OI (.cons a ρ)
  let sCost := fun a => step.costAt OI (.cons a ρ)
  have hW0 : max (b.widthAt OI W ρ) (init.widthAt OI W ρ) ≤ w :=
    (le_whileWidthAt (fun W' a => step.le_widthAt OI W' (.cons a ρ)) _ _ _).trans hW
  have hSall : compileSpaceFactor R M * (Expr.whileB b init step).costAt OI ρ =
      compileSpaceFactor R M * (b.costAt OI ρ + init.costAt OI ρ) +
        compileSpaceFactor R M * whileCostAt sVal sCost (b.eval OI ρ) (init.eval OI ρ) +
        compileSpaceFactor R M := by
    simp only [Expr.costAt, sVal, sCost, Nat.mul_add, Nat.mul_one]
  have hSp' := hSall ▸ hSp
  obtain ⟨z, heAll, hpost⟩ := eval_two_seq_cont R M
    (Tpost := compileTimeFactor R M * whileCostAt sVal sCost (b.eval OI ρ) (init.eval OI ρ) + 4)
    hnext hbelow specB specInit
    (ram[ sState ← rRes;
          while rZero < sCount do [
            sCount ← sCount - rOne;
            ⟪compileExpr R M step hu.right.right (RegEnv.cons sState env) (next + 2)
              (by simp only [Expr.regSlots] at h; omega)⟫;
            if rRes = rZero then [ sCount ← #0 ]
            else [ sState ← *rRes ] ];
          rRes ← sState ])
    (P := fun st => CompilePost R M (.whileB b init step) w W x st ρ)
    hbdd hpos hz ho hwf hfit hrep (by omega) (by omega) (by fits)
    (fun y vn' vinit' hbddY hposY hzY hoY hextY hspY _ hwfInit heqB heqInit _ hfitInit
        hrepB _ hrepInit hvalInit hrepY => by
      dsimp only [SemEquiv] at heqB
      obtain ⟨heS, hbdd1, hy₁hp, hy₁z, hy₁o, hy₁mem, -, hy₁st, hy₁stV, hy₁env, hy₁slots⟩ :=
        save_res_slot (hbelow.mono (by omega)) hnext1 hbddY hzY hoY hrepY hrepInit hvalInit
      have hwfSpec : WellFormedVal OI keyOrd s (init.eval OI ρ) :=
        Expr.eval_wellFormed hord hcompat init hu.right.left hwf
      obtain ⟨hWcong, hCcong, hEcong⟩ :=
        whileB_congr hord hcompat step hu.right.right hwf (b.eval OI ρ)
          (max (b.widthAt OI W ρ) (init.widthAt OI W ρ)) hwfInit hwfSpec heqInit
      obtain ⟨y₂, final, heLoop, hextL, hspL, hwfFin, heqFin, hfitFin, hy₂Rep, hy₂Val⟩ :=
        whileB_loop_ind R M hord hcompat step hu.right.right env hnext hnext1
          (by simp only [Expr.regSlots] at h; omega) hbelow specStep hwf vn'
          (max (b.widthAt OI W ρ) (init.widthAt OI W ρ)) vinit' _ hbdd1 (hy₁hp ▸ hposY)
          hy₁z hy₁o ((hy₁slots next hnext (by omega)).trans hrepB.1) hrepB.2
          (Env.fits_mono ((b.le_widthAt OI W ρ).trans (le_max_left ..)) ρ hfit)
          hwfInit (Ty.fits_mono (le_max_right ..) _ _ hfitInit) hy₁st hy₁stV hy₁env
          (by
            rw [heqB, hWcong]
            exact hW)
          (by
            rw [hy₁hp, heqB, hCcong]
            fits)
      obtain ⟨heC, hy₃hp, hy₃res, hy₃mem⟩ := copy_to_res (w := w) y₂ sState
      exact ⟨_, (heS.seq (heLoop.seq heC)).mono (by
          dsimp only [sVal, sCost] at hCcong ⊢
          rw [heqB, hCcong]
          omega),
        final, hextY.trans_frontier (hy₁hp ▸ hy₁mem ▸ hy₃hp ▸ hy₃mem ▸ hextL),
        by
          dsimp only [sVal, sCost] at hSall
          rw [hy₁hp, heqB, hCcong] at hspL
          rw [hy₃hp, hSall]
          omega,
        hwfFin, SemEquiv.trans (by simpa only [heqB] using heqFin) hEcong,
        by simpa only [heqB, Expr.widthAt, hWcong] using hfitFin,
        hy₃hp ▸ hy₃mem ▸ hy₃res.symm ▸ hy₂Rep, hy₃hp ▸ hy₃mem ▸ hy₃res.symm ▸ hy₂Val⟩)
  exact ⟨z, heAll.mono (by simp only [sVal, sCost, Expr.costAt, Nat.mul_add, Nat.mul_one]; omega),
    hpost⟩

end LoopLemmas

end Cslib.Computability.CostedIR
