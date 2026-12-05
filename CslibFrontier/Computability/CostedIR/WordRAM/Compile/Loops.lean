/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.CostedIR.WordRAM.Compile.Core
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

private theorem forall₂_refl_wf {t : Ty B} :
    ∀ {l : List (t.denote S)}, (∀ a ∈ l, WellFormedVal OI keyOrd t a) →
      List.Forall₂ (fun a b => WellFormedVal OI keyOrd t a ∧ WellFormedVal OI keyOrd t b ∧
        SemEquiv OI keyOrd t a b) l l
  | [], _ => .nil
  | a :: _, hw =>
    let ha := hw a List.mem_cons_self
    .cons ⟨ha, ha, SemEquiv.refl ha⟩
      (forall₂_refl_wf fun b hb => hw b (List.mem_cons_of_mem _ hb))

private theorem forall₂_trans {α : Type} {R : α → α → Prop}
    (ht : ∀ a b c, R a b → R b c → R a c) :
    ∀ {l₁ l₂ l₃ : List α}, List.Forall₂ R l₁ l₂ → List.Forall₂ R l₂ l₃ → List.Forall₂ R l₁ l₃
  | [], [], [], .nil, .nil => .nil
  | _ :: _, _ :: _, _ :: _, .cons h₁ r₁, .cons h₂ r₂ =>
      .cons (ht _ _ _ h₁ h₂) (forall₂_trans ht r₁ r₂)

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

private theorem execWithin_skip {r w : ℕ} {x : Data r} :
    ExecWithin (B := .standard) w .skip x x 0 :=
  ⟨0, le_rfl, .skip⟩

private theorem set_regs_ne {r : ℕ} {x : Data r} {a b : Fin r} {v : ℕ} (h : a ≠ b) :
    (x.set b v).regs a = x.regs a := by
  simp [Data.set_regs, Function.update_of_ne h]

private theorem set_regs_self {r : ℕ} {x : Data r} {a : Fin r} {v : ℕ} :
    (x.set a v).regs a = v := by
  simp [Data.set_regs]

private theorem valRep_list_nil_eq_zero {w hp : ℕ} {BRep : BaseRepr S w} {mem : ℕ → ℕ}
    {t : Ty B} {ptr : ℕ} (h : ValRep BRep hp mem (.list t) [] ptr) : ptr = 0 := by
  cases h; rfl

private theorem valRep_list_cons_pos {w hp : ℕ} {BRep : BaseRepr S w} {mem : ℕ → ℕ}
    {t : Ty B} {a : t.denote S} {xs : List (t.denote S)} {ptr : ℕ}
    (h : ValRep BRep hp mem (.list t) (a :: xs) ptr) : 1 ≤ ptr := by
  cases h; assumption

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

private theorem hp_ne_slot (k : ℕ) (hk : k < totalSlots) :
    rHp (rOp := rOp) (rMap := rMap) (totalSlots := totalSlots) ≠ slotReg k hk :=
  lt_ten_ne_slot (by simp) k hk

private theorem zero_ne_slot (k : ℕ) (hk : k < totalSlots) :
    rZero (rOp := rOp) (rMap := rMap) (totalSlots := totalSlots) ≠ slotReg k hk :=
  lt_ten_ne_slot (by simp) k hk

private theorem one_ne_slot (k : ℕ) (hk : k < totalSlots) :
    rOne (rOp := rOp) (rMap := rMap) (totalSlots := totalSlots) ≠ slotReg k hk :=
  lt_ten_ne_slot (by simp) k hk

private theorem res_ne_slot (k : ℕ) (hk : k < totalSlots) :
    rRes (rOp := rOp) (rMap := rMap) (totalSlots := totalSlots) ≠ slotReg k hk :=
  lt_ten_ne_slot (by simp) k hk

private theorem tmp0_ne_slot (k : ℕ) (hk : k < totalSlots) :
    rTmp0 (rOp := rOp) (rMap := rMap) (totalSlots := totalSlots) ≠ slotReg k hk :=
  lt_ten_ne_slot (by simp) k hk

private theorem tmp1_ne_slot (k : ℕ) (hk : k < totalSlots) :
    rTmp1 (rOp := rOp) (rMap := rMap) (totalSlots := totalSlots) ≠ slotReg k hk :=
  lt_ten_ne_slot (by simp) k hk

private theorem tmp3_ne_slot (k : ℕ) (hk : k < totalSlots) :
    rTmp3 (rOp := rOp) (rMap := rMap) (totalSlots := totalSlots) ≠ slotReg k hk :=
  lt_ten_ne_slot (by simp) k hk

private theorem revCode_preserves_slot (k : ℕ) (hk : k < totalSlots) :
    (revCode (r := totalRegs rOp rMap totalSlots)
      rHp rTmp0 rTmp2 rTmp3 rTmp4 rTmp5 rZero rOne).Preserves (slotReg k hk) :=
  revCode_preserves rHp rTmp0 rTmp2 rTmp3 rTmp4 rTmp5 rZero rOne
    (lt_ten_ne_slot (by simp) k hk).symm (lt_ten_ne_slot (by simp) k hk).symm
    (lt_ten_ne_slot (by simp) k hk).symm (lt_ten_ne_slot (by simp) k hk).symm
    (lt_ten_ne_slot (by simp) k hk).symm (lt_ten_ne_slot (by simp) k hk).symm

/-! ## 1. Prefix Take (`compile_take`) and List Append (`compile_appendL`) -/

private theorem take_post {t : Ty B} {w vn' : ℕ} {vl' : List (t.denote S)}
    {next : ℕ} (hnext : next < totalSlots) (y : Data (totalRegs rOp rMap totalSlots))
    (hpos : 1 ≤ y.regs rHp) (hz : y.regs rZero = 0) (ho : y.regs rOne = 1)
    (hfitHp : Fits w (y.regs rHp + 6 * min vl'.length vn'))
    (hrepa : ValRep (BRep w) (y.regs rHp) y.mem .nat vn' (y.regs (slotReg next hnext)))
    (hrepb : ValRep (BRep w) (y.regs rHp) y.mem (.list t) vl' (y.regs rRes))
    (hvalb : ValMapValid OI keyOrd (BRep w) (y.regs rHp) y.mem (.list t) vl' (y.regs rRes)) :
    let s0 : Fin (totalRegs rOp rMap totalSlots) := slotReg next hnext
    ∃ z, ExecWithin w (ram[
          rTmp0 ← rRes; rTmp1 ← s0; rTmp2 ← #0;
          ⟪revTakeIntoCode rHp rTmp0 rTmp1 rTmp2 rTmp3 rTmp4 rTmp5 rZero rOne⟫;
          rTmp0 ← rTmp2;
          ⟪revCode rHp rTmp0 rTmp2 rTmp3 rTmp4 rTmp5 rZero rOne⟫;
          rRes ← rTmp2 ])
        y z (43 * min vl'.length vn' + 14) ∧
      PrefixFrame (y.regs rHp) (y.regs rHp) (z.regs rHp) y.mem z.mem ∧
      z.regs rHp ≤ y.regs rHp + 6 * min vl'.length vn' ∧
      ValRep (BRep w) (z.regs rHp) z.mem (.list t) (vl'.take vn') (z.regs rRes) ∧
      ValMapValid OI keyOrd (BRep w) (z.regs rHp) z.mem (.list t)
        (vl'.take vn') (z.regs rRes) := by
  intro s0
  let d := min vl'.length vn'
  set y₁ := y.set rTmp0 (y.regs rRes)
  set y₂ := y₁.set rTmp1 (y₁.regs s0)
  set y₃ := y₂.set rTmp2 0
  have hy₃hp : y₃.regs rHp = y.regs rHp :=
    (set_regs_ne (fin_ne_of_val_ne (by simp))).trans
      ((set_regs_ne (fin_ne_of_val_ne (by simp))).trans (set_regs_ne (fin_ne_of_val_ne (by simp))))
  have hy₃z : y₃.regs rZero = 0 :=
    (set_regs_ne (fin_ne_of_val_ne (by simp))).trans
      ((set_regs_ne (fin_ne_of_val_ne (by simp))).trans
        ((set_regs_ne (fin_ne_of_val_ne (by simp))).trans hz))
  have hy₃o : y₃.regs rOne = 1 :=
    (set_regs_ne (fin_ne_of_val_ne (by simp))).trans
      ((set_regs_ne (fin_ne_of_val_ne (by simp))).trans
        ((set_regs_ne (fin_ne_of_val_ne (by simp))).trans ho))
  have hy₃t0 : y₃.regs rTmp0 = y.regs rRes :=
    (set_regs_ne (fin_ne_of_val_ne (by simp))).trans
      ((set_regs_ne (fin_ne_of_val_ne (by simp))).trans set_regs_self)
  have hy₃t1 : y₃.regs rTmp1 = vn' :=
    (set_regs_ne (fin_ne_of_val_ne (by simp))).trans
      (set_regs_self.trans ((set_regs_ne (tmp0_ne_slot next hnext).symm).trans hrepa.1))
  have hy₃mem : y₃.mem = y.mem := rfl
  have hfitD : Fits w d := hrepa.2.of_le (Nat.min_le_right ..)
  obtain ⟨y₄, heTake, hy₄hp, -, hy₄z, hy₄o, hext4, hy₄acc, hy₄accV⟩ :=
    revTakeIntoCode_execWithin (BRep := BRep w)
      (P := fun hp mem => ValMapValid OI keyOrd (BRep w) hp mem t)
      (fun hext => ValMapValid.frame hext) (ys := [])
      rHp rTmp0 rTmp1 rTmp2 rTmp3 rTmp4 rTmp5 rZero rOne
      nodup_scratch9 y₃ (hy₃hp ▸ hpos) hy₃z hy₃o hy₃t1 hrepa.2
      (by rw [hy₃hp, hy₃mem, hy₃t0]; exact hrepb)
      (by rw [show y₃.regs rTmp2 = 0 from set_regs_self]; exact .nil)
      (by rw [hy₃hp, hy₃mem, hy₃t0]; exact hvalb) trivial
      (by rw [hy₃hp]; exact hfitHp.of_le (by omega)) (by simpa [d] using hfitD)
  have hy₄acc' : ValRep (BRep w) (y₄.regs rHp) y₄.mem (.list t)
      (vl'.take vn').reverse (y₄.regs rTmp2) := by simpa using hy₄acc
  have hy₄accV' : ListMapValid y₄.mem (ValMapValid OI keyOrd (BRep w) (y₄.regs rHp) y₄.mem t)
      (vl'.take vn').reverse (y₄.regs rTmp2) := by simpa using hy₄accV
  set y₅ := y₄.set rTmp0 (y₄.regs rTmp2)
  have hy₅hp4 : y₅.regs rHp = y₄.regs rHp := set_regs_ne (fin_ne_of_val_ne (by simp))
  have hy₅hp : y₅.regs rHp = y.regs rHp + 3 * d := hy₅hp4.trans (hy₄hp.trans (by rw [hy₃hp]))
  have hrevLen : (vl'.take vn').reverse.length = d := by simp [d, Nat.min_comm]
  obtain ⟨y₆, heRev, hy₆hp, -, -, hext6, hy₆acc, hy₆accV⟩ :=
    revCode_execWithin (BRep := BRep w)
      (P := fun hp mem => ValMapValid OI keyOrd (BRep w) hp mem t)
      (fun hext => ValMapValid.frame hext)
      rHp rTmp0 rTmp2 rTmp3 rTmp4 rTmp5 rZero rOne
      nodup_scratch8 y₅ (by omega)
      ((set_regs_ne (fin_ne_of_val_ne (by simp))).trans hy₄z)
      ((set_regs_ne (fin_ne_of_val_ne (by simp))).trans hy₄o)
      (by rw [hy₅hp4, show y₅.regs rTmp0 = y₄.regs rTmp2 from set_regs_self]; exact hy₄acc')
      (by rw [hy₅hp4, show y₅.regs rTmp0 = y₄.regs rTmp2 from set_regs_self]; exact hy₄accV')
      (by rw [hy₅hp, hrevLen]; exact hfitHp.of_le (by simp [d]; omega))
      (by rw [hrevLen]; exact hfitD)
  set y₇ := y₆.set rRes (y₆.regs rTmp2)
  have hy₇hp6 : y₇.regs rHp = y₆.regs rHp := set_regs_ne (fin_ne_of_val_ne (by simp))
  have hy₇hp : y₇.regs rHp = y.regs rHp + 6 * d := by
    rw [hy₇hp6, hy₆hp, hy₅hp, hrevLen]; omega
  refine ⟨y₇, (ExecWithin.copy.seq (ExecWithin.copy.seq ((ExecWithin.const (fits_zero w)).seq
      (heTake.seq (ExecWithin.copy.seq (heRev.seq ExecWithin.copy)))))).mono
      (by rw [hrevLen]; simp only [d]; omega), ?_, by omega, ?_, ?_⟩
  · have hext4' : PrefixFrame (y.regs rHp) (y.regs rHp) (y₄.regs rHp) y.mem y₄.mem := by
      rw [← hy₃hp, ← hy₃mem]; exact hext4
    have hext6' : PrefixFrame (y₄.regs rHp) (y₄.regs rHp) (y₇.regs rHp) y₄.mem y₇.mem := by
      rw [← hy₅hp4, hy₇hp6]; exact hext6
    exact hext4'.trans_frontier hext6'
  · rw [hy₇hp6, show y₇.regs rRes = y₆.regs rTmp2 from set_regs_self]
    simpa only [y₇, Data.set_mem, List.reverse_reverse] using hy₆acc
  · rw [hy₇hp6, show y₇.regs rRes = y₆.regs rTmp2 from set_regs_self]
    simpa only [y₇, Data.set_mem, ValMapValid, List.reverse_reverse] using hy₆accV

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
  have hSd : 6 * d ≤ compileSpaceFactor R M * d := Nat.mul_le_mul_right d hS
  have hTd : 43 * d ≤ compileTimeFactor R M * d := Nat.mul_le_mul_right d (by omega)
  obtain ⟨z, he, ⟨v', hext, hsp, hwfv, heqv, hfitv, hrepv, hvalv⟩⟩ :=
    eval_two_seq_cont R M (Tpost := 43 * d + 14) hnext hbelow specN specL
      (ram[ rTmp0 ← rRes; rTmp1 ← s0; rTmp2 ← #0;
            ⟪revTakeIntoCode rHp rTmp0 rTmp1 rTmp2 rTmp3 rTmp4 rTmp5 rZero rOne⟫;
            rTmp0 ← rTmp2;
            ⟪revCode rHp rTmp0 rTmp2 rTmp3 rTmp4 rTmp5 rZero rOne⟫;
            rRes ← rTmp2 ])
      (P := fun z => ∃ v',
        PrefixFrame (x.regs rHp) (x.regs rHp) (z.regs rHp) x.mem z.mem ∧
        z.regs rHp ≤ x.regs rHp + compileSpaceFactor R M * (Expr.take n l).costAt OI ρ ∧
        WellFormedVal OI keyOrd (.list t) v' ∧
        SemEquiv OI keyOrd (.list t) v' ((Expr.take n l).eval OI ρ) ∧
        (Ty.list t).Fits S ((Expr.take n l).widthAt OI W ρ) v' ∧
        ValRep (BRep w) (z.regs rHp) z.mem (.list t) v' (z.regs rRes) ∧
        ValMapValid OI keyOrd (BRep w) (z.regs rHp) z.mem (.list t) v' (z.regs rRes))
      hbdd hpos hz ho hwf hfit hrep
      (by simp only [Expr.widthAt] at hW; omega) (by simp only [Expr.widthAt] at hW; omega)
      (hSp.of_le (by simp only [hcost, Nat.mul_add]; omega))
      (fun y vn' vl' _ hposy hzy hoy hexty hspy _ hwfl heqn heql _ hfitl hrepn _ hrepl hvall _ => by
        dsimp only [SemEquiv] at heqn
        have hdEq : min vl'.length vn' = d := by
          rw [heql.length_eq, heqn, Nat.min_comm]
        have hfitHp : Fits w (y.regs rHp + 6 * min vl'.length vn') :=
          hSp.of_le (by rw [hdEq, hcost]; simp only [Nat.mul_add, Nat.mul_one] at hspy ⊢; linarith)
        obtain ⟨z, heP, hextP, hspP, hrepP, hvalP⟩ :=
          take_post hnext y hposy hzy hoy hfitHp hrepn hrepl hvall
        refine ⟨z, by rw [← hdEq]; exact heP, vl'.take vn', hexty.trans_frontier hextP, ?_,
          fun a ha => hwfl a (List.mem_of_mem_take ha), ?_,
          Ty.fits_mono (by simp only [Expr.widthAt]; exact le_max_right ..) _ _
            (Ty.fits_of_sublist (List.take_sublist _ _) hfitl), hrepP, hvalP⟩
        · rw [hdEq] at hspP; rw [hcost]; simp only [Nat.mul_add, Nat.mul_one] at hspy ⊢; linarith
        · simp only [Expr.eval, ← heqn]; exact List.forall₂_take _ heql)
  exact ⟨z, v', he.mono (by rw [hcost]; simp only [Nat.mul_add, Nat.mul_one]; linarith),
    hext, hsp, hwfv, heqv, hfitv, hrepv, hvalv⟩

private theorem appendL_post {t : Ty B} {w : ℕ} {va' vb' : List (t.denote S)}
    {next : ℕ} (hnext : next < totalSlots) (hnext1 : next + 1 < totalSlots)
    (y : Data (totalRegs rOp rMap totalSlots))
    (hpos : 1 ≤ y.regs rHp) (hz : y.regs rZero = 0) (ho : y.regs rOne = 1)
    (hfitSum : Fits w (va'.length + vb'.length))
    (hfitHp : Fits w (y.regs rHp + 6 * va'.length))
    (hrepa : ValRep (BRep w) (y.regs rHp) y.mem (.list t) va' (y.regs (slotReg next hnext)))
    (hvala : ValMapValid OI keyOrd (BRep w) (y.regs rHp) y.mem (.list t) va'
      (y.regs (slotReg next hnext)))
    (hrepb : ValRep (BRep w) (y.regs rHp) y.mem (.list t) vb' (y.regs rRes))
    (hvalb : ValMapValid OI keyOrd (BRep w) (y.regs rHp) y.mem (.list t) vb' (y.regs rRes)) :
    let s0 : Fin (totalRegs rOp rMap totalSlots) := slotReg next hnext
    let s1 : Fin (totalRegs rOp rMap totalSlots) := slotReg (next + 1) hnext1
    ∃ z, ExecWithin w (ram[
          s1 ← rRes;
          rTmp0 ← s0;
          ⟪revCode rHp rTmp0 rTmp2 rTmp3 rTmp4 rTmp5 rZero rOne⟫;
          rTmp0 ← rTmp2;
          ⟪listLen rTmp1 s0 rTmp3 rZero⟫;
          rTmp2 ← s1;
          ⟪revTakeIntoCode rHp rTmp0 rTmp1 rTmp2 rTmp3 rTmp4 rTmp5 rZero rOne⟫;
          rRes ← rTmp2 ])
        y z (43 * va'.length + 19) ∧
      PrefixFrame (y.regs rHp) (y.regs rHp) (z.regs rHp) y.mem z.mem ∧
      z.regs rHp ≤ y.regs rHp + 6 * va'.length ∧
      ValRep (BRep w) (z.regs rHp) z.mem (.list t) (va' ++ vb') (z.regs rRes) ∧
      ValMapValid OI keyOrd (BRep w) (z.regs rHp) z.mem (.list t)
        (va' ++ vb') (z.regs rRes) := by
  intro s0 s1
  have hfitA : Fits w va'.length := hfitSum.of_le (by omega)
  set y₁ := y.set s1 (y.regs rRes)
  set y₂ := y₁.set rTmp0 (y₁.regs s0)
  have hy₂hp : y₂.regs rHp = y.regs rHp :=
    (set_regs_ne (fin_ne_of_val_ne (by simp))).trans (set_regs_ne (hp_ne_slot _ hnext1))
  have hy₂z : y₂.regs rZero = 0 :=
    (set_regs_ne (fin_ne_of_val_ne (by simp))).trans
      ((set_regs_ne (zero_ne_slot _ hnext1)).trans hz)
  have hy₂o : y₂.regs rOne = 1 :=
    (set_regs_ne (fin_ne_of_val_ne (by simp))).trans
      ((set_regs_ne (one_ne_slot _ hnext1)).trans ho)
  have hy₂s0 : y₂.regs s0 = y.regs s0 :=
    (set_regs_ne (tmp0_ne_slot next hnext).symm).trans
      (set_regs_ne (slotReg_ne_of_ne hnext hnext1 (by omega)))
  have hy₂s1 : y₂.regs s1 = y.regs rRes :=
    (set_regs_ne (tmp0_ne_slot _ hnext1).symm).trans set_regs_self
  have hy₂t0 : y₂.regs rTmp0 = y.regs s0 :=
    set_regs_self.trans (set_regs_ne (slotReg_ne_of_ne hnext hnext1 (by omega)))
  have hy₂mem : y₂.mem = y.mem := rfl
  obtain ⟨y₃, heRev, hy₃hp, hy₃z, hy₃o, hext3, hy₃acc, hy₃accV⟩ :=
    revCode_execWithin (BRep := BRep w)
      (P := fun hp mem => ValMapValid OI keyOrd (BRep w) hp mem t)
      (fun hext => ValMapValid.frame hext)
      rHp rTmp0 rTmp2 rTmp3 rTmp4 rTmp5 rZero rOne
      nodup_scratch8 y₂ (hy₂hp ▸ hpos) hy₂z hy₂o
      (by rw [hy₂hp, hy₂mem, hy₂t0]; exact hrepa)
      (by rw [hy₂hp, hy₂mem, hy₂t0]; exact hvala)
      (by rw [hy₂hp]; exact hfitHp.of_le (by omega)) hfitA
  have hext3' : PrefixFrame (y.regs rHp) (y.regs rHp) (y₃.regs rHp) y.mem y₃.mem := by
    rw [← hy₂hp, ← hy₂mem]; exact hext3
  have hy₃s0 : y₃.regs s0 = y.regs s0 :=
    (heRev.regs_eq (revCode_preserves_slot next hnext)).trans hy₂s0
  have hy₃s1 : y₃.regs s1 = y.regs rRes :=
    (heRev.regs_eq (revCode_preserves_slot (next + 1) hnext1)).trans hy₂s1
  set y₄ := y₃.set rTmp0 (y₃.regs rTmp2)
  have hy₄hp3 : y₄.regs rHp = y₃.regs rHp := set_regs_ne (fin_ne_of_val_ne (by simp))
  have hy₄z : y₄.regs rZero = 0 := (set_regs_ne (fin_ne_of_val_ne (by simp))).trans hy₃z
  have hy₄o : y₄.regs rOne = 1 := (set_regs_ne (fin_ne_of_val_ne (by simp))).trans hy₃o
  have hy₄s0 : y₄.regs s0 = y.regs s0 :=
    (set_regs_ne (tmp0_ne_slot next hnext).symm).trans hy₃s0
  have hy₄s1 : y₄.regs s1 = y.regs rRes :=
    (set_regs_ne (tmp0_ne_slot _ hnext1).symm).trans hy₃s1
  obtain ⟨y₅, heLen, hy₅len, hy₅mem, hy₅regs⟩ :=
    ValRep.listLen_execWithin (BRep := BRep w) (hp := y₄.regs rHp) rTmp1 s0 rTmp3 rZero y₄
      (tmp3_ne_slot next hnext).symm hy₄z
      (hfitHp.of_le (by rw [hy₄hp3, hy₃hp, hy₂hp]; omega))
      (by rw [hy₄hp3, hy₄s0]; exact ValRep.frame hext3' hrepa)
  set y₆ := y₅.set rTmp2 (y₅.regs s1)
  have hy₆hp3 : y₆.regs rHp = y₃.regs rHp :=
    (set_regs_ne (fin_ne_of_val_ne (by simp))).trans
      ((hy₅regs rHp (fin_ne_of_val_ne (by simp)) (fin_ne_of_val_ne (by simp))).trans hy₄hp3)
  have hy₆hp : y₆.regs rHp = y.regs rHp + 3 * va'.length :=
    hy₆hp3.trans (hy₃hp.trans (by rw [hy₂hp]))
  have hy₆mem : y₆.mem = y₃.mem := hy₅mem
  have hy₆z : y₆.regs rZero = 0 :=
    (set_regs_ne (fin_ne_of_val_ne (by simp))).trans
      ((hy₅regs rZero (fin_ne_of_val_ne (by simp)) (fin_ne_of_val_ne (by simp))).trans hy₄z)
  have hy₆o : y₆.regs rOne = 1 :=
    (set_regs_ne (fin_ne_of_val_ne (by simp))).trans
      ((hy₅regs rOne (fin_ne_of_val_ne (by simp)) (fin_ne_of_val_ne (by simp))).trans hy₄o)
  have hy₆t0 : y₆.regs rTmp0 = y₃.regs rTmp2 :=
    (set_regs_ne (fin_ne_of_val_ne (by simp))).trans
      ((hy₅regs rTmp0 (fin_ne_of_val_ne (by simp)) (fin_ne_of_val_ne (by simp))).trans
        set_regs_self)
  have hy₆t1 : y₆.regs rTmp1 = va'.length :=
    (set_regs_ne (fin_ne_of_val_ne (by simp))).trans hy₅len
  have hy₆t2 : y₆.regs rTmp2 = y.regs rRes :=
    set_regs_self.trans
      ((hy₅regs s1 (tmp1_ne_slot _ hnext1).symm (tmp3_ne_slot _ hnext1).symm).trans hy₄s1)
  obtain ⟨y₇, heTake, hy₇hp, -, -, -, hext7, hy₇acc, hy₇accV⟩ :=
    revTakeIntoCode_execWithin (BRep := BRep w)
      (P := fun hp mem => ValMapValid OI keyOrd (BRep w) hp mem t)
      (fun hext => ValMapValid.frame hext) (ys := vb')
      rHp rTmp0 rTmp1 rTmp2 rTmp3 rTmp4 rTmp5 rZero rOne
      nodup_scratch9 y₆ (by omega) hy₆z hy₆o hy₆t1 hfitA
      (by rw [hy₆hp3, hy₆mem, hy₆t0]; exact hy₃acc)
      (by rw [hy₆hp3, hy₆mem, hy₆t2]; exact ValRep.frame hext3' hrepb)
      (by rw [hy₆hp3, hy₆mem, hy₆t0]; exact hy₃accV)
      (by rw [hy₆hp3, hy₆mem, hy₆t2]; exact ValMapValid.frame hext3' hrepb hvalb)
      (by rw [hy₆hp]; exact hfitHp.of_le (by simp only [List.length_reverse, min_self]; omega))
      (by simpa [List.length_reverse, Nat.add_comm] using hfitSum)
  set y₈ := y₇.set rRes (y₇.regs rTmp2)
  have hy₈hp7 : y₈.regs rHp = y₇.regs rHp := set_regs_ne (fin_ne_of_val_ne (by simp))
  have hy₈hp : y₈.regs rHp = y.regs rHp + 6 * va'.length := by
    rw [hy₈hp7, hy₇hp, hy₆hp]; simp only [List.length_reverse, min_self]; omega
  have hrevEq : (va'.reverse.take va'.length).reverse ++ vb' = va' ++ vb' := by
    rw [List.take_of_length_le (by simp), List.reverse_reverse]
  refine ⟨y₈, (ExecWithin.copy.seq (ExecWithin.copy.seq (heRev.seq (ExecWithin.copy.seq
      (heLen.seq (ExecWithin.copy.seq (heTake.seq ExecWithin.copy))))))).mono
      (by simp only [List.length_reverse, min_self]; omega), ?_, by omega, ?_, ?_⟩
  · have hext7' : PrefixFrame (y₃.regs rHp) (y₃.regs rHp) (y₈.regs rHp) y₃.mem y₈.mem := by
      rw [← hy₆hp3, ← hy₆mem, hy₈hp7]; exact hext7
    exact hext3'.trans_frontier hext7'
  · rw [← hrevEq, hy₈hp7, show y₈.regs rRes = y₇.regs rTmp2 from set_regs_self]; exact hy₇acc
  · rw [← hrevEq, hy₈hp7, show y₈.regs rRes = y₇.regs rTmp2 from set_regs_self]; exact hy₇accV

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
  have hnext1 : next + 1 < totalSlots := by simp only [Expr.regSlots] at h; omega
  have hS : 6 ≤ compileSpaceFactor R M := le_max_left ..
  have hT : 64 ≤ compileTimeFactor R M := le_max_left ..
  let s0 : Fin (totalRegs rOp rMap totalSlots) := slotReg next hnext
  let s1 : Fin (totalRegs rOp rMap totalSlots) := slotReg (next + 1) hnext1
  obtain ⟨z, he, ⟨v', hext, hsp, hwfv, heqv, hfitv, hrepv, hvalv⟩⟩ :=
    eval_two_seq_cont R M (Tpost := 43 * (a.eval OI ρ).length + 19) hnext hbelow specA specB
      (ram[ s1 ← rRes;
            rTmp0 ← s0;
            ⟪revCode rHp rTmp0 rTmp2 rTmp3 rTmp4 rTmp5 rZero rOne⟫;
            rTmp0 ← rTmp2;
            ⟪listLen rTmp1 s0 rTmp3 rZero⟫;
            rTmp2 ← s1;
            ⟪revTakeIntoCode rHp rTmp0 rTmp1 rTmp2 rTmp3 rTmp4 rTmp5 rZero rOne⟫;
            rRes ← rTmp2 ])
      (P := fun z => ∃ v',
        PrefixFrame (x.regs rHp) (x.regs rHp) (z.regs rHp) x.mem z.mem ∧
        z.regs rHp ≤ x.regs rHp + compileSpaceFactor R M * (Expr.appendL a b).costAt OI ρ ∧
        WellFormedVal OI keyOrd (.list t) v' ∧
        SemEquiv OI keyOrd (.list t) v' ((Expr.appendL a b).eval OI ρ) ∧
        (Ty.list t).Fits S ((Expr.appendL a b).widthAt OI W ρ) v' ∧
        ValRep (BRep w) (z.regs rHp) z.mem (.list t) v' (z.regs rRes) ∧
        ValMapValid OI keyOrd (BRep w) (z.regs rHp) z.mem (.list t) v' (z.regs rRes))
      hbdd hpos hz ho hwf hfit hrep
      (by simp only [Expr.widthAt] at hW; omega) (by simp only [Expr.widthAt] at hW; omega)
      (hSp.of_le (by simp only [Expr.costAt, Nat.mul_add]; omega))
      (fun y va' vb' _ hposy hzy hoy hexty hspy hwfa hwfb heqa heqb hfita hfitb hrepa hvala
          hrepb hvalb _ => by
        have hlenA : va'.length = (a.eval OI ρ).length := heqa.length_eq
        have hlenB : vb'.length = (b.eval OI ρ).length := heqb.length_eq
        have hfitSum : Fits w (va'.length + vb'.length) :=
          fits_of_bitLength_le (by
            rw [hlenA, hlenB]; simp only [Expr.widthAt] at hW; omega)
        have hfitHp : Fits w (y.regs rHp + 6 * va'.length) :=
          hSp.of_le (by rw [hlenA]; simp only [Expr.costAt, Nat.mul_add] at hspy ⊢; nlinarith)
        obtain ⟨z, heP, hextP, hspP, hrepP, hvalP⟩ :=
          appendL_post hnext hnext1 y hposy hzy hoy hfitSum hfitHp hrepa hvala hrepb hvalb
        have hfitApp : (Ty.list t).Fits S ((Expr.appendL a b).widthAt OI W ρ) (va' ++ vb') := by
          simpa only [Expr.widthAt, hlenA, hlenB] using Ty.fits_append hfita hfitb
        refine ⟨z, by rw [← hlenA]; exact heP, va' ++ vb', hexty.trans_frontier hextP, ?_,
          fun e he' => (List.mem_append.1 he').elim (hwfa e) (hwfb e),
          List.rel_append heqa heqb, hfitApp, hrepP, hvalP⟩
        rw [hlenA] at hspP; simp only [Expr.costAt, Nat.mul_add] at hspy ⊢; nlinarith)
  exact ⟨z, v', he.mono (by simp only [Expr.costAt, Nat.mul_add]; nlinarith),
    hext, hsp, hwfv, heqv, hfitv, hrepv, hvalv⟩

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
  have hhp : x₂.regs rHp = x₁.regs rHp :=
    (set_regs_ne hdstHp).trans (set_regs_ne (hp_ne_slot _ hnext))
  have hz : x₂.regs rZero = 0 :=
    (set_regs_ne hdstZ).trans ((set_regs_ne (zero_ne_slot _ hnext)).trans hz1)
  have ho : x₂.regs rOne = 1 :=
    (set_regs_ne hdstO).trans ((set_regs_ne (one_ne_slot _ hnext)).trans ho1)
  have hcur : x₂.regs (slotReg next hnext) = x₁.regs rRes :=
    (set_regs_ne hdstCur).trans set_regs_self
  obtain ⟨z, heP, hPz⟩ := hpost x₂ ((hbdd1.set (hbdd1.1 rRes)).set (fits_zero w))
    hhp hz ho rfl set_regs_self (by rw [hhp, hcur]; exact hrepl)
    (by rw [hhp, hcur]; exact hvall)
    (hrep1.frame_regs hbelow (hhp ▸ PrefixFrame.refl le_rfl) fun k hk hlt =>
      (set_regs_ne (hdstEnv k hk hlt)).trans (set_regs_ne (slotReg_ne_of_ne hk hnext (by omega))))
  exact ⟨z, (ExecWithin.copy.seq ((ExecWithin.const (fits_zero w)).seq heP)).mono (by omega), hPz⟩

private theorem pop_head_tail_cont {t : Ty B} {w Tpost : ℕ} {next elemIdx : ℕ}
    (hnext : next < totalSlots) (helem : elemIdx < totalSlots) (hne : next ≠ elemIdx)
    {st : Data (totalRegs rOp rMap totalSlots)} {a : t.denote S} {xs'' : List (t.denote S)}
    (post : Code .standard (totalRegs rOp rMap totalSlots))
    {P : Data (totalRegs rOp rMap totalSlots) → Prop}
    (hbdd : st.Bounded w) (hz : st.regs rZero = 0) (ho : st.regs rOne = 1)
    (hfitHp : Fits w (st.regs rHp))
    (hcur : ValRep (BRep w) (st.regs rHp) st.mem (.list t) (a :: xs'')
      (st.regs (slotReg next hnext)))
    (hcurVal : ValMapValid OI keyOrd (BRep w) (st.regs rHp) st.mem (.list t) (a :: xs'')
      (st.regs (slotReg next hnext)))
    (hpost : ∀ st₂ : Data _,
      st₂.Bounded w → st₂.regs rHp = st.regs rHp → st₂.regs rZero = 0 → st₂.regs rOne = 1 →
      st₂.mem = st.mem →
      ValRep (BRep w) (st₂.regs rHp) st₂.mem t a (st₂.regs (slotReg elemIdx helem)) →
      ValMapValid OI keyOrd (BRep w) (st₂.regs rHp) st₂.mem t a
        (st₂.regs (slotReg elemIdx helem)) →
      ValRep (BRep w) (st₂.regs rHp) st₂.mem (.list t) xs'' (st₂.regs (slotReg next hnext)) →
      ValMapValid OI keyOrd (BRep w) (st₂.regs rHp) st₂.mem (.list t) xs''
        (st₂.regs (slotReg next hnext)) →
      (∀ (k : ℕ) (hk : k < totalSlots), k ≠ next → k ≠ elemIdx →
        st₂.regs (slotReg k hk) = st.regs (slotReg k hk)) →
      ∃ z, ExecWithin w post st₂ z Tpost ∧ P z) :
    let sCur := slotReg next hnext
    let sElem := slotReg elemIdx helem
    ∃ z, ExecWithin w (ram[ sElem ← *sCur; ⟪readAt rTmp0 sCur sCur rOne⟫; ⟪post⟫ ])
      st z (3 + Tpost) ∧ P z := by
  dsimp only
  have hcurEl : slotReg (rOp := rOp) (rMap := rMap) next hnext ≠ slotReg elemIdx helem :=
    slotReg_ne_of_ne hnext helem hne
  obtain ⟨he1, haRep⟩ := ValRep.load_head (BRep := BRep w) (slotReg elemIdx helem)
    (slotReg next hnext) st hcur
  have htlInfo : st.regs (slotReg next hnext) + 1 ≤ st.regs rHp ∧
      ValRep (BRep w) (st.regs rHp) st.mem (.list t) xs''
        (st.mem (st.regs (slotReg next hnext) + 1)) :=
    match hcur with
    | .cons (tlPtr := tlPtr) _ hb _ _ hcell _ htl => by
      have h1 : st.mem (st.regs (slotReg next hnext) + 1) = tlPtr := by
        simpa [Block.Realizes, Block.read] using hcell 1
      exact ⟨by omega, h1 ▸ htl⟩
  set st₁ := st.set (slotReg elemIdx helem) (st.mem (st.regs (slotReg next hnext)))
  have hst₁hp : st₁.regs rHp = st.regs rHp := set_regs_ne (hp_ne_slot _ helem)
  have hst₁z : st₁.regs rZero = 0 := (set_regs_ne (zero_ne_slot _ helem)).trans hz
  have hst₁o : st₁.regs rOne = 1 := (set_regs_ne (one_ne_slot _ helem)).trans ho
  have hst₁cur : st₁.regs (slotReg next hnext) = st.regs (slotReg next hnext) := set_regs_ne hcurEl
  obtain ⟨st₂, he2, hst₂mem, hst₂cur, hst₂regs⟩ := ValMapValid.load_offset1 (slotReg next hnext)
    (slotReg next hnext) rTmp0 rOne st₁ hst₁o (hfitHp.of_le (by rw [hst₁cur]; omega))
  have hst₂cur' : st₂.regs (slotReg next hnext) = st.mem (st.regs (slotReg next hnext) + 1) := by
    simpa [st₁, hst₁cur] using hst₂cur
  have hst₂hp : st₂.regs rHp = st.regs rHp :=
    (hst₂regs rHp (hp_ne_slot _ hnext) (fin_ne_of_val_ne (by simp))).trans hst₁hp
  have hst₂z : st₂.regs rZero = 0 :=
    (hst₂regs rZero (zero_ne_slot _ hnext) (fin_ne_of_val_ne (by simp))).trans hst₁z
  have hst₂o : st₂.regs rOne = 1 :=
    (hst₂regs rOne (one_ne_slot _ hnext) (fin_ne_of_val_ne (by simp))).trans hst₁o
  have hst₂el : st₂.regs (slotReg elemIdx helem) = st.mem (st.regs (slotReg next hnext)) :=
    (hst₂regs _ hcurEl.symm (tmp0_ne_slot _ helem).symm).trans set_regs_self
  have hst₂mem' : st₂.mem = st.mem := hst₂mem
  obtain ⟨z, heP, hPz⟩ := hpost st₂ (he2.within.bounded (he1.within.bounded hbdd))
    hst₂hp hst₂z hst₂o hst₂mem'
    (by rw [hst₂hp, hst₂mem', hst₂el]; exact haRep)
    (by rw [hst₂hp, hst₂mem', hst₂el]; exact hcurVal.1)
    (by rw [hst₂hp, hst₂mem', hst₂cur']; exact htlInfo.2)
    (by rw [hst₂hp, hst₂mem', hst₂cur']; exact hcurVal.2)
    fun k hk h1 h2 =>
      (hst₂regs _ (slotReg_ne_of_ne hk hnext h1) (tmp0_ne_slot k hk).symm).trans
        (set_regs_ne (slotReg_ne_of_ne hk helem h2))
  exact ⟨z, (he1.within.seq (he2.within.seq heP)).mono (by omega), hPz⟩

private theorem pop_and_eval_cont {Γ : List (Ty B)} {t u : Ty B}
    {body : Expr O (t :: Γ) u} {hub : UsesKeyOrd keyOrd body}
    {env : RegEnv Γ (totalRegs rOp rMap totalSlots)} {next elemIdx nextBody : ℕ}
    (hnext : next < totalSlots) (helem : elemIdx < totalSlots)
    (hlt1 : next < elemIdx) (hlt2 : elemIdx < nextBody)
    {hBody : nextBody + body.regSlots ≤ totalSlots}
    (hbelow : env.Below next)
    (specBody : CompileSpec R M body hub (RegEnv.cons (slotReg elemIdx helem) env) nextBody hBody)
    {w W' Tpost : ℕ} {st : Data (totalRegs rOp rMap totalSlots)} {ρ : Env S Γ}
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
  let sElem := slotReg (rOp := rOp) (rMap := rMap) elemIdx helem
  obtain ⟨z, he, hPz⟩ := pop_head_tail_cont hnext helem (by omega)
    (Tpost := compileTimeFactor R M * body.costAt OI (.cons a ρ) + Tpost)
    (ram[ ⟪compileExpr R M body hub (RegEnv.cons sElem env) nextBody hBody⟫; ⟪post⟫ ])
    (P := P) hbdd hz ho (hSp.of_le (Nat.le_add_right ..)) hcur hcurVal
    (fun st₂ hbdd2 hst₂hp hst₂z hst₂o hst₂mem haRep haVal htlRep htlVal hst₂slots => by
      have hbelowB : (RegEnv.cons (t := t) sElem env).Below nextBody := by
        intro _ v
        cases v with
        | zero => exact ⟨elemIdx, helem, hlt2, rfl⟩
        | succ v =>
          obtain ⟨k, hk, hlt, heq⟩ := hbelow v
          exact ⟨k, hk, by omega, heq⟩
      have hrep₂ : EnvRep OI keyOrd (BRep w) (st₂.regs rHp) st₂.mem
          (RegEnv.cons sElem env) st₂.regs (.cons a ρ) :=
        EnvRep.cons haRep haVal
          (hrepEnv.frame_regs hbelow
            (by rw [hst₂hp, hst₂mem]; exact PrefixFrame.refl le_rfl)
            fun k hk hlt => hst₂slots k hk (by omega) (by omega))
      obtain ⟨st₄, v', he4, hext4, hsp4, hwfv, heqv, hfitv, hrepv, hvalv⟩ :=
        specBody w W' st₂ (.cons a ρ) hbelowB hbdd2 (by omega) hst₂z hst₂o
          ⟨hawf, hwf⟩ ⟨hafit, hfit⟩ hrep₂ hW (hst₂hp ▸ hSp)
      obtain ⟨hbdd4, hz4, ho4, hrep4, hslots4⟩ :=
        compileExpr_post R M hbelowB hbdd2 hst₂z hst₂o he4 hext4 hrep₂
      have hext4' : PrefixFrame (st.regs rHp) (st.regs rHp) (st₄.regs rHp) st.mem st₄.mem := by
        rw [← hst₂hp, ← hst₂mem]; exact hext4
      obtain ⟨z, heP, hPz⟩ := hpost st₄ v' hbdd4 (by have := hext4'.le; omega) hz4 ho4 hext4'
        (by omega)
        (by
          rw [hslots4 next hnext (by omega)]
          exact ValRep.frame hext4' (by rw [← hst₂hp, ← hst₂mem]; exact htlRep))
        (by
          rw [hslots4 next hnext (by omega)]
          exact ValMapValid.frame hext4' (by rw [← hst₂hp, ← hst₂mem]; exact htlRep)
            (by rw [← hst₂hp, ← hst₂mem]; exact htlVal))
        (hrep4 .zero).1 (hrep4 .zero).2 (fun v => hrep4 (.succ v)) hwfv heqv hfitv hrepv hvalv
        (fun k hk hlt h1 h2 => (hslots4 k hk hlt).trans (hst₂slots k hk h1 h2))
      exact ⟨z, he4.seq heP, hPz⟩)
  exact ⟨z, he.mono (by omega), hPz⟩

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
      findWidthAt (fun a => p.eval OI (.cons a ρ))
        (fun W' a => p.widthAt OI W' (.cons a ρ)) Wl xs ≤ w →
      Fits w (st.regs rHp + compileSpaceFactor R M *
        findCostAt (fun a => p.eval OI (.cons a ρ)) (fun a => p.costAt OI (.cons a ρ)) xs) →
      ∃ y, ExecWithin w loopCode st y (compileTimeFactor R M *
          findCostAt (fun a => p.eval OI (.cons a ρ)) (fun a => p.costAt OI (.cons a ρ)) xs + 2) ∧
        PrefixFrame (st.regs rHp) (st.regs rHp) (y.regs rHp) st.mem y.mem ∧
        y.regs rHp ≤ st.regs rHp + compileSpaceFactor R M *
          findCostAt (fun a => p.eval OI (.cons a ρ)) (fun a => p.costAt OI (.cons a ρ)) xs ∧
        ValRep (BRep w) (y.regs rHp) y.mem retTy
          ((xs.find? fun a => p.eval OI (.cons a ρ)).elim retMiss retHit) (y.regs rRes) ∧
        ValMapValid OI keyOrd (BRep w) (y.regs rHp) y.mem retTy
          ((xs.find? fun a => p.eval OI (.cons a ρ)).elim retMiss retHit) (y.regs rRes) := by
  intro sCur sElem loopCode xs
  have hT : 64 ≤ compileTimeFactor R M := le_max_left ..
  induction xs with
  | nil =>
    intro st _ _ hz _ hres0 hcur _ _ _ _ _
    have hcur0 : st.regs sCur = 0 := valRep_list_nil_eq_zero hcur
    exact ⟨st, ExecWithin.loop_exit (by simp [Cond.Holds, hz, hcur0]), PrefixFrame.refl le_rfl,
      le_rfl, by rw [hres0]; exact hMissRep _ _, by rw [hres0]; exact hMissVal _ _⟩
  | cons a xs' ih =>
    intro st hbdd hpos hz ho _ hcur hcurVal hrepEnv hxs hW hSp
    have hcurPos : 1 ≤ st.regs sCur := valRep_list_cons_pos hcur
    have hcond : (Cond.lt rZero sCur).Holds st := by simp [Cond.Holds, hz]; omega
    have haP := hxs a List.mem_cons_self
    have hWp : p.widthAt OI Wl (.cons a ρ) ≤ w := by
      simp only [findWidthAt] at hW; split at hW <;> omega
    have hSpP : Fits w (st.regs rHp + compileSpaceFactor R M * p.costAt OI (.cons a ρ)) :=
      hSp.of_le (by simp only [findCostAt, Nat.mul_add]; omega)
    let costAll := findCostAt (fun x => p.eval OI (.cons x ρ))
      (fun x => p.costAt OI (.cons x ρ)) (a :: xs')
    obtain ⟨st', heBody, z, heTail, hextZ, hspZ, hrepZ, hvalZ⟩ :=
      pop_and_eval_cont R M hnext hnext1 (by omega) (by omega) hbelow specP (W' := Wl)
        (Tpost := 8) (ram[ if rRes = rZero then [ ⟪.skip⟫ ] else [ ⟪hitCode⟫ ] ])
        (P := fun st' => ∃ y,
          ExecWithin w loopCode st' y (compileTimeFactor R M *
            (if p.eval OI (.cons a ρ) then 0
             else findCostAt (fun x => p.eval OI (.cons x ρ))
               (fun x => p.costAt OI (.cons x ρ)) xs') + 2) ∧
          PrefixFrame (st.regs rHp) (st.regs rHp) (y.regs rHp) st.mem y.mem ∧
          y.regs rHp ≤ st.regs rHp + compileSpaceFactor R M * costAll ∧
          ValRep (BRep w) (y.regs rHp) y.mem retTy
            (((a :: xs').find? fun x => p.eval OI (.cons x ρ)).elim retMiss retHit) (y.regs rRes) ∧
          ValMapValid OI keyOrd (BRep w) (y.regs rHp) y.mem retTy
            (((a :: xs').find? fun x => p.eval OI (.cons x ρ)).elim retMiss retHit) (y.regs rRes))
        hbdd hpos hz ho hwf hfit haP.1 haP.2 hrepEnv hcur hcurVal hWp hSpP
        (fun st₄ b' hbdd4 hpos4 hz4 ho4 hext4 hsp4 hcur4 hcurVal4 ha4 haVal4 henv4 _ heqb
            _ hrepb _ _ => by
          dsimp only [SemEquiv] at heqb
          cases b' with
          | false =>
            have hres0 : st₄.regs rRes = 0 := hrepb
            have hpa : p.eval OI (.cons a ρ) = false := heqb.symm
            have hW' : findWidthAt (fun x => p.eval OI (.cons x ρ))
                (fun W' x => p.widthAt OI W' (.cons x ρ)) Wl xs' ≤ w := by
              simp only [findWidthAt, hpa, Bool.false_eq_true, ↓reduceIte] at hW; omega
            have hSp' : Fits w (st₄.regs rHp + compileSpaceFactor R M *
                findCostAt (fun x => p.eval OI (.cons x ρ))
                  (fun x => p.costAt OI (.cons x ρ)) xs') :=
              hSp.of_le (by
                simp only [findCostAt, hpa, Bool.false_eq_true, ↓reduceIte, Nat.mul_add]; omega)
            obtain ⟨y, heLoop, hextL, hspL, hrepL, hvalL⟩ := ih st₄ hbdd4 hpos4 hz4 ho4 hres0
              hcur4 hcurVal4 henv4 (fun b hb => hxs b (List.mem_cons_of_mem _ hb)) hW' hSp'
            refine ⟨st₄,
              (ExecWithin.branch_pos (by simp [Cond.Holds, hres0, hz4]) execWithin_skip).mono
                (by omega),
              y, by simp only [hpa, Bool.false_eq_true, ↓reduceIte]; exact heLoop,
              hext4.trans_frontier hextL, ?_,
              by simpa only [List.find?_cons, hpa] using hrepL,
              by simpa only [List.find?_cons, hpa] using hvalL⟩
            simp only [costAll, findCostAt, hpa, Bool.false_eq_true, ↓reduceIte, Nat.mul_add]
            omega
          | true =>
            have hres1 : st₄.regs rRes = 1 := hrepb
            have hpa : p.eval OI (.cons a ρ) = true := heqb.symm
            have hfitHit : Fits w (st₄.regs rHp + hitSp) :=
              hSp.of_le (by
                simp only [findCostAt, hpa, ↓reduceIte, Nat.add_zero, Nat.mul_add, Nat.mul_one]
                omega)
            obtain ⟨st₆, heHit, hhp6, hz6, hcur6, hext6, hrep6, hval6⟩ :=
              hHitExec st₄ a hbdd4 hpos4 hz4 ho4 hres1 hfitHit ha4 haVal4
            refine ⟨st₆, ExecWithin.branch_neg (by simp [Cond.Holds, hres1, hz4]) heHit,
              st₆, by
                simp only [hpa, ↓reduceIte, Nat.mul_zero, Nat.zero_add]
                exact ExecWithin.loop_exit (by simp [Cond.Holds, hz6, sCur, hcur6]),
              hext4.trans_frontier hext6, ?_,
              by simpa only [List.find?_cons, hpa, Option.elim_some] using hrep6,
              by simpa only [List.find?_cons, hpa, Option.elim_some] using hval6⟩
            simp only [costAll, findCostAt, hpa, ↓reduceIte, Nat.add_zero, Nat.mul_add, Nat.mul_one]
            omega)
    refine ⟨z, (ExecWithin.loop_iter hcond heBody heTail).mono ?_, hextZ, hspZ, hrepZ, hvalZ⟩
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
    ∃ y vl',
      ExecWithin w (ram[
        ⟪compileExpr R M l hul env next hl⟫;
        sCur ← rRes; rRes ← #0;
        while rZero < sCur do [
          sElem ← *sCur;
          ⟪readAt rTmp0 sCur sCur rOne⟫;
          ⟪compileExpr R M p hup (RegEnv.cons sElem env) (next + 2) hp⟫;
          if rRes = rZero then [ ⟪.skip⟫ ] else [ ⟪hitCode⟫ ] ] ])
        x y (compileTimeFactor R M * (l.costAt OI ρ +
          findCostAt (fun a => p.eval OI (.cons a ρ)) (fun a => p.costAt OI (.cons a ρ))
            (l.eval OI ρ) + 1)) ∧
      PrefixFrame (x.regs rHp) (x.regs rHp) (y.regs rHp) x.mem y.mem ∧
      y.regs rHp ≤ x.regs rHp + compileSpaceFactor R M * (l.costAt OI ρ +
        findCostAt (fun a => p.eval OI (.cons a ρ)) (fun a => p.costAt OI (.cons a ρ))
          (l.eval OI ρ) + 1) ∧
      WellFormedVal OI keyOrd (.list t) vl' ∧
      SemEquiv OI keyOrd (.list t) vl' (l.eval OI ρ) ∧
      (Ty.list t).Fits S (l.widthAt OI W ρ) vl' ∧
      ValRep (BRep w) (y.regs rHp) y.mem retTy
        ((vl'.find? fun a => p.eval OI (.cons a ρ)).elim retMiss retHit) (y.regs rRes) ∧
      ValMapValid OI keyOrd (BRep w) (y.regs rHp) y.mem retTy
        ((vl'.find? fun a => p.eval OI (.cons a ρ)).elim retMiss retHit) (y.regs rRes) := by
  dsimp only
  have hT : 64 ≤ compileTimeFactor R M := le_max_left ..
  have hWl : l.widthAt OI W ρ ≤ w :=
    (le_findWidthAt (fun W' a => p.le_widthAt OI W' (.cons a ρ)) _ _).trans hW
  obtain ⟨x₁, vl', heL, hext1, hsp1, hwfl, heql, hfitl, hrepl, hvall⟩ :=
    specL w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep hWl
      (hSp.of_le (by simp only [Nat.mul_add]; omega))
  obtain ⟨hbdd1, hz1, ho1, hrep1, -⟩ :=
    compileExpr_post R M hbelow hbdd hz ho heL hext1 hrep
  have hwfP := WellFormedVal.forall₂ hwfl (Expr.eval_wellFormed hord hcompat l hul hwf) heql
  have hfcEq : findCostAt (fun a => p.eval OI (.cons a ρ)) (fun a => p.costAt OI (.cons a ρ)) vl' =
      findCostAt (fun a => p.eval OI (.cons a ρ)) (fun a => p.costAt OI (.cons a ρ))
        (l.eval OI ρ) :=
    findCostAt_congr hwfP
      (fun _ _ ⟨ha, hb, hab⟩ =>
        Expr.eval_congr_envEquiv hord hcompat p hup ⟨ha, hwf⟩ ⟨hb, hwf⟩ ⟨hab, EnvEquiv.refl hwf⟩)
      (fun _ _ ⟨ha, hb, hab⟩ =>
        Expr.costAt_congr_envEquiv hord hcompat p hup ⟨ha, hwf⟩ ⟨hb, hwf⟩ ⟨hab, EnvEquiv.refl hwf⟩)
  have hfwEq : findWidthAt (fun a => p.eval OI (.cons a ρ))
      (fun W' a => p.widthAt OI W' (.cons a ρ)) (l.widthAt OI W ρ) vl' =
      findWidthAt (fun a => p.eval OI (.cons a ρ))
      (fun W' a => p.widthAt OI W' (.cons a ρ)) (l.widthAt OI W ρ) (l.eval OI ρ) :=
    findWidthAt_congr _ hwfP
      (fun _ _ ⟨ha, hb, hab⟩ =>
        Expr.eval_congr_envEquiv hord hcompat p hup ⟨ha, hwf⟩ ⟨hb, hwf⟩ ⟨hab, EnvEquiv.refl hwf⟩)
      (fun _ _ ⟨ha, hb, hab⟩ =>
        Expr.widthAt_congr_envEquiv hord hcompat p hup _ ⟨ha, hwf⟩ ⟨hb, hwf⟩
          ⟨hab, EnvEquiv.refl hwf⟩)
  let sCur := slotReg (rOp := rOp) (rMap := rMap) next hnext
  let sElem := slotReg (rOp := rOp) (rMap := rMap) (next + 1) hnext1
  let loopCode : Code .standard (totalRegs rOp rMap totalSlots) :=
    ram[ while rZero < sCur do [
           sElem ← *sCur;
           ⟪readAt rTmp0 sCur sCur rOne⟫;
           ⟪compileExpr R M p hup (RegEnv.cons sElem env) (next + 2) hp⟫;
           if rRes = rZero then [ ⟪.skip⟫ ] else [ ⟪hitCode⟫ ] ] ]
  obtain ⟨y, heRest, hextY, hspY, hrepY, hvalY⟩ := init_cur_zero_cont (Tpost :=
      compileTimeFactor R M * findCostAt (fun a => p.eval OI (.cons a ρ))
        (fun a => p.costAt OI (.cons a ρ)) vl' + 2) hnext hbelow rRes
      (fin_ne_of_val_ne (by simp)) (fin_ne_of_val_ne (by simp)) (fin_ne_of_val_ne (by simp))
      (res_ne_slot _ hnext).symm (fun k hk _ => (res_ne_slot k hk).symm) x₁ loopCode
      (P := fun y => PrefixFrame (x.regs rHp) (x.regs rHp) (y.regs rHp) x.mem y.mem ∧
        y.regs rHp ≤ x.regs rHp + compileSpaceFactor R M * (l.costAt OI ρ +
          findCostAt (fun a => p.eval OI (.cons a ρ)) (fun a => p.costAt OI (.cons a ρ))
            (l.eval OI ρ) + 1) ∧
        ValRep (BRep w) (y.regs rHp) y.mem retTy
          ((vl'.find? fun a => p.eval OI (.cons a ρ)).elim retMiss retHit) (y.regs rRes) ∧
        ValMapValid OI keyOrd (BRep w) (y.regs rHp) y.mem retTy
          ((vl'.find? fun a => p.eval OI (.cons a ρ)).elim retMiss retHit) (y.regs rRes))
      hbdd1 hz1 ho1 hrep1 hrepl hvall
      (fun x₂ hbdd2 hhp2 hz2 ho2 hmem2 hres2 hcur2 hcurVal2 hrep2 => by
        obtain ⟨y, heLoop, hextL, hspL, hrepL, hvalL⟩ :=
          scan_loop_ind R M p hup env hnext hnext1 hp hbelow specP hitCode retMiss retHit hitSp
            hwf (Env.fits_mono (l.le_widthAt OI W ρ) ρ hfit) hMissRep hMissVal hHitSpLe hHitExec
            vl' x₂ hbdd2 (by have := hext1.le; omega) hz2 ho2 hres2 hcur2 hcurVal2 hrep2
            (fun a ha => ⟨hwfl a ha, hfitl.2 a ha⟩) (hfwEq.trans_le hW)
            (hSp.of_le (by rw [hhp2, hfcEq]; simp only [Nat.mul_add]; omega))
        refine ⟨y, heLoop, hext1.trans_frontier (by rw [← hhp2, ← hmem2]; exact hextL), ?_,
          hrepL, hvalL⟩
        rw [hhp2, hfcEq] at hspL; simp only [Nat.mul_add]; omega)
  exact ⟨y, vl', (heL.seq heRest).mono (by rw [hfcEq]; simp only [Nat.mul_add, Nat.mul_one]; omega),
    hextY, hspY, hwfl, heql, hfitl, hrepY, hvalY⟩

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
  let sCur := slotReg (rOp := rOp) (rMap := rMap) next hnext
  let sElem := slotReg (rOp := rOp) (rMap := rMap) (next + 1) hnext1
  obtain ⟨y, vl', he, hext, hsp, hwfl, heql, hfitl, hrepY, hvalY⟩ :=
    scan_loop_exec R M hord hcompat (retTy := .opt t) l p hu.left hu.right env hnext hnext1
      (by simp only [Expr.regSlots] at h; omega) (by simp only [Expr.regSlots] at h; omega)
      specL specP (ram[ ⟪allocWords rHp rRes rTmp0 rOne ![sElem]⟫; sCur ← #0 ]) none some 1
      hbelow hbdd hpos hz ho hwf hfit hrep hW hSp (fun _ _ => rfl) (fun _ _ => trivial) (by omega)
      (fun st₄ a _ hpos4 hz4 ho4 _ hfitAlloc ha4 haVal4 => by
        obtain ⟨st₅, heAlloc, hhp5, hext5, hopt5, hoptVal5, hregs5⟩ :=
          ValMapValid.allocWords_some (OI := OI) (keyOrd := keyOrd) (BRep := BRep w)
            rHp rRes rTmp0 rOne sElem st₄ hpos4
            (fin_ne_of_val_ne (by simp)) (tmp0_ne_slot _ hnext1).symm
            (fin_ne_of_val_ne (by simp)) (fin_ne_of_val_ne (by simp))
            (fin_ne_of_val_ne (by simp)) (fin_ne_of_val_ne (by simp)) ho4 hfitAlloc ha4 haVal4
        set st₆ := st₅.set sCur 0
        have hhp6 : st₆.regs rHp = st₄.regs rHp + 1 :=
          (set_regs_ne (hp_ne_slot _ hnext)).trans hhp5
        have hz6 : st₆.regs rZero = 0 :=
          (set_regs_ne (zero_ne_slot _ hnext)).trans
            ((hregs5 rZero (fin_ne_of_val_ne (by simp)) (fin_ne_of_val_ne (by simp))
              (fin_ne_of_val_ne (by simp))).trans hz4)
        have hext6 : PrefixFrame (st₄.regs rHp) (st₄.regs rHp) (st₆.regs rHp)
            st₄.mem st₆.mem := by rw [hhp6, ← hhp5]; exact hext5
        refine ⟨st₆, heAlloc.within.seq (ExecWithin.const (fits_zero w)),
          by omega, hz6, set_regs_self, hext6,
          by rw [hhp6, ← hhp5, show st₆.regs rRes = st₅.regs rRes from
            set_regs_ne (res_ne_slot _ hnext)]; exact hopt5,
          by rw [hhp6, ← hhp5, show st₆.regs rRes = st₅.regs rRes from
            set_regs_ne (res_ne_slot _ hnext)]; exact hoptVal5⟩)
  let target := vl'.find? fun a => p.eval OI (.cons a ρ)
  have hwft : WellFormedVal OI keyOrd (.opt t) target :=
    fun a ha => hwfl a (List.mem_of_find?_eq_some ha)
  have heqt : SemEquiv OI keyOrd (.opt t) target ((Expr.findB l p).eval OI ρ) := by
    have hwfP := WellFormedVal.forall₂ hwfl (Expr.eval_wellFormed hord hcompat l hu.left hwf) heql
    rcases hwfP.find? (fun a b ⟨ha, hb, hab⟩ =>
      Expr.eval_congr_envEquiv hord hcompat p hu.right (ρ₁ := .cons a ρ) (ρ₂ := .cons b ρ)
        ⟨ha, hwf⟩ ⟨hb, hwf⟩ ⟨hab, EnvEquiv.refl hwf⟩) with h | ⟨a, b, h₁, h₂, hab⟩
    · exact Or.inl h
    · exact Or.inr ⟨a, b, h₁, h₂, hab.2.2⟩
  have hfitt : (Ty.opt t).Fits S ((Expr.findB l p).widthAt OI W ρ) target :=
    Ty.fits_opt_iff.2 fun a ha =>
      Ty.fits_mono (le_findWidthAt (fun W' b => p.le_widthAt OI W' (.cons b ρ)) _ _) _ _
        (hfitl.2 a (List.mem_of_find?_eq_some ha))
  exact ⟨y, target, he, hext, hsp, hwft, heqt, hfitt, by rwa [option_elim_some] at hrepY,
    by rwa [option_elim_some] at hvalY⟩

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
  let sCur := slotReg (rOp := rOp) (rMap := rMap) next hnext
  obtain ⟨y, vl', he, hext, hsp, hwfl, heql, -, hrepY, -⟩ :=
    scan_loop_exec R M hord hcompat (retTy := .bool) l p hu.left hu.right env hnext hnext1
      (by simp only [Expr.regSlots] at h; omega) (by simp only [Expr.regSlots] at h; omega)
      specL specP (ram[ sCur ← #0 ]) false (fun _ => true) 0
      hbelow hbdd hpos hz ho hwf hfit hrep hW hSp (fun _ _ => rfl) (fun _ _ => trivial)
      (Nat.zero_le _)
      (fun st₄ _ _ _ hz4 _ hres1 _ _ _ => by
        set st₅ := st₄.set sCur 0
        have hhp5 : st₅.regs rHp = st₄.regs rHp := set_regs_ne (hp_ne_slot _ hnext)
        exact ⟨st₅, (ExecWithin.const (fits_zero w)).mono (by omega), by omega,
          (set_regs_ne (zero_ne_slot _ hnext)).trans hz4, set_regs_self,
          hhp5 ▸ PrefixFrame.refl le_rfl,
          (set_regs_ne (res_ne_slot _ hnext)).trans hres1, trivial⟩)
  let target := vl'.any fun a => p.eval OI (.cons a ρ)
  have heqt : SemEquiv OI keyOrd .bool target ((Expr.anyB l p).eval OI ρ) := by
    have hwfP := WellFormedVal.forall₂ hwfl (Expr.eval_wellFormed hord hcompat l hu.left hwf) heql
    exact hwfP.any_eq fun a b ⟨ha, hb, hab⟩ =>
      Expr.eval_congr_envEquiv hord hcompat p hu.right ⟨ha, hwf⟩ ⟨hb, hwf⟩ ⟨hab, EnvEquiv.refl hwf⟩
  exact ⟨y, target, he, hext, hsp, trivial, heqt, trivial, by rwa [find?_elim_bool] at hrepY,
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
      Fits w (st.regs rHp + compileSpaceFactor R M *
        mapCostAt (fun a => f.costAt OI (.cons a ρ)) xs) →
      ∃ y T ysFinal,
        ExecWithin w loopCode st y T ∧
        T + 20 * xs.length ≤ compileTimeFactor R M *
          mapCostAt (fun a => f.costAt OI (.cons a ρ)) xs + 2 ∧
        1 ≤ y.regs rHp ∧ y.regs rZero = 0 ∧ y.regs rOne = 1 ∧
        PrefixFrame (st.regs rHp) (st.regs rHp) (y.regs rHp) st.mem y.mem ∧
        y.regs rHp + 3 * xs.length ≤ st.regs rHp + compileSpaceFactor R M *
          mapCostAt (fun a => f.costAt OI (.cons a ρ)) xs ∧
        WellFormedVal OI keyOrd (.list u) ysFinal ∧
        List.Forall₂ (SemEquiv OI keyOrd u) ysFinal
          ((xs.map fun a => f.eval OI (.cons a ρ)).reverse ++ ysSpec) ∧
        (∀ b ∈ ysFinal, u.Fits S Wtot b) ∧
        ValRep (BRep w) (y.regs rHp) y.mem (.list u) ysFinal (y.regs sAcc) ∧
        ValMapValid OI keyOrd (BRep w) (y.regs rHp) y.mem (.list u) ysFinal (y.regs sAcc) := by
  intro sCur sAcc sElem loopCode xs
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
    have hWf : f.widthAt OI Wl (.cons a ρ) ≤ Wtot := by
      simp only [mapWidthAt] at hWtot; omega
    have hSpF : Fits w (st.regs rHp + compileSpaceFactor R M * f.costAt OI (.cons a ρ)) :=
      hSp.of_le (by simp only [mapCostAt, Nat.mul_add]; omega)
    obtain ⟨st₅, heBody, y', hext5, hsp5, hbdd5, hpos5, hz5, ho5, hcur5, hcurVal5, hacc5, haccVal5,
        henv5, hwfy', heqy', hfity'⟩ :=
      pop_and_eval_cont R M hnext hnext2 (by omega) (by omega) hbelow specF (W' := Wl) (Tpost := 15)
        (allocCons rHp sAcc rTmp0 rTmp1 rZero rOne rRes sAcc)
        (P := fun st₅ => ∃ y',
          PrefixFrame (st.regs rHp) (st.regs rHp) (st₅.regs rHp) st.mem st₅.mem ∧
          st₅.regs rHp ≤ st.regs rHp + compileSpaceFactor R M * f.costAt OI (.cons a ρ) + 3 ∧
          st₅.Bounded w ∧ 1 ≤ st₅.regs rHp ∧ st₅.regs rZero = 0 ∧ st₅.regs rOne = 1 ∧
          ValRep (BRep w) (st₅.regs rHp) st₅.mem (.list t) xs' (st₅.regs sCur) ∧
          ValMapValid OI keyOrd (BRep w) (st₅.regs rHp) st₅.mem (.list t) xs' (st₅.regs sCur) ∧
          ValRep (BRep w) (st₅.regs rHp) st₅.mem (.list u) (y' :: ys) (st₅.regs sAcc) ∧
          ValMapValid OI keyOrd (BRep w) (st₅.regs rHp) st₅.mem (.list u) (y' :: ys)
            (st₅.regs sAcc) ∧
          EnvRep OI keyOrd (BRep w) (st₅.regs rHp) st₅.mem env st₅.regs ρ ∧
          WellFormedVal OI keyOrd u y' ∧
          SemEquiv OI keyOrd u y' (f.eval OI (.cons a ρ)) ∧
          u.Fits S Wtot y')
        hbdd hpos hz ho hwf hfit haP.1 haP.2 hrepEnv hcur hcurVal (hWf.trans hW) hSpF
        (fun st₄ y' hbdd4 hpos4 hz4 ho4 hext4 hsp4 hcur4 hcurVal4 _ _ henv4 hwfy' heqy'
            hfity' hrepy' hvaly' hslots4 => by
          have hacc4 : ValRep (BRep w) (st₄.regs rHp) st₄.mem (.list u) ys (st₄.regs sAcc) := by
            rw [hslots4 (next + 1) hnext1 (by omega) (by omega) (by omega)]
            exact ValRep.frame hext4 hacc
          have haccVal4 : ValMapValid OI keyOrd (BRep w) (st₄.regs rHp) st₄.mem (.list u) ys
              (st₄.regs sAcc) := by
            rw [hslots4 (next + 1) hnext1 (by omega) (by omega) (by omega)]
            exact ValMapValid.frame hext4 hacc haccVal
          have hfitConsHp : Fits w (st₄.regs rHp + 3) :=
            hSp.of_le (by simp only [mapCostAt, Nat.mul_add, Nat.mul_one]; omega)
          obtain ⟨st₅, heCons, hhp5, hext5, hacc5, hst₅m0, hst₅m1, hregs5⟩ :=
            ValMapValid.allocCons (BRep := BRep w) rHp sAcc rTmp0 rTmp1 rZero rOne rRes sAcc
              st₄ hpos4 (fin_ne_of_val_ne (by simp)) (fin_ne_of_val_ne (by simp))
              (fin_ne_of_val_ne (by simp)) (fin_ne_of_val_ne (by simp))
              (tmp1_ne_slot _ hnext1).symm (one_ne_slot _ hnext1).symm (hp_ne_slot _ hnext1).symm
              (fin_ne_of_val_ne (by simp)) (fin_ne_of_val_ne (by simp))
              (tmp1_ne_slot _ hnext1).symm (tmp0_ne_slot _ hnext1).symm
              (fin_ne_of_val_ne (by simp)) hz4 ho4 hfitConsHp
              (hfitLen.of_le (by simp only [List.length_cons]; omega)) hrepy' hacc4
          have hcur5 : st₅.regs sCur = st₄.regs sCur :=
            hregs5 _ (hp_ne_slot _ hnext).symm (slotReg_ne_of_ne hnext hnext1 (by omega))
              (tmp0_ne_slot _ hnext).symm (tmp1_ne_slot _ hnext).symm
          refine ⟨st₅, heCons, y', hext4.trans_frontier hext5, by omega, heCons.bounded hbdd4,
            by omega,
            (hregs5 rZero (fin_ne_of_val_ne (by simp)) (zero_ne_slot _ hnext1)
              (fin_ne_of_val_ne (by simp)) (fin_ne_of_val_ne (by simp))).trans hz4,
            (hregs5 rOne (fin_ne_of_val_ne (by simp)) (one_ne_slot _ hnext1)
              (fin_ne_of_val_ne (by simp)) (fin_ne_of_val_ne (by simp))).trans ho4,
            by rw [hcur5]; exact ValRep.frame hext5 hcur4,
            by rw [hcur5]; exact ValMapValid.frame hext5 hcur4 hcurVal4,
            hacc5,
            ⟨by rw [hst₅m0]; exact ValMapValid.frame hext5 hrepy' hvaly',
             by rw [hst₅m1]; exact ValMapValid.frame hext5 hacc4 haccVal4⟩,
            henv4.frame_regs hbelow hext5 (fun k hk hlt =>
              hregs5 _ (hp_ne_slot k hk).symm (slotReg_ne_of_ne hk hnext1 (by omega))
                (tmp0_ne_slot k hk).symm (tmp1_ne_slot k hk).symm),
            hwfy', heqy', Ty.fits_mono hWf _ _ hfity'⟩)
    obtain ⟨y, T', ysFinal, heTail, hT', hyPos, hyz, hyo, hextT, hspT, hwfFin, hEqFin, hFitFin,
        hyAcc, hyAccVal⟩ :=
      ih (y' :: ys) (f.eval OI (.cons a ρ) :: ysSpec) st₅ hbdd5 hpos5 hz5 ho5 hcur5 hcurVal5
        hacc5 haccVal5 henv5 (fun b hb => hxs b (List.mem_cons_of_mem _ hb))
        (fun b hb => (List.mem_cons.1 hb).elim (fun hEq => hEq ▸ hwfy') (hwfys b))
        (.cons heqy' hysEq)
        (fun b hb => (List.mem_cons.1 hb).elim (fun hEq => hEq ▸ hfity') (hfitys b))
        (by simp only [mapWidthAt] at hWtot; omega) hW
        (by simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using hfitLen)
        (hSp.of_le (by simp only [mapCostAt, Nat.mul_add, Nat.mul_one]; omega))
    refine ⟨y, _, ysFinal, ExecWithin.loop_iter hcond heBody heTail, ?_, hyPos, hyz, hyo,
      hext5.trans_frontier hextT, ?_, hwfFin, ?_, hFitFin, hyAcc, hyAccVal⟩
    · simp only [List.length_cons, mapCostAt, Nat.mul_add, Nat.mul_one]; omega
    · simp only [List.length_cons, mapCostAt, Nat.mul_add, Nat.mul_one]; omega
    · simpa only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
        using hEqFin

private theorem mapB_finish {u : Ty B} {w : ℕ} {next : ℕ} (hnext1 : next + 1 < totalSlots)
    {x y : Data (totalRegs rOp rMap totalSlots)} {ys' : List (u.denote S)} {costAll : ℕ}
    (hpos : 1 ≤ y.regs rHp) (hz : y.regs rZero = 0) (ho : y.regs rOne = 1)
    (hextY : PrefixFrame (x.regs rHp) (x.regs rHp) (y.regs rHp) x.mem y.mem)
    (hyHp : y.regs rHp + 3 * ys'.length ≤ x.regs rHp + compileSpaceFactor R M * costAll)
    (hfitLen : Fits w ys'.length)
    (hSp : Fits w (x.regs rHp + compileSpaceFactor R M * costAll))
    (hyAcc : ValRep (BRep w) (y.regs rHp) y.mem (.list u) ys'
      (y.regs (slotReg (next + 1) hnext1)))
    (hyAccVal : ValMapValid OI keyOrd (BRep w) (y.regs rHp) y.mem (.list u) ys'
      (y.regs (slotReg (next + 1) hnext1))) :
    let sAcc := slotReg (next + 1) hnext1
    ∃ y₃, ExecWithin w (ram[
          rTmp0 ← sAcc;
          ⟪revCode rHp rTmp0 rTmp2 rTmp3 rTmp4 rTmp5 rZero rOne⟫;
          rRes ← rTmp2 ]) y y₃ (20 * ys'.length + 5) ∧
      PrefixFrame (x.regs rHp) (x.regs rHp) (y₃.regs rHp) x.mem y₃.mem ∧
      y₃.regs rHp ≤ x.regs rHp + compileSpaceFactor R M * costAll ∧
      ValRep (BRep w) (y₃.regs rHp) y₃.mem (.list u) ys'.reverse (y₃.regs rRes) ∧
      ValMapValid OI keyOrd (BRep w) (y₃.regs rHp) y₃.mem (.list u) ys'.reverse (y₃.regs rRes) := by
  dsimp only
  set y₁ := y.set rTmp0 (y.regs (slotReg (next + 1) hnext1))
  have hy₁hp : y₁.regs rHp = y.regs rHp := set_regs_ne (fin_ne_of_val_ne (by simp))
  obtain ⟨y₂, heRev, hy₂hp, -, -, hextRev, hy₂acc, hy₂accV⟩ :=
    revCode_execWithin (BRep := BRep w)
      (P := fun hp mem a p => ValMapValid OI keyOrd (BRep w) hp mem u a p)
      (fun hext => ValMapValid.frame hext)
      rHp rTmp0 rTmp2 rTmp3 rTmp4 rTmp5 rZero rOne
      nodup_scratch8 y₁ (by omega)
      ((set_regs_ne (fin_ne_of_val_ne (by simp))).trans hz)
      ((set_regs_ne (fin_ne_of_val_ne (by simp))).trans ho)
      (by
        rw [hy₁hp, show y₁.regs rTmp0 = y.regs (slotReg (next + 1) hnext1) from set_regs_self]
        exact hyAcc)
      (by
        rw [hy₁hp, show y₁.regs rTmp0 = y.regs (slotReg (next + 1) hnext1) from set_regs_self]
        exact hyAccVal)
      (hSp.of_le (by rw [hy₁hp]; omega)) hfitLen
  set y₃ := y₂.set rRes (y₂.regs rTmp2)
  have hy₃hp2 : y₃.regs rHp = y₂.regs rHp := set_regs_ne (fin_ne_of_val_ne (by simp))
  refine ⟨y₃, (ExecWithin.copy.seq (heRev.seq ExecWithin.copy)).mono (by omega),
    hextY.trans_frontier (by rw [← hy₁hp, hy₃hp2]; exact hextRev),
    by rw [hy₃hp2, hy₂hp, hy₁hp]; omega,
    by rw [hy₃hp2, show y₃.regs rRes = y₂.regs rTmp2 from set_regs_self]; exact hy₂acc,
    by rw [hy₃hp2, show y₃.regs rRes = y₂.regs rTmp2 from set_regs_self]; exact hy₂accV⟩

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
  have hnext : next < totalSlots := by simp only [Expr.regSlots] at h; omega
  have hnext1 : next + 1 < totalSlots := by simp only [Expr.regSlots] at h; omega
  have hnext2 : next + 2 < totalSlots := by simp only [Expr.regSlots] at h; omega
  have hT : 64 ≤ compileTimeFactor R M := le_max_left ..
  have hWl : l.widthAt OI W ρ ≤ w :=
    (le_mapWidthAt (fun W' a => f.le_widthAt OI W' (.cons a ρ)) _ _).trans hW
  obtain ⟨x₁, vl', heL, hext1, hsp1, hwfl, heql, hfitl, hrepl, hvall⟩ :=
    specL w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep hWl
      (hSp.of_le (by simp only [Expr.costAt, Nat.mul_add]; omega))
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
  let sCur := slotReg (rOp := rOp) (rMap := rMap) next hnext
  let sAcc := slotReg (rOp := rOp) (rMap := rMap) (next + 1) hnext1
  let sElem := slotReg (rOp := rOp) (rMap := rMap) (next + 2) hnext2
  let postCode : Code .standard (totalRegs rOp rMap totalSlots) :=
    ram[ while rZero < sCur do [
           sElem ← *sCur;
           ⟪readAt rTmp0 sCur sCur rOne⟫;
           ⟪compileExpr R M f hu.right (RegEnv.cons sElem env) (next + 3)
             (by simp only [Expr.regSlots] at h; omega)⟫;
           ⟪allocCons rHp sAcc rTmp0 rTmp1 rZero rOne rRes sAcc⟫ ];
         rTmp0 ← sAcc;
         ⟪revCode rHp rTmp0 rTmp2 rTmp3 rTmp4 rTmp5 rZero rOne⟫;
         rRes ← rTmp2 ]
  obtain ⟨z, heRest, ⟨v', hextZ, hspZ, hwfv, heqv, hfitv, hrepv, hvalv⟩⟩ := init_cur_zero_cont
      (Tpost := compileTimeFactor R M * mapCostAt (fun a => f.costAt OI (.cons a ρ)) vl' + 7)
      hnext hbelow sAcc (hp_ne_slot _ hnext1) (zero_ne_slot _ hnext1) (one_ne_slot _ hnext1)
      (slotReg_ne_of_ne hnext hnext1 (by omega))
      (fun k hk hlt => slotReg_ne_of_ne hk hnext1 (by omega)) x₁ postCode
      (P := fun z => ∃ v',
        PrefixFrame (x.regs rHp) (x.regs rHp) (z.regs rHp) x.mem z.mem ∧
        z.regs rHp ≤ x.regs rHp + compileSpaceFactor R M * (Expr.mapB l f).costAt OI ρ ∧
        WellFormedVal OI keyOrd (.list u) v' ∧
        SemEquiv OI keyOrd (.list u) v' ((Expr.mapB l f).eval OI ρ) ∧
        (Ty.list u).Fits S ((Expr.mapB l f).widthAt OI W ρ) v' ∧
        ValRep (BRep w) (z.regs rHp) z.mem (.list u) v' (z.regs rRes) ∧
        ValMapValid OI keyOrd (BRep w) (z.regs rHp) z.mem (.list u) v' (z.regs rRes))
      hbdd1 hz1 ho1 hrep1 hrepl hvall
      (fun x₂ hbdd2 hhp2 hz2 ho2 hmem2 hacc2 hcur2 hcurVal2 hrep2 => by
        have hfitLen : Fits w vl'.length := fits_of_bitLength_le (hfitl.1.trans hWl)
        obtain ⟨y, Tloop, ys', heLoop, hTloop, hyPos, hyz, hyo, hextL, hyHp, hwfys, hysEq,
            hfitys, hyAcc, hyAccVal⟩ :=
          mapB_loop_ind R M f hu.right env hnext hnext1 hnext2
            (by simp only [Expr.regSlots] at h; omega) hbelow specF
            (Wtot := (Expr.mapB l f).widthAt OI W ρ) hwf
            (Env.fits_mono (l.le_widthAt OI W ρ) ρ hfit) vl' [] [] x₂ hbdd2
            (by have := hext1.le; omega) hz2 ho2 hcur2 hcurVal2 (by rw [hacc2]; exact .nil)
            trivial hrep2 (fun a ha => ⟨hwfl a ha, hfitl.2 a ha⟩) nofun .nil nofun
            (le_of_eq hmwEq) hW (by simpa using hfitLen)
            (hSp.of_le (by rw [hhp2, hmcEq]; simp only [Expr.costAt, Nat.mul_add]; omega))
        have hysLen : ys'.length = vl'.length := by simpa using hysEq.length_eq
        obtain ⟨y₃, heFin, hextFin, hspFin, hrepFin, hvalFin⟩ := mapB_finish R M hnext1 hyPos hyz
          hyo (hext1.trans_frontier (by rw [← hhp2, ← hmem2]; exact hextL))
          (by rw [hysLen]; rw [hhp2, hmcEq] at hyHp; simp only [Expr.costAt, Nat.mul_add]; omega)
          (by rw [hysLen]; exact hfitLen) hSp hyAcc hyAccVal
        have heqMap : SemEquiv OI keyOrd (.list u) ys'.reverse ((Expr.mapB l f).eval OI ρ) := by
          have h1 : List.Forall₂ (SemEquiv OI keyOrd u) ys'.reverse
              (vl'.map fun a => f.eval OI (.cons a ρ)) := by
            simpa only [List.append_nil, List.reverse_reverse] using List.rel_reverse hysEq
          refine forall₂_trans (fun _ _ _ => SemEquiv.trans) h1 ?_
          exact List.rel_map (fun {a b} ⟨ha, hb, hab⟩ =>
            Expr.eval_congr_envEquiv hord hcompat f hu.right (ρ₁ := .cons a ρ)
              (ρ₂ := .cons b ρ) ⟨ha, hwf⟩ ⟨hb, hwf⟩ ⟨hab, EnvEquiv.refl hwf⟩) hwfP
        have hfitMap : (Ty.list u).Fits S ((Expr.mapB l f).widthAt OI W ρ) ys'.reverse :=
          ⟨by
            rw [List.length_reverse, hysLen]
            exact hfitl.1.trans (le_mapWidthAt (fun W' a => f.le_widthAt OI W' (.cons a ρ)) _ _),
           fun b hb => hfitys b (List.mem_reverse.1 hb)⟩
        exact ⟨y₃, (heLoop.seq heFin).mono (by rw [hysLen]; omega), ys'.reverse, hextFin, hspFin,
          fun b hb => hwfys b (List.mem_reverse.1 hb), heqMap, hfitMap, hrepFin, hvalFin⟩)
  exact ⟨z, v',
    (heL.seq heRest).mono (by rw [hmcEq]; simp only [Expr.costAt, Nat.mul_add, Nat.mul_one]; omega),
    hextZ, hspZ, hwfv, heqv, hfitv, hrepv, hvalv⟩

/-! ## 5. Right Fold (`compile_foldrB`) -/

private theorem foldrB_rev_init {Γ : List (Ty B)} {t u : Ty B} {w : ℕ}
    {env : RegEnv Γ (totalRegs rOp rMap totalSlots)} {next : ℕ}
    (hnext : next < totalSlots) (hnext1 : next + 1 < totalSlots) (hbelow : env.Below next)
    {y : Data (totalRegs rOp rMap totalSlots)} {ρ : Env S Γ}
    {vl' : List (t.denote S)} {vz' : u.denote S}
    (hbddY : y.Bounded w) (hposY : 1 ≤ y.regs rHp) (hzY : y.regs rZero = 0) (hoY : y.regs rOne = 1)
    (hfitLen : Fits w vl'.length) (hfitHp : Fits w (y.regs rHp + 3 * vl'.length))
    (hrepl : ValRep (BRep w) (y.regs rHp) y.mem (.list t) vl' (y.regs (slotReg next hnext)))
    (hvall : ValMapValid OI keyOrd (BRep w) (y.regs rHp) y.mem (.list t) vl'
      (y.regs (slotReg next hnext)))
    (hrepz : ValRep (BRep w) (y.regs rHp) y.mem u vz' (y.regs rRes))
    (hvalz : ValMapValid OI keyOrd (BRep w) (y.regs rHp) y.mem u vz' (y.regs rRes))
    (hrepY : EnvRep OI keyOrd (BRep w) (y.regs rHp) y.mem env y.regs ρ)
    (post : Code .standard (totalRegs rOp rMap totalSlots)) {Tpost : ℕ}
    {P : Data (totalRegs rOp rMap totalSlots) → Prop}
    (hpost : ∀ y₄ : Data _,
      y₄.Bounded w → y₄.regs rHp = y.regs rHp + 3 * vl'.length →
      y₄.regs rZero = 0 → y₄.regs rOne = 1 →
      PrefixFrame (y.regs rHp) (y.regs rHp) (y₄.regs rHp) y.mem y₄.mem →
      ValRep (BRep w) (y₄.regs rHp) y₄.mem (.list t) vl'.reverse (y₄.regs (slotReg next hnext)) →
      ValMapValid OI keyOrd (BRep w) (y₄.regs rHp) y₄.mem (.list t) vl'.reverse
        (y₄.regs (slotReg next hnext)) →
      ValRep (BRep w) (y₄.regs rHp) y₄.mem u vz' (y₄.regs (slotReg (next + 1) hnext1)) →
      ValMapValid OI keyOrd (BRep w) (y₄.regs rHp) y₄.mem u vz'
        (y₄.regs (slotReg (next + 1) hnext1)) →
      EnvRep OI keyOrd (BRep w) (y₄.regs rHp) y₄.mem env y₄.regs ρ →
      ∃ z, ExecWithin w post y₄ z Tpost ∧ P z) :
    let sCur := slotReg next hnext
    let sAcc := slotReg (next + 1) hnext1
    ∃ z, ExecWithin w (ram[
          sAcc ← rRes; rTmp0 ← sCur;
          ⟪revCode rHp rTmp0 rTmp2 rTmp3 rTmp4 rTmp5 rZero rOne⟫;
          sCur ← rTmp2;
          ⟪post⟫ ]) y z (20 * vl'.length + 6 + Tpost) ∧ P z := by
  dsimp only
  set y₁ := y.set (slotReg (next + 1) hnext1) (y.regs rRes)
  set y₂ := y₁.set rTmp0 (y₁.regs (slotReg next hnext))
  have hy₂hp : y₂.regs rHp = y.regs rHp :=
    (set_regs_ne (fin_ne_of_val_ne (by simp))).trans (set_regs_ne (hp_ne_slot _ hnext1))
  have hy₂z : y₂.regs rZero = 0 :=
    (set_regs_ne (fin_ne_of_val_ne (by simp))).trans
      ((set_regs_ne (zero_ne_slot _ hnext1)).trans hzY)
  have hy₂o : y₂.regs rOne = 1 :=
    (set_regs_ne (fin_ne_of_val_ne (by simp))).trans
      ((set_regs_ne (one_ne_slot _ hnext1)).trans hoY)
  have hy₂t0 : y₂.regs rTmp0 = y.regs (slotReg next hnext) :=
    set_regs_self.trans (set_regs_ne (slotReg_ne_of_ne hnext hnext1 (by omega)))
  have hy₂acc : y₂.regs (slotReg (next + 1) hnext1) = y.regs rRes :=
    (set_regs_ne (tmp0_ne_slot _ hnext1).symm).trans set_regs_self
  have hy₂slot : ∀ (k : ℕ) (hk : k < totalSlots), k < next →
      y₂.regs (slotReg k hk) = y.regs (slotReg k hk) := fun k hk hlt =>
    (set_regs_ne (tmp0_ne_slot k hk).symm).trans
      (set_regs_ne (slotReg_ne_of_ne hk hnext1 (by omega)))
  have hy₂mem : y₂.mem = y.mem := rfl
  obtain ⟨y₃, heRev, hy₃hp, hy₃z, hy₃o, hext3, hy₃acc, hy₃accV⟩ :=
    revCode_execWithin (BRep := BRep w)
      (P := fun hp mem => ValMapValid OI keyOrd (BRep w) hp mem t)
      (fun hext => ValMapValid.frame hext)
      rHp rTmp0 rTmp2 rTmp3 rTmp4 rTmp5 rZero rOne
      nodup_scratch8 y₂ (hy₂hp ▸ hposY) hy₂z hy₂o
      (by rw [hy₂hp, hy₂mem, hy₂t0]; exact hrepl)
      (by rw [hy₂hp, hy₂mem, hy₂t0]; exact hvall)
      (by rw [hy₂hp]; exact hfitHp) hfitLen
  have hext3' : PrefixFrame (y.regs rHp) (y.regs rHp) (y₃.regs rHp) y.mem y₃.mem := by
    rw [← hy₂hp, ← hy₂mem]; exact hext3
  have hy₁bdd : y₁.Bounded w := hbddY.set (hbddY.1 rRes)
  have hy₂bdd : y₂.Bounded w := hy₁bdd.set (hy₁bdd.1 (slotReg next hnext))
  set y₄ := y₃.set (slotReg next hnext) (y₃.regs rTmp2)
  have hy₄hp3 : y₄.regs rHp = y₃.regs rHp := set_regs_ne (hp_ne_slot _ hnext)
  have hy₄hp : y₄.regs rHp = y.regs rHp + 3 * vl'.length :=
    hy₄hp3.trans (hy₃hp.trans (by rw [hy₂hp]))
  have hy₄cur : ValRep (BRep w) (y₄.regs rHp) y₄.mem (.list t) vl'.reverse
      (y₄.regs (slotReg next hnext)) := by
    rw [hy₄hp3, show y₄.regs (slotReg next hnext) = y₃.regs rTmp2 from set_regs_self]; exact hy₃acc
  have hy₄curVal : ValMapValid OI keyOrd (BRep w) (y₄.regs rHp) y₄.mem (.list t) vl'.reverse
      (y₄.regs (slotReg next hnext)) := by
    rw [hy₄hp3, show y₄.regs (slotReg next hnext) = y₃.regs rTmp2 from set_regs_self]; exact hy₃accV
  have hy₄acc : ValRep (BRep w) (y₄.regs rHp) y₄.mem u vz' (y₄.regs (slotReg (next + 1) hnext1)) :=
    by
      rw [hy₄hp3, show y₄.regs (slotReg (next + 1) hnext1) = y₃.regs (slotReg (next + 1) hnext1)
          from set_regs_ne (slotReg_ne_of_ne hnext1 hnext (by omega)),
        heRev.regs_eq (revCode_preserves_slot (next + 1) hnext1), hy₂acc]
      exact ValRep.frame hext3' hrepz
  have hy₄accVal : ValMapValid OI keyOrd (BRep w) (y₄.regs rHp) y₄.mem u vz'
      (y₄.regs (slotReg (next + 1) hnext1)) := by
    rw [hy₄hp3, show y₄.regs (slotReg (next + 1) hnext1) = y₃.regs (slotReg (next + 1) hnext1)
        from set_regs_ne (slotReg_ne_of_ne hnext1 hnext (by omega)),
      heRev.regs_eq (revCode_preserves_slot (next + 1) hnext1), hy₂acc]
    exact ValMapValid.frame hext3' hrepz hvalz
  have hy₄env : EnvRep OI keyOrd (BRep w) (y₄.regs rHp) y₄.mem env y₄.regs ρ :=
    hrepY.frame_regs hbelow (hy₄hp3 ▸ hext3') fun k hk hlt =>
      (set_regs_ne (slotReg_ne_of_ne hk hnext (by omega))).trans
        ((heRev.regs_eq (revCode_preserves_slot k hk)).trans (hy₂slot k hk hlt))
  obtain ⟨z, heP, hPz⟩ := hpost y₄ ((heRev.bounded hy₂bdd).set ((heRev.bounded hy₂bdd).1 rTmp2))
    hy₄hp ((set_regs_ne (zero_ne_slot _ hnext)).trans hy₃z)
    ((set_regs_ne (one_ne_slot _ hnext)).trans hy₃o) (hy₄hp3 ▸ hext3') hy₄cur hy₄curVal
    hy₄acc hy₄accVal hy₄env
  exact ⟨z, (ExecWithin.copy.seq (ExecWithin.copy.seq (heRev.seq (ExecWithin.copy.seq heP)))).mono
    (by omega), hPz⟩

private theorem foldrB_step {Γ : List (Ty B)} {t u : Ty B}
    (f : Expr O (t :: u :: Γ) u) (huf : UsesKeyOrd keyOrd f)
    (env : RegEnv Γ (totalRegs rOp rMap totalSlots)) {next : ℕ}
    (hnext : next < totalSlots) (hnext1 : next + 1 < totalSlots) (hnext2 : next + 2 < totalSlots)
    (hf : next + 3 + f.regSlots ≤ totalSlots) (hbelow : env.Below next)
    (specF : CompileSpec R M f huf
      (RegEnv.cons (slotReg (next + 2) hnext2) (RegEnv.cons (slotReg (next + 1) hnext1) env))
      (next + 3) hf)
    {w W' : ℕ} {ρ : Env S Γ} {a : t.denote S} {rs' : List (t.denote S)} {acc' : u.denote S}
    {st : Data (totalRegs rOp rMap totalSlots)}
    (hbdd : st.Bounded w) (hpos : 1 ≤ st.regs rHp) (hz : st.regs rZero = 0) (ho : st.regs rOne = 1)
    (hwf : EnvWellFormed OI keyOrd ρ) (hfitEnv : Env.Fits S W' ρ)
    (hawf : WellFormedVal OI keyOrd t a) (hafit : t.Fits S W' a)
    (hwfAcc : WellFormedVal OI keyOrd u acc') (hfitAcc : u.Fits S W' acc')
    (hcur : ValRep (BRep w) (st.regs rHp) st.mem (.list t) (a :: rs')
      (st.regs (slotReg next hnext)))
    (hcurVal : ValMapValid OI keyOrd (BRep w) (st.regs rHp) st.mem (.list t) (a :: rs')
      (st.regs (slotReg next hnext)))
    (hacc : ValRep (BRep w) (st.regs rHp) st.mem u acc' (st.regs (slotReg (next + 1) hnext1)))
    (haccVal : ValMapValid OI keyOrd (BRep w) (st.regs rHp) st.mem u acc'
      (st.regs (slotReg (next + 1) hnext1)))
    (hrepEnv : EnvRep OI keyOrd (BRep w) (st.regs rHp) st.mem env st.regs ρ)
    (hWf : f.widthAt OI W' (.cons a (.cons acc' ρ)) ≤ w)
    (hSpF : Fits w (st.regs rHp + compileSpaceFactor R M * f.costAt OI (.cons a (.cons acc' ρ)))) :
    let sCur := slotReg next hnext
    let sAcc := slotReg (next + 1) hnext1
    let sElem := slotReg (next + 2) hnext2
    ∃ st₄ acc'',
      ExecWithin w (ram[
        sElem ← *sCur;
        ⟪readAt rTmp0 sCur sCur rOne⟫;
        ⟪compileExpr R M f huf (RegEnv.cons sElem (RegEnv.cons sAcc env)) (next + 3) hf⟫;
        sAcc ← rRes ])
        st st₄ (3 + (compileTimeFactor R M * f.costAt OI (.cons a (.cons acc' ρ)) + 1)) ∧
      st₄.Bounded w ∧ 1 ≤ st₄.regs rHp ∧ st₄.regs rZero = 0 ∧ st₄.regs rOne = 1 ∧
      PrefixFrame (st.regs rHp) (st.regs rHp) (st₄.regs rHp) st.mem st₄.mem ∧
      st₄.regs rHp ≤ st.regs rHp + compileSpaceFactor R M * f.costAt OI (.cons a (.cons acc' ρ)) ∧
      ValRep (BRep w) (st₄.regs rHp) st₄.mem (.list t) rs' (st₄.regs sCur) ∧
      ValMapValid OI keyOrd (BRep w) (st₄.regs rHp) st₄.mem (.list t) rs' (st₄.regs sCur) ∧
      ValRep (BRep w) (st₄.regs rHp) st₄.mem u acc'' (st₄.regs sAcc) ∧
      ValMapValid OI keyOrd (BRep w) (st₄.regs rHp) st₄.mem u acc'' (st₄.regs sAcc) ∧
      EnvRep OI keyOrd (BRep w) (st₄.regs rHp) st₄.mem env st₄.regs ρ ∧
      WellFormedVal OI keyOrd u acc'' ∧
      SemEquiv OI keyOrd u acc'' (f.eval OI (.cons a (.cons acc' ρ))) ∧
      u.Fits S (f.widthAt OI W' (.cons a (.cons acc' ρ))) acc'' := by
  intro sCur sAcc sElem
  obtain ⟨st₄, heBody, acc'', hP⟩ := pop_head_tail_cont hnext hnext2 (by omega)
    (Tpost := compileTimeFactor R M * f.costAt OI (.cons a (.cons acc' ρ)) + 1)
    (ram[ ⟪compileExpr R M f huf (RegEnv.cons sElem (RegEnv.cons sAcc env)) (next + 3) hf⟫;
          sAcc ← rRes ])
    (P := fun st₄ => ∃ acc'',
      st₄.Bounded w ∧ 1 ≤ st₄.regs rHp ∧ st₄.regs rZero = 0 ∧ st₄.regs rOne = 1 ∧
      PrefixFrame (st.regs rHp) (st.regs rHp) (st₄.regs rHp) st.mem st₄.mem ∧
      st₄.regs rHp ≤ st.regs rHp + compileSpaceFactor R M * f.costAt OI (.cons a (.cons acc' ρ)) ∧
      ValRep (BRep w) (st₄.regs rHp) st₄.mem (.list t) rs' (st₄.regs sCur) ∧
      ValMapValid OI keyOrd (BRep w) (st₄.regs rHp) st₄.mem (.list t) rs' (st₄.regs sCur) ∧
      ValRep (BRep w) (st₄.regs rHp) st₄.mem u acc'' (st₄.regs sAcc) ∧
      ValMapValid OI keyOrd (BRep w) (st₄.regs rHp) st₄.mem u acc'' (st₄.regs sAcc) ∧
      EnvRep OI keyOrd (BRep w) (st₄.regs rHp) st₄.mem env st₄.regs ρ ∧
      WellFormedVal OI keyOrd u acc'' ∧
      SemEquiv OI keyOrd u acc'' (f.eval OI (.cons a (.cons acc' ρ))) ∧
      u.Fits S (f.widthAt OI W' (.cons a (.cons acc' ρ))) acc'')
    hbdd hz ho (hSpF.of_le (Nat.le_add_right ..)) hcur hcurVal
    (fun st₂ hst₂bdd hst₂hp hst₂z hst₂o hst₂mem haRep haVal htlRep htlVal hst₂slots => by
      have hbelowF : (RegEnv.cons (t := t) sElem (RegEnv.cons (t := u) sAcc env)).Below
          (next + 3) := by
        intro _ v
        cases v with
        | zero => exact ⟨next + 2, hnext2, by omega, rfl⟩
        | succ v =>
          cases v with
          | zero => exact ⟨next + 1, hnext1, by omega, rfl⟩
          | succ v =>
            obtain ⟨k, hk, hlt, heq⟩ := hbelow v
            exact ⟨k, hk, by omega, heq⟩
      have hrep₂ : EnvRep OI keyOrd (BRep w) (st₂.regs rHp) st₂.mem
          (RegEnv.cons sElem (RegEnv.cons sAcc env)) st₂.regs (.cons a (.cons acc' ρ)) :=
        EnvRep.cons haRep haVal
          (EnvRep.cons (by
              rw [hst₂hp, hst₂mem, hst₂slots (next + 1) hnext1 (by omega) (by omega)]; exact hacc)
            (by
              rw [hst₂hp, hst₂mem, hst₂slots (next + 1) hnext1 (by omega) (by omega)]
              exact haccVal)
            (hrepEnv.frame_regs hbelow (by rw [hst₂hp, hst₂mem]; exact PrefixFrame.refl le_rfl)
              fun k hk hlt => hst₂slots k hk (by omega) (by omega)))
      obtain ⟨st₃, acc'', he3, hext3, hsp3, hwfAcc'', heqAcc'', hfitAcc'', hrepAcc'', hvalAcc''⟩ :=
        specF w W' st₂ (.cons a (.cons acc' ρ)) hbelowF hst₂bdd (by omega) hst₂z hst₂o
          ⟨hawf, hwfAcc, hwf⟩ ⟨hafit, hfitAcc, hfitEnv⟩ hrep₂ hWf (hst₂hp ▸ hSpF)
      obtain ⟨hbdd3, hz3, ho3, hrep3, hslots3⟩ :=
        compileExpr_post R M hbelowF hst₂bdd hst₂z hst₂o he3 hext3 hrep₂
      have hext3' : PrefixFrame (st.regs rHp) (st.regs rHp) (st₃.regs rHp) st.mem st₃.mem := by
        rw [← hst₂hp, ← hst₂mem]; exact hext3
      set st₄ := st₃.set sAcc (st₃.regs rRes)
      have hhp4 : st₄.regs rHp = st₃.regs rHp := set_regs_ne (hp_ne_slot _ hnext1)
      have hcur4Eq : st₄.regs sCur = st₂.regs sCur :=
        (set_regs_ne (slotReg_ne_of_ne hnext hnext1 (by omega))).trans
          (hslots3 next hnext (by omega))
      have henv3 : EnvRep OI keyOrd (BRep w) (st₃.regs rHp) st₃.mem env st₃.regs ρ :=
        fun v => hrep3 (.succ (.succ v))
      refine ⟨st₄, he3.seq ExecWithin.copy, acc'', hbdd3.set (hbdd3.1 rRes),
        by have := hext3'.le; omega, (set_regs_ne (zero_ne_slot _ hnext1)).trans hz3,
        (set_regs_ne (one_ne_slot _ hnext1)).trans ho3, hhp4 ▸ hext3', by omega,
        by
          rw [hhp4, hcur4Eq]
          exact ValRep.frame hext3' (by rw [← hst₂hp, ← hst₂mem]; exact htlRep),
        by
          rw [hhp4, hcur4Eq]
          exact ValMapValid.frame hext3' (by rw [← hst₂hp, ← hst₂mem]; exact htlRep)
            (by rw [← hst₂hp, ← hst₂mem]; exact htlVal),
        by rw [hhp4, show st₄.regs sAcc = st₃.regs rRes from set_regs_self]; exact hrepAcc'',
        by rw [hhp4, show st₄.regs sAcc = st₃.regs rRes from set_regs_self]; exact hvalAcc'',
        hhp4 ▸ henv3.set_slot hbelow hnext1 (by omega) (st₃.regs rRes),
        hwfAcc'', heqAcc'', hfitAcc''⟩)
  exact ⟨st₄, acc'', heBody, hP⟩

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
    have hSpF : Fits w (st.regs rHp + compileSpaceFactor R M * fCost a acc') :=
      hfitHpBound.of_le (by
        simp only [hCrev, List.length_cons, Nat.mul_add, Nat.mul_one] at hroom
        have : 3 * rs'.length ≤ compileSpaceFactor R M *
            foldrCostAt fVal fCost (fVal a acc') rs'.reverse :=
          Nat.mul_le_mul (by omega) hlenCost
        omega)
    obtain ⟨st₄, acc'', heBody, hbdd4, hpos4, hz4, ho4, hext4, hsp4, hcur4, hcurVal4, hacc4,
        haccVal4, henv4, hwfAcc'', heqAcc'', hfitAcc''⟩ :=
      foldrB_step R M f huf env hnext hnext1 hnext2 hf hbelow specF hbdd hpos hz ho hwf hfitEnv
        haP.1 haP.2 hwfAcc hfitAcc hcur hcurVal hacc haccVal hrepEnv hWf hSpF
    have hwfNext : WellFormedVal OI keyOrd u (fVal a acc') :=
      Expr.eval_wellFormed hord hcompat f huf ⟨haP.1, hwfAcc, hwf⟩
    have hrsRefl := forall₂_refl_wf (OI := OI) (keyOrd := keyOrd) (l := rs'.reverse)
      (fun b hb => (hrs b (List.mem_cons_of_mem _ (List.mem_reverse.1 hb))).1)
    obtain ⟨hWcong, hCcong, hfoldEq⟩ :=
      foldrB_congr hord hcompat f huf hwf (fW W' a acc') hrsRefl hwfAcc'' hwfNext heqAcc''
    have hWle : W' ≤ fW W' a acc' := f.le_widthAt OI W' (.cons a (.cons acc' ρ))
    obtain ⟨y, T', final, heTail, hT', hextT, hhpY, hwfFin, heqFin, hfitFin, hyAcc, hyAccVal⟩ :=
      ih (fW W' a acc') acc'' st₄ hbdd4 hpos4 hz4 ho4 (Env.fits_mono hWle ρ hfitEnv)
        (fun b hb => let hbP := hrs b (List.mem_cons_of_mem _ hb)
          ⟨hbP.1, Ty.fits_mono hWle _ _ hbP.2⟩)
        hwfAcc'' hfitAcc'' hcur4 hcurVal4 hacc4 haccVal4 henv4
        (by dsimp only [fVal, fW] at hWrev hW hWcong ⊢; rw [hWcong, ← hWrev]; exact hW)
        (by
          dsimp only [fVal, fCost] at hCrev hroom hsp4 hCcong ⊢
          rw [hCcong]; simp only [hCrev, List.length_cons, Nat.mul_add, Nat.mul_one] at hroom
          omega)
    refine ⟨y, _, final, ExecWithin.loop_iter hcond heBody heTail, ?_, hext4.trans_frontier hextT,
      hhpY, hwfFin, ?_,
      by dsimp only [fVal, fW] at hWrev hWcong ⊢; rw [hWrev, ← hWcong]; exact hfitFin,
      hyAcc, hyAccVal⟩
    · dsimp only [fVal, fCost] at hCrev hT' hCcong ⊢
      simp only [hCrev, List.length_cons, Nat.mul_add, Nat.mul_one]; rw [hCcong] at hT'; omega
    · rw [List.reverse_cons, List.foldr_append, List.foldr_cons, List.foldr_nil]
      exact heqFin.trans hfoldEq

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
  let sCur := slotReg (rOp := rOp) (rMap := rMap) next hnext
  let sAcc := slotReg (rOp := rOp) (rMap := rMap) (next + 1) hnext1
  let sElem := slotReg (rOp := rOp) (rMap := rMap) (next + 2) hnext2
  let fVal := fun a acc => f.eval OI (.cons a (.cons acc ρ))
  let fCost := fun a acc => f.costAt OI (.cons a (.cons acc ρ))
  let fW := fun W' a acc => f.widthAt OI W' (.cons a (.cons acc ρ))
  let loopCode : Code .standard (totalRegs rOp rMap totalSlots) :=
    ram[ while rZero < sCur do [
           sElem ← *sCur;
           ⟪readAt rTmp0 sCur sCur rOne⟫;
           ⟪compileExpr R M f hu.right.right (RegEnv.cons sElem (RegEnv.cons sAcc env)) (next + 3)
             (by simp only [Expr.regSlots] at h; omega)⟫;
           sAcc ← rRes ];
         rRes ← sAcc ]
  let P : Data (totalRegs rOp rMap totalSlots) → Prop := fun st => ∃ v',
    PrefixFrame (x.regs rHp) (x.regs rHp) (st.regs rHp) x.mem st.mem ∧
    st.regs rHp ≤ x.regs rHp + compileSpaceFactor R M * (Expr.foldrB l z f).costAt OI ρ ∧
    WellFormedVal OI keyOrd u v' ∧
    SemEquiv OI keyOrd u v' ((Expr.foldrB l z f).eval OI ρ) ∧
    u.Fits S ((Expr.foldrB l z f).widthAt OI W ρ) v' ∧
    ValRep (BRep w) (st.regs rHp) st.mem u v' (st.regs rRes) ∧
    ValMapValid OI keyOrd (BRep w) (st.regs rHp) st.mem u v' (st.regs rRes)
  obtain ⟨zEnd, heAll, ⟨v', hextZ, hspZ, hwfv, heqv, hfitv, hrepv, hvalv⟩⟩ :=
    eval_two_seq_cont R M
      (Tpost := compileTimeFactor R M * foldrCostAt fVal fCost (z.eval OI ρ) (l.eval OI ρ) + 9)
      hnext hbelow specL specZ
      (ram[ sAcc ← rRes; rTmp0 ← sCur;
            ⟪revCode rHp rTmp0 rTmp2 rTmp3 rTmp4 rTmp5 rZero rOne⟫;
            sCur ← rTmp2; ⟪loopCode⟫ ]) (P := P)
      hbdd hpos hz ho hwf hfit hrep (by omega) (by omega)
      (hSp.of_le (by simp only [Expr.costAt, Nat.mul_add]; omega))
      (fun y vl' vz' hbddY hposY hzY hoY hextY hspY hwfl hwfz heql heqz hfitl hfitz hrepl hvall
          hrepz hvalz hrepY => by
        have hwfP := WellFormedVal.forall₂ hwfl
          (Expr.eval_wellFormed hord hcompat l hu.left hwf) heql
        obtain ⟨hWeq, hCeq, hfoldEq⟩ :=
          foldrB_congr hord hcompat f hu.right.right hwf
            (max (l.widthAt OI W ρ) (z.widthAt OI W ρ)) hwfP hwfz
            (Expr.eval_wellFormed hord hcompat z hu.right.left hwf) heqz
        have hlenLe : vl'.length ≤ foldrCostAt fVal fCost vz' vl' :=
          length_le_foldrCostAt vz' vl'
        have h3l : 3 * vl'.length ≤ compileSpaceFactor R M *
            foldrCostAt fVal fCost (z.eval OI ρ) (l.eval OI ρ) := by
          dsimp only [fVal, fCost]; rw [← hCeq]; exact Nat.mul_le_mul (by omega) hlenLe
        have hfitRevHp : Fits w (y.regs rHp + 3 * vl'.length) :=
          hSp.of_le (by simp only [fVal, fCost, Expr.costAt, Nat.mul_add] at hspY h3l ⊢; omega)
        have hfitLen : Fits w vl'.length := fits_of_bitLength_le (hfitl.1.trans (by omega))
        obtain ⟨y₆, hePost, hP⟩ := foldrB_rev_init hnext hnext1 hbelow hbddY hposY hzY hoY hfitLen
          hfitRevHp hrepl hvall hrepz hvalz hrepY loopCode (P := P)
          (Tpost := compileTimeFactor R M * foldrCostAt fVal fCost vz' vl' + 3 - 20 * vl'.length)
          (fun y₄ hbdd4 hy₄hpEq hy₄z hy₄o hext4 hy₄cur hy₄curVal hy₄acc hy₄accVal hy₄env => by
            obtain ⟨y₅, Tloop, final, heLoop, hTloop, hext5, hhp5, hwfFin, heqFin, hfitFin,
                hy₅acc, hy₅accVal⟩ :=
              foldrB_loop_ind R M hord hcompat f hu.right.right env hnext hnext1 hnext2
                (by simp only [Expr.regSlots] at h; omega) hbelow specF hwf hSp
                vl'.reverse (max (l.widthAt OI W ρ) (z.widthAt OI W ρ)) vz' y₄ hbdd4 (by omega)
                hy₄z hy₄o (Env.fits_mono ((l.le_widthAt OI W ρ).trans (le_max_left ..)) ρ hfit)
                (fun a ha => ⟨hwfl a (List.mem_reverse.1 ha),
                  Ty.fits_mono (le_max_left ..) _ _ (hfitl.2 a (List.mem_reverse.1 ha))⟩)
                hwfz (Ty.fits_mono (le_max_right ..) _ _ hfitz) hy₄cur hy₄curVal hy₄acc hy₄accVal
                hy₄env (by rw [List.reverse_reverse, hWeq]; exact hW)
                (by
                  rw [List.reverse_reverse, List.length_reverse, hy₄hpEq, hCeq]
                  simp only [Expr.costAt, Nat.mul_add] at hspY ⊢; omega)
            set y₆ := y₅.set rRes (y₅.regs sAcc)
            have hy₆hp5 : y₆.regs rHp = y₅.regs rHp := set_regs_ne (fin_ne_of_val_ne (by simp))
            refine ⟨y₆, (heLoop.seq ExecWithin.copy).mono (by
                dsimp only [fVal, fCost]
                rw [List.reverse_reverse, List.length_reverse] at hTloop; omega),
              final, (hextY.trans_frontier hext4).trans_frontier (hy₆hp5 ▸ hext5),
              by rw [hy₆hp5]; exact hhp5, hwfFin,
              SemEquiv.trans (by simpa only [List.reverse_reverse] using heqFin) hfoldEq,
              by simpa only [List.reverse_reverse, Expr.widthAt, hWeq] using hfitFin,
              by rw [hy₆hp5, show y₆.regs rRes = y₅.regs sAcc from set_regs_self]; exact hy₅acc,
              by rw [hy₆hp5, show y₆.regs rRes = y₅.regs sAcc from set_regs_self]; exact hy₅accVal⟩)
        have hT20 : 20 * vl'.length ≤ compileTimeFactor R M * foldrCostAt fVal fCost vz' vl' :=
          Nat.mul_le_mul (by omega) hlenLe
        exact ⟨y₆, hePost.mono (by dsimp only [fVal, fCost] at hT20 ⊢; rw [← hCeq]; omega), hP⟩)
  exact ⟨zEnd, v',
    heAll.mono (by simp only [fVal, fCost, Expr.costAt, Nat.mul_add, Nat.mul_one]; omega),
    hextZ, hspZ, hwfv, heqv, hfitv, hrepv, hvalv⟩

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
  induction n with
  | zero =>
    intro W' cur st _ _ hz _ hcnt _ _ hcurWf hcurFit hcurRep hcurVal _ _ _
    exact ⟨st, cur, ExecWithin.loop_exit (by simp [Cond.Holds, hz, hcnt]),
      PrefixFrame.refl le_rfl, le_rfl, hcurWf, SemEquiv.refl hcurWf, hcurFit, hcurRep, hcurVal⟩
  | succ m ih =>
    intro W' cur st hbdd hpos hz ho hcnt hfitN hfitEnv hcurWf hcurFit hcurRep hcurVal
      hrepEnv hW hSp
    have hcond : (Cond.lt rZero sCount).Holds st := by simp [Cond.Holds, hz, hcnt]
    have hfitM : Fits w m := hfitN.of_le (by omega)
    have hsub : Fits w (BinOp.sub.eval (st.regs sCount) (st.regs rOne)) := by
      simpa [BinOp.eval, hcnt, ho] using hfitM
    set st₁ := st.set sCount (BinOp.sub.eval (st.regs sCount) (st.regs rOne))
    have he1 : ExecWithin w (.op (.bin .sub sCount sCount rOne)) st st₁ 1 := (Exec.bin hsub).within
    have hst₁hp : st₁.regs rHp = st.regs rHp := set_regs_ne (hp_ne_slot _ hnext)
    have hst₁z : st₁.regs rZero = 0 := (set_regs_ne (zero_ne_slot _ hnext)).trans hz
    have hst₁o : st₁.regs rOne = 1 := (set_regs_ne (one_ne_slot _ hnext)).trans ho
    have hst₁cnt : st₁.regs sCount = m := by simp [st₁, BinOp.eval, hcnt, ho]
    have hst₁st : st₁.regs sState = st.regs sState :=
      set_regs_ne (slotReg_ne_of_ne hnext1 hnext (by omega))
    have hbelowS : (RegEnv.cons (t := s) sState env).Below (next + 2) := by
      intro _ v
      cases v with
      | zero => exact ⟨next + 1, hnext1, by omega, rfl⟩
      | succ v =>
        obtain ⟨k, hk, hlt, heq⟩ := hbelow v
        exact ⟨k, hk, by omega, heq⟩
    have hrep₁ : EnvRep OI keyOrd (BRep w) (st₁.regs rHp) st₁.mem (RegEnv.cons sState env)
        st₁.regs (.cons cur ρ) :=
      EnvRep.cons (by rw [hst₁hp, hst₁st]; exact hcurRep) (by rw [hst₁hp, hst₁st]; exact hcurVal)
        (hst₁hp ▸ hrepEnv.set_slot hbelow hnext le_rfl _)
    have hWstep : sW W' cur ≤ w := by
      simp only [whileWidthAt] at hW
      cases hval : sVal cur with
      | none => rw [hval] at hW; exact hW
      | some nextSpec =>
        rw [hval] at hW
        exact (le_whileWidthAt (fun W'' a => step.le_widthAt OI W'' (.cons a ρ)) m _ _).trans hW
    have hSpStep : Fits w (st₁.regs rHp + compileSpaceFactor R M * sCost cur) :=
      hSp.of_le (by rw [hst₁hp]; simp only [whileCostAt, Nat.mul_add]; omega)
    obtain ⟨st₂, optNext, he2, hext2, hsp2, hwfOpt, heqOpt, hfitOpt, hrepOpt, hvalOpt⟩ :=
      specStep w W' st₁ (.cons cur ρ) hbelowS (he1.bounded hbdd) (by omega) hst₁z hst₁o
        ⟨hcurWf, hwf⟩ ⟨hcurFit, hfitEnv⟩ hrep₁ hWstep hSpStep
    obtain ⟨hbdd2, hz2, ho2, hrep2, hslots2⟩ :=
      compileExpr_post R M hbelowS (he1.bounded hbdd) hst₁z hst₁o he2 hext2 hrep₁
    have hext2' : PrefixFrame (st.regs rHp) (st.regs rHp) (st₂.regs rHp) st.mem st₂.mem := by
      rw [← hst₁hp]; exact hext2
    have hst₂cnt : st₂.regs sCount = m := (hslots2 next hnext (by omega)).trans hst₁cnt
    cases optNext with
    | none =>
      have hnone : sVal cur = none := by
        rcases heqOpt with ⟨_, h2⟩ | ⟨_, _, h1, _, _⟩
        · exact h2
        · exact nomatch h1
      have hres0 : st₂.regs rRes = 0 := hrepOpt
      set st₃ := st₂.set sCount 0
      have hhp3 : st₃.regs rHp = st₂.regs rHp := set_regs_ne (hp_ne_slot _ hnext)
      have hz3 : st₃.regs rZero = 0 := (set_regs_ne (zero_ne_slot _ hnext)).trans hz2
      have hst3 : st₃.regs sState = st₂.regs sState :=
        set_regs_ne (slotReg_ne_of_ne hnext1 hnext (by omega))
      have heBody : ExecWithin w (ram[
          sCount ← sCount - rOne;
          ⟪compileExpr R M step hus (RegEnv.cons sState env) (next + 2) hs⟫;
          if rRes = rZero then [ sCount ← #0 ] else [ sState ← *rRes ] ])
          st st₃ (1 + (compileTimeFactor R M * sCost cur + 2)) :=
        he1.seq (he2.seq (ExecWithin.branch_pos
          (by simp [Cond.Holds, hres0, hz2]) (ExecWithin.const (d := sCount) (fits_zero w))))
      have heLoop := ExecWithin.loop_once hcond heBody (by simp [Cond.Holds, hz3, st₃])
      refine ⟨st₃, cur, heLoop.mono (by
          simp only [whileCostAt, hnone, Nat.add_zero, Nat.mul_add, Nat.mul_one]; omega),
        hhp3 ▸ hext2',
        by
          rw [hhp3]
          simp only [sVal, sCost, whileCostAt, hnone, Nat.add_zero, Nat.mul_add, Nat.mul_one] at *
          omega,
        hcurWf, by simp only [whileEval, hnone]; exact SemEquiv.refl hcurWf,
        by
          simp only [whileWidthAt, hnone]
          exact Ty.fits_mono (step.le_widthAt OI W' (.cons cur ρ)) _ _ hcurFit,
        by rw [hhp3, hst3]; exact (hrep2 .zero).1,
        by rw [hhp3, hst3]; exact (hrep2 .zero).2⟩
    | some cur' =>
      obtain ⟨nextSpec, hsome, heqNext⟩ : ∃ nextSpec, step.eval OI (.cons cur ρ) = some nextSpec ∧
          SemEquiv OI keyOrd s cur' nextSpec := by
        rcases heqOpt with ⟨h1, _⟩ | ⟨a, b, h1, h2, hab⟩
        · exact nomatch h1
        · cases h1; exact ⟨b, h2, hab⟩
      have hresNe : st₂.regs rRes ≠ 0 := by obtain ⟨hposR, _⟩ := hrepOpt; omega
      obtain ⟨heLoad, hcur'Rep⟩ := ValRep.load_some (BRep := BRep w) sState rRes st₂ hrepOpt
      set st₃ := st₂.set sState (st₂.mem (st₂.regs rRes))
      have hhp3 : st₃.regs rHp = st₂.regs rHp := set_regs_ne (hp_ne_slot _ hnext1)
      have hz3 : st₃.regs rZero = 0 := (set_regs_ne (zero_ne_slot _ hnext1)).trans hz2
      have ho3 : st₃.regs rOne = 1 := (set_regs_ne (one_ne_slot _ hnext1)).trans ho2
      have hcnt3 : st₃.regs sCount = m :=
        (set_regs_ne (slotReg_ne_of_ne hnext hnext1 (by omega))).trans hst₂cnt
      have hwfCur' : WellFormedVal OI keyOrd s cur' := hwfOpt cur' rfl
      have hwfSpec : WellFormedVal OI keyOrd s nextSpec :=
        Expr.eval_wellFormed hord hcompat step hus (ρ := .cons cur ρ) ⟨hcurWf, hwf⟩ nextSpec hsome
      obtain ⟨hWcong, hCcong, hEcong⟩ :=
        whileB_congr hord hcompat step hus hwf m (sW W' cur) hwfCur' hwfSpec heqNext
      have henv2 : EnvRep OI keyOrd (BRep w) (st₂.regs rHp) st₂.mem env st₂.regs ρ :=
        fun v => hrep2 (.succ v)
      obtain ⟨y, final, heTail, hextT, hspT, hwfFin, heqFin, hfitFin, hyRep, hyVal⟩ :=
        ih (sW W' cur) cur' st₃ (heLoad.within.bounded hbdd2) (by have := hext2'.le; omega)
          hz3 ho3 hcnt3 hfitM (Env.fits_mono (step.le_widthAt OI W' (.cons cur ρ)) ρ hfitEnv)
          hwfCur' hfitOpt (by rw [hhp3, set_regs_self]; exact hcur'Rep)
          (by rw [hhp3, set_regs_self]; exact hvalOpt)
          (hhp3 ▸ henv2.set_slot hbelow hnext1 (by omega) _)
          (by
            dsimp only [sVal, sW] at hW hWcong ⊢
            rw [hWcong]; simpa only [whileWidthAt, hsome] using hW)
          (hSp.of_le (by
            dsimp only [sVal, sCost] at hsp2 hCcong ⊢
            rw [hhp3, hCcong]; simp only [whileCostAt, hsome, Nat.mul_add, Nat.mul_one]; omega))
      have heBody : ExecWithin w (ram[
          sCount ← sCount - rOne;
          ⟪compileExpr R M step hus (RegEnv.cons sState env) (next + 2) hs⟫;
          if rRes = rZero then [ sCount ← #0 ] else [ sState ← *rRes ] ])
          st st₃ (1 + (compileTimeFactor R M * sCost cur + 3)) :=
        he1.seq (he2.seq (ExecWithin.branch_neg
          (by simp [Cond.Holds, hresNe, hz2]) heLoad.within))
      refine ⟨y, final, (ExecWithin.loop_iter hcond heBody heTail).mono (by
          dsimp only [sVal, sCost] at hCcong ⊢; rw [hCcong]
          simp only [whileCostAt, hsome, Nat.mul_add, Nat.mul_one]; omega),
        (hhp3 ▸ hext2').trans_frontier hextT,
        by
          dsimp only [sVal, sCost] at hspT hsp2 hCcong ⊢
          rw [hhp3, hCcong] at hspT; simp only [whileCostAt, hsome, Nat.mul_add]; omega,
        hwfFin, by dsimp only [sVal]; simp only [whileEval, hsome]; exact heqFin.trans hEcong,
        by
          dsimp only [sVal, sW] at hWcong hfitFin ⊢
          simp only [whileWidthAt, hsome, ← hWcong]; exact hfitFin,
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
  let sCount := slotReg (rOp := rOp) (rMap := rMap) next hnext
  let sState := slotReg (rOp := rOp) (rMap := rMap) (next + 1) hnext1
  let sVal := fun a => step.eval OI (.cons a ρ)
  let sCost := fun a => step.costAt OI (.cons a ρ)
  let sW := fun W' a => step.widthAt OI W' (.cons a ρ)
  have hW0 : max (b.widthAt OI W ρ) (init.widthAt OI W ρ) ≤ w :=
    (le_whileWidthAt (fun W' a => step.le_widthAt OI W' (.cons a ρ)) _ _ _).trans hW
  obtain ⟨z, heAll, ⟨v', hextZ, hspZ, hwfv, heqv, hfitv, hrepv, hvalv⟩⟩ :=
    eval_two_seq_cont R M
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
      (P := fun st => ∃ v',
        PrefixFrame (x.regs rHp) (x.regs rHp) (st.regs rHp) x.mem st.mem ∧
        st.regs rHp ≤ x.regs rHp + compileSpaceFactor R M * (Expr.whileB b init step).costAt OI ρ ∧
        WellFormedVal OI keyOrd s v' ∧
        SemEquiv OI keyOrd s v' ((Expr.whileB b init step).eval OI ρ) ∧
        s.Fits S ((Expr.whileB b init step).widthAt OI W ρ) v' ∧
        ValRep (BRep w) (st.regs rHp) st.mem s v' (st.regs rRes) ∧
        ValMapValid OI keyOrd (BRep w) (st.regs rHp) st.mem s v' (st.regs rRes))
      hbdd hpos hz ho hwf hfit hrep (by omega) (by omega)
      (hSp.of_le (by simp only [Expr.costAt, Nat.mul_add]; omega))
      (fun y vn' vinit' hbddY hposY hzY hoY hextY hspY _ hwfInit heqB heqInit _ hfitInit
          hrepB _ hrepInit hvalInit hrepY => by
        dsimp only [SemEquiv] at heqB
        set y₁ := y.set sState (y.regs rRes)
        have hy₁hp : y₁.regs rHp = y.regs rHp := set_regs_ne (hp_ne_slot _ hnext1)
        have hy₁z : y₁.regs rZero = 0 := (set_regs_ne (zero_ne_slot _ hnext1)).trans hzY
        have hy₁o : y₁.regs rOne = 1 := (set_regs_ne (one_ne_slot _ hnext1)).trans hoY
        have hy₁cnt : y₁.regs sCount = vn' :=
          (set_regs_ne (slotReg_ne_of_ne hnext hnext1 (by omega))).trans hrepB.1
        have hwfSpec : WellFormedVal OI keyOrd s (init.eval OI ρ) :=
          Expr.eval_wellFormed hord hcompat init hu.right.left hwf
        obtain ⟨hWcong, hCcong, hEcong⟩ :=
          whileB_congr hord hcompat step hu.right.right hwf (b.eval OI ρ)
            (max (b.widthAt OI W ρ) (init.widthAt OI W ρ)) hwfInit hwfSpec heqInit
        obtain ⟨y₂, final, heLoop, hextL, hspL, hwfFin, heqFin, hfitFin, hy₂Rep, hy₂Val⟩ :=
          whileB_loop_ind R M hord hcompat step hu.right.right env hnext hnext1
            (by simp only [Expr.regSlots] at h; omega) hbelow specStep hwf vn'
            (max (b.widthAt OI W ρ) (init.widthAt OI W ρ)) vinit' y₁
            (hbddY.set (hbddY.1 rRes)) (hy₁hp ▸ hposY) hy₁z hy₁o hy₁cnt hrepB.2
            (Env.fits_mono ((b.le_widthAt OI W ρ).trans (le_max_left ..)) ρ hfit)
            hwfInit (Ty.fits_mono (le_max_right ..) _ _ hfitInit)
            (by rw [hy₁hp, set_regs_self]; exact hrepInit)
            (by rw [hy₁hp, set_regs_self]; exact hvalInit)
            (hy₁hp ▸ hrepY.set_slot hbelow hnext1 (by omega) _)
            (by rw [heqB, hWcong]; exact hW)
            (hSp.of_le (by
              rw [hy₁hp, heqB, hCcong]; simp only [Expr.costAt, Nat.mul_add] at hspY ⊢; omega))
        set y₃ := y₂.set rRes (y₂.regs sState)
        have hy₃hp2 : y₃.regs rHp = y₂.regs rHp := set_regs_ne (fin_ne_of_val_ne (by simp))
        refine ⟨y₃, (ExecWithin.copy.seq (heLoop.seq ExecWithin.copy)).mono (by
            dsimp only [sVal, sCost]; rw [heqB, hCcong]; omega),
          final, hextY.trans_frontier (by rw [← hy₁hp, hy₃hp2]; exact hextL),
          by
            rw [hy₃hp2]; rw [hy₁hp, heqB, hCcong] at hspL
            simp only [Expr.costAt, Nat.mul_add] at hspY ⊢; omega,
          hwfFin, SemEquiv.trans (by simpa only [heqB] using heqFin) hEcong,
          by simpa only [heqB, Expr.widthAt, hWcong] using hfitFin,
          by rw [hy₃hp2, show y₃.regs rRes = y₂.regs sState from set_regs_self]; exact hy₂Rep,
          by rw [hy₃hp2, show y₃.regs rRes = y₂.regs sState from set_regs_self]; exact hy₂Val⟩)
  exact ⟨z, v',
    heAll.mono (by simp only [sVal, sCost, Expr.costAt, Nat.mul_add, Nat.mul_one]; omega),
    hextZ, hspZ, hwfv, heqv, hfitv, hrepv, hvalv⟩

end LoopLemmas

end Cslib.Computability.CostedIR
