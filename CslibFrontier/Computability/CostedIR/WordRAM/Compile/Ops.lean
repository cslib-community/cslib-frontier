/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.CostedIR.WordRAM.Compile.Core

/-!
# Per-constructor compiler proofs for non-loop `CostedIR.Expr` operations

Proves `CompileSpec` for every non-loop constructor of `CostedIR.Expr` other than `Expr.add`
(which is proved in `CslibFrontier.Computability.CostedIR.WordRAM.Compile.Core`):
variables and literals, arithmetic, comparisons and booleans, conditionals, products, sums,
options, local bindings, atomic operations, `O(1)` list constructors and length, and persistent
map lookup/update (`mGet`/`mSet`).

## Main results

- `compile_var`, `compile_unit`, `compile_bool`, `compile_nat`, `compile_none`, `compile_nil`,
  `compile_mEmpty`: leaves and literals.
- `compile_sub`, `compile_mulK`, `compile_divK`, `compile_modK`: arithmetic operations.
- `compile_lt`, `compile_eqN`, `compile_not`, `compile_and`, `compile_ite`: comparisons,
  booleans, and conditionals.
- `compile_pair`, `compile_fst`, `compile_snd`, `compile_inl`, `compile_inr`, `compile_some`:
  algebraic constructors and projections.
- `compile_caseOpt`, `compile_caseSum`, `compile_caseList`, `compile_letE`: pattern matches and
  `let`-bindings.
- `compile_op`, `compile_cons`, `compile_len`, `compile_mGet`, `compile_mSet`: atomic operations,
  `O(1)` list cons/length, and persistent map lookup/update.
-/

public section

namespace Cslib.Computability.CostedIR

open Cslib Cslib.WordRAM

section OpsLemmas

variable {B : Type} {S : SortInterp B} {O : OpSig B} {OI : OpsInterp S O}
  {BRep : ∀ w, BaseRepr S w} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
  {rOp rMap totalSlots : ℕ}
  (R : UniformOpsRealization OI BRep rOp) (M : MapOpsRealization OI BRep keyOrd rMap)

/-! ## Private Helpers -/

private theorem envWellFormed_get :
    ∀ {Γ : List (Ty B)} {t : Ty B} (ρ : Env S Γ) (v : Var Γ t),
      EnvWellFormed OI keyOrd ρ → WellFormedVal OI keyOrd t (ρ.get v)
  | _, _, .cons _ _, .zero, h => h.1
  | _, _, .cons _ ρ, .succ v, h => envWellFormed_get ρ v h.2

private theorem set_regs_self {r : ℕ} (x : Data r) (d : Fin r) (v : ℕ) :
    (x.set d v).regs d = v := by
  simp only [Data.set_regs, Function.update_self]

private theorem set_regs_of_ne {r : ℕ} (x : Data r) {d j : Fin r} (h : j ≠ d) (v : ℕ) :
    (x.set d v).regs j = x.regs j := by
  simp only [Data.set_regs]
  exact Function.update_of_ne h v x.regs

private theorem exec_const_res {w : ℕ} (x : Data (totalRegs rOp rMap totalSlots))
    {c : ℕ} (hc : Fits w c) :
    let y := x.set rRes c
    ExecWithin (B := .standard) w (ram[ rRes ← #c ]) x y 1 ∧
      y.regs rHp = x.regs rHp ∧ y.regs rRes = c ∧ y.mem = x.mem :=
  ⟨ExecWithin.const hc, set_regs_of_ne x (fin_ne_of_val_ne (by simp)) c, set_regs_self x rRes c,
    rfl⟩

private theorem exec_bool_branch {w : ℕ} (y : Data (totalRegs rOp rMap totalSlots))
    (cond : Cond (totalRegs rOp rMap totalSlots)) (b : Bool)
    (hcond : cond.Holds y ↔ b = true) (hfit1 : Fits w 1) :
    ∃ z, ExecWithin (B := .standard) w
        (Code.branch cond (ram[ rRes ← #1 ]) (ram[ rRes ← #0 ])) y z 3 ∧
      z.regs rHp = y.regs rHp ∧ z.regs rRes = (if b then 1 else 0) ∧ z.mem = y.mem := by
  cases b with
  | true =>
    exact ⟨y.set rRes 1, (ExecWithin.branch_pos (hcond.2 rfl) (ExecWithin.const hfit1)).mono
      (by omega), set_regs_of_ne y (fin_ne_of_val_ne (by simp)) 1, set_regs_self y rRes 1, rfl⟩
  | false =>
    exact ⟨y.set rRes 0, (ExecWithin.branch_neg (fun hc => Bool.false_ne_true (hcond.1 hc))
      (ExecWithin.const (fits_zero w))).mono (by omega),
      set_regs_of_ne y (fin_ne_of_val_ne (by simp)) 0, set_regs_self y rRes 0, rfl⟩

private theorem exec_natK_post {w : ℕ} (y : Data (totalRegs rOp rMap totalSlots))
    (k : ℕ) (f : BinOp) (lhs rhs : Fin (totalRegs rOp rMap totalSlots)) (hk : Fits w k)
    (hbin : Fits w (f.eval ((y.set rTmp0 k).regs lhs) ((y.set rTmp0 k).regs rhs))) :
    let y₁ := y.set rTmp0 k
    let z := y₁.set rRes (f.eval (y₁.regs lhs) (y₁.regs rhs))
    ExecWithin (B := .standard) w (ram[ rTmp0 ← #k; ⟪.op (.bin f rRes lhs rhs)⟫ ]) y z 2 ∧
      z.regs rHp = y.regs rHp ∧ z.regs rRes = f.eval (y₁.regs lhs) (y₁.regs rhs) ∧
      z.mem = y.mem := by
  intro y₁ z
  have hy₁Hp : y₁.regs rHp = y.regs rHp := set_regs_of_ne y (fin_ne_of_val_ne (by simp)) k
  have hzHp : z.regs rHp = y.regs rHp :=
    (set_regs_of_ne y₁ (fin_ne_of_val_ne (by simp)) _).trans hy₁Hp
  exact ⟨(ExecWithin.const hk).seq (ExecWithin.bin hbin), hzHp, set_regs_self y₁ rRes _, rfl⟩

private theorem run_bound_body (hord : LawfulMapEqFamily OI keyOrd)
    (hcompat : OpsMapCompatible OI keyOrd)
    {Γ : List (Ty B)} {t u : Ty B} (body : Expr O (t :: Γ) u) (hub : UsesKeyOrd keyOrd body)
    {env : RegEnv Γ (totalRegs rOp rMap totalSlots)} {next : ℕ}
    (hnext : next < totalSlots) (hB : next + 1 + body.regSlots ≤ totalSlots)
    (specB : CompileSpec R M body hub (RegEnv.cons (slotReg next hnext) env) (next + 1) hB)
    {w W W₁ ce : ℕ} {x y : Data (totalRegs rOp rMap totalSlots)} {ρ : Env S Γ}
    {ve' ve : t.denote S} (hbelow : env.Below next)
    (hbdd : y.Bounded w) (hpos : 1 ≤ x.regs rHp) (hz : y.regs rZero = 0) (ho : y.regs rOne = 1)
    (hext1 : PrefixFrame (x.regs rHp) (x.regs rHp) (y.regs rHp) x.mem y.mem)
    (hsp1 : y.regs rHp ≤ x.regs rHp + compileSpaceFactor R M * ce)
    (hwf : EnvWellFormed OI keyOrd ρ) (hfit : Env.Fits S W ρ) (hWle : W ≤ W₁)
    (hwf' : WellFormedVal OI keyOrd t ve') (hwfV : WellFormedVal OI keyOrd t ve)
    (heqV : SemEquiv OI keyOrd t ve' ve) (hfitV : t.Fits S W₁ ve')
    (hs0 : ValRep (BRep w) (y.regs rHp) y.mem t ve' (y.regs (slotReg next hnext)))
    (hs0Val : ValMapValid OI keyOrd (BRep w) (y.regs rHp) y.mem t ve'
      (y.regs (slotReg next hnext)))
    (hrep : EnvRep OI keyOrd (BRep w) (y.regs rHp) y.mem env y.regs ρ)
    (hW : body.widthAt OI W₁ (.cons ve ρ) ≤ w)
    (hSp : Fits w (x.regs rHp + compileSpaceFactor R M * (ce + body.costAt OI (.cons ve ρ) + 1))) :
    ∃ z v',
      ExecWithin w
          (compileExpr R M body hub (RegEnv.cons (slotReg next hnext) env) (next + 1) hB)
          y z (compileTimeFactor R M * body.costAt OI (.cons ve ρ)) ∧
      PrefixFrame (x.regs rHp) (x.regs rHp) (z.regs rHp) x.mem z.mem ∧
      z.regs rHp ≤ x.regs rHp + compileSpaceFactor R M * (ce + body.costAt OI (.cons ve ρ) + 1) ∧
      WellFormedVal OI keyOrd u v' ∧
      SemEquiv OI keyOrd u v' (body.eval OI (.cons ve ρ)) ∧
      u.Fits S (body.widthAt OI W₁ (.cons ve ρ)) v' ∧
      ValRep (BRep w) (z.regs rHp) z.mem u v' (z.regs rRes) ∧
      ValMapValid OI keyOrd (BRep w) (z.regs rHp) z.mem u v' (z.regs rRes) := by
  have hcostEq : body.costAt OI (.cons ve' ρ) = body.costAt OI (.cons ve ρ) :=
    Expr.costAt_congr_envEquiv hord hcompat body hub ⟨hwf', hwf⟩ ⟨hwfV, hwf⟩
      ⟨heqV, EnvEquiv.refl hwf⟩
  have hwidthEq : body.widthAt OI W₁ (.cons ve' ρ) = body.widthAt OI W₁ (.cons ve ρ) :=
    Expr.widthAt_congr_envEquiv hord hcompat body hub W₁ ⟨hwf', hwf⟩ ⟨hwfV, hwf⟩
      ⟨heqV, EnvEquiv.refl hwf⟩
  have hevalEq : SemEquiv OI keyOrd u (body.eval OI (.cons ve' ρ)) (body.eval OI (.cons ve ρ)) :=
    Expr.eval_congr_envEquiv hord hcompat body hub ⟨hwf', hwf⟩ ⟨hwfV, hwf⟩
      ⟨heqV, EnvEquiv.refl hwf⟩
  have hposY : 1 ≤ y.regs rHp := hpos.trans hext1.le
  obtain ⟨z, v', hez, hext2, hsp2, hwfz, heqz, hfitz, hrepz, hvalz⟩ :=
    specB w W₁ y (.cons ve' ρ) (hbelow.cons hnext) hbdd hposY hz ho ⟨hwf', hwf⟩
      ⟨hfitV, Env.fits_mono hWle ρ hfit⟩ (EnvRep.cons hs0 hs0Val hrep)
      (hwidthEq.trans_le hW)
      (hSp.of_le (by rw [hcostEq, Nat.mul_add, Nat.mul_add]; omega))
  refine ⟨z, v', hcostEq ▸ hez, hext1.trans_frontier hext2,
    by rw [hcostEq] at hsp2; rw [Nat.mul_add, Nat.mul_add]; omega, hwfz,
    heqz.trans hevalEq, hwidthEq ▸ hfitz, hrepz, hvalz⟩

/-! ## 1. Variables and Literals -/

/-- Compiled `.var` satisfies `CompileSpec`. -/
theorem compile_var {Γ : List (Ty B)} {t : Ty B} (v : Var Γ t)
    (hu : UsesKeyOrd keyOrd (.var v)) (env : RegEnv Γ (totalRegs rOp rMap totalSlots))
    (next : ℕ) (h : next + (Expr.var v).regSlots ≤ totalSlots) :
    CompileSpec R M (.var v) hu env next h := by
  intro w W x ρ _ _ _ _ _ hwf hfit hrep _ _
  have hT : 64 ≤ compileTimeFactor R M := le_max_left ..
  set y := x.set rRes (x.regs (env.get v))
  have hyHp : y.regs rHp = x.regs rHp := set_regs_of_ne x (fin_ne_of_val_ne (by simp)) _
  have hwfV := envWellFormed_get ρ v hwf
  refine ⟨y, ρ.get v, ExecWithin.copy.mono (by simp only [Expr.costAt]; omega),
    hyHp ▸ PrefixFrame.refl le_rfl, by rw [hyHp]; omega, hwfV, SemEquiv.refl hwfV,
    Env.fits_get ρ v hfit, ?_, ?_⟩
  · rw [hyHp, set_regs_self]; exact (hrep v).1
  · rw [hyHp, set_regs_self]; exact (hrep v).2

/-- Compiled `.unit` satisfies `CompileSpec`. -/
theorem compile_unit {Γ : List (Ty B)} (hu : UsesKeyOrd keyOrd (Expr.unit (Γ := Γ)))
    (env : RegEnv Γ (totalRegs rOp rMap totalSlots)) (next : ℕ)
    (h : next + (Expr.unit (Γ := Γ)).regSlots ≤ totalSlots) :
    CompileSpec R M .unit hu env next h := by
  intro w W x ρ _ _ _ _ _ _ _ _ _ _
  have hT : 64 ≤ compileTimeFactor R M := le_max_left ..
  obtain ⟨he, hyHp, hyRes, hyMem⟩ := exec_const_res x (fits_zero w)
  exact ⟨x.set rRes 0, (), he.mono (by simp only [Expr.costAt]; omega),
    hyHp ▸ hyMem ▸ PrefixFrame.refl le_rfl, by rw [hyHp]; omega,
    trivial, trivial, trivial, hyRes, trivial⟩

/-- Compiled `.bool` satisfies `CompileSpec`. -/
theorem compile_bool {Γ : List (Ty B)} (b : Bool) (hu : UsesKeyOrd keyOrd (Expr.bool (Γ := Γ) b))
    (env : RegEnv Γ (totalRegs rOp rMap totalSlots)) (next : ℕ)
    (h : next + (Expr.bool (Γ := Γ) b).regSlots ≤ totalSlots) :
    CompileSpec R M (.bool b) hu env next h := by
  intro w W x ρ _ hbdd _ _ ho _ _ _ _ _
  have hT : 64 ≤ compileTimeFactor R M := le_max_left ..
  have hfitB : Fits w (if b then 1 else 0) := by
    cases b
    · exact fits_zero w
    · simpa only [↓reduceIte, ← ho] using hbdd.1 rOne
  obtain ⟨he, hyHp, hyRes, hyMem⟩ := exec_const_res x hfitB
  exact ⟨x.set rRes (if b then 1 else 0), b, he.mono (by simp only [Expr.costAt]; omega),
    hyHp ▸ hyMem ▸ PrefixFrame.refl le_rfl, by rw [hyHp]; omega,
    trivial, rfl, trivial, hyRes, trivial⟩

/-- Compiled `.nat` satisfies `CompileSpec`. -/
theorem compile_nat {Γ : List (Ty B)} (n : ℕ) (hu : UsesKeyOrd keyOrd (Expr.nat (Γ := Γ) n))
    (env : RegEnv Γ (totalRegs rOp rMap totalSlots)) (next : ℕ)
    (h : next + (Expr.nat (Γ := Γ) n).regSlots ≤ totalSlots) :
    CompileSpec R M (.nat n) hu env next h := by
  intro w W x ρ _ _ _ _ _ _ _ _ hW _
  have hT : 64 ≤ compileTimeFactor R M := le_max_left ..
  have hbl : 1 ≤ RAM.bitLength n := RAM.one_le_bitLength n
  have hfitN : Fits w n := fits_of_bitLength_le (by simp only [Expr.widthAt] at hW; omega)
  obtain ⟨he, hyHp, hyRes, hyMem⟩ := exec_const_res x hfitN
  exact ⟨x.set rRes n, n, he.mono (by simp only [Expr.costAt]; nlinarith),
    hyHp ▸ hyMem ▸ PrefixFrame.refl le_rfl, by rw [hyHp]; omega, trivial, rfl,
    le_max_right W (RAM.bitLength n), ⟨hyRes, hfitN⟩, trivial⟩

/-- Compiled `.none` satisfies `CompileSpec`. -/
theorem compile_none {Γ : List (Ty B)} {t : Ty B}
    (hu : UsesKeyOrd keyOrd (Expr.none (Γ := Γ) (t := t)))
    (env : RegEnv Γ (totalRegs rOp rMap totalSlots)) (next : ℕ)
    (h : next + (Expr.none (Γ := Γ) (t := t)).regSlots ≤ totalSlots) :
    CompileSpec R M .none hu env next h := by
  intro w W x ρ _ _ _ _ _ _ _ _ _ _
  have hT : 64 ≤ compileTimeFactor R M := le_max_left ..
  obtain ⟨he, hyHp, hyRes, hyMem⟩ := exec_const_res x (fits_zero w)
  exact ⟨x.set rRes 0, none, he.mono (by simp only [Expr.costAt]; omega),
    hyHp ▸ hyMem ▸ PrefixFrame.refl le_rfl, by rw [hyHp]; omega,
    nofun, Or.inl ⟨rfl, rfl⟩, trivial, hyRes, trivial⟩

/-- Compiled `.nil` satisfies `CompileSpec`. -/
theorem compile_nil {Γ : List (Ty B)} {t : Ty B}
    (hu : UsesKeyOrd keyOrd (Expr.nil (Γ := Γ) (t := t)))
    (env : RegEnv Γ (totalRegs rOp rMap totalSlots)) (next : ℕ)
    (h : next + (Expr.nil (Γ := Γ) (t := t)).regSlots ≤ totalSlots) :
    CompileSpec R M .nil hu env next h := by
  intro w W x ρ _ _ _ _ _ _ _ _ _ _
  have hT : 64 ≤ compileTimeFactor R M := le_max_left ..
  obtain ⟨he, hyHp, hyRes, hyMem⟩ := exec_const_res x (fits_zero w)
  refine ⟨x.set rRes 0, [], he.mono (by simp only [Expr.costAt]; omega),
    hyHp ▸ hyMem ▸ PrefixFrame.refl le_rfl, by rw [hyHp]; omega, nofun, .nil,
    ⟨by simp [Expr.widthAt, RAM.bitLength], nofun⟩, ?_, trivial⟩
  simpa only [ValRep, hyRes] using ListRep.nil

/-- Compiled `.mEmpty` satisfies `CompileSpec`. -/
theorem compile_mEmpty {Γ : List (Ty B)} {cap : ℕ} {k v : Ty B}
    (hu : UsesKeyOrd keyOrd (Expr.mEmpty (Γ := Γ) (cap := cap) (k := k) (v := v)))
    (env : RegEnv Γ (totalRegs rOp rMap totalSlots)) (next : ℕ)
    (h : next + (Expr.mEmpty (Γ := Γ) (cap := cap) (k := k) (v := v)).regSlots ≤ totalSlots) :
    CompileSpec R M .mEmpty hu env next h := by
  intro w W x ρ _ _ _ _ _ _ _ _ _ _
  have hT : 64 ≤ compileTimeFactor R M := le_max_left ..
  obtain ⟨ko, hko⟩ := Option.isSome_iff_exists.1 hu.1
  obtain ⟨he, hyHp, hyRes, hyMem⟩ := exec_const_res x (fits_zero w)
  refine ⟨x.set rRes 0, [], he.mono (by simp only [Expr.costAt]; omega),
    hyHp ▸ hyMem ▸ PrefixFrame.refl le_rfl, by rw [hyHp]; omega,
    ⟨ko, hko, Nat.zero_le _, .nil⟩, ⟨ko, hko, fun _ => rfl⟩,
    ⟨by simp [Expr.widthAt, RAM.bitLength], nofun⟩, ⟨Nat.zero_le _, .nil, 0, ?_⟩, ?_⟩
  · simpa only [hyRes] using MapTreeRep.nil
  · simpa only [hyRes] using ValMapValid.mEmpty hko

/-! ## 2. Arithmetic Operations -/

/-- Compiled `.sub` satisfies `CompileSpec`. -/
theorem compile_sub {Γ : List (Ty B)} (a b : Expr O Γ .nat) (hu : UsesKeyOrd keyOrd (.sub a b))
    (env : RegEnv Γ (totalRegs rOp rMap totalSlots)) (next : ℕ)
    (h : next + (Expr.sub a b).regSlots ≤ totalSlots)
    (specA : CompileSpec R M a hu.left env next (by simp only [Expr.regSlots] at h; omega))
    (specB : CompileSpec R M b hu.right env (next + 1) (by simp only [Expr.regSlots] at h; omega)) :
    CompileSpec R M (.sub a b) hu env next h := by
  intro w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep hW hSp
  have hnext : next < totalSlots := by simp only [Expr.regSlots] at h; omega
  have hT : 64 ≤ compileTimeFactor R M := le_max_left ..
  let s0 : Fin (totalRegs rOp rMap totalSlots) := slotReg next hnext
  obtain ⟨z, he, hzP⟩ := eval_two_seq_cont R M (Tpost := 1) hnext hbelow specA specB
    (ram[ rRes ← s0 - rRes ])
    (P := fun z => PrefixFrame (x.regs rHp) (x.regs rHp) (z.regs rHp) x.mem z.mem ∧
      z.regs rHp ≤ x.regs rHp + compileSpaceFactor R M * (Expr.sub a b).costAt OI ρ ∧
      (Ty.nat).Fits S ((Expr.sub a b).widthAt OI W ρ) ((Expr.sub a b).eval OI ρ) ∧
      ValRep (BRep w) (z.regs rHp) z.mem .nat ((Expr.sub a b).eval OI ρ) (z.regs rRes))
    hbdd hpos hz ho hwf hfit hrep
    (by simp only [Expr.widthAt] at hW; omega) (by simp only [Expr.widthAt] at hW; omega)
    (hSp.of_le (by simp only [Expr.costAt, Nat.mul_add]; omega))
    (fun y va vb _ _ _ _ hext hsp _ _ heqa heqb hfita _ hrepa _ hrepb _ _ => by
      have hsubFit : (Ty.nat).Fits S ((Expr.sub a b).widthAt OI W ρ) (va - vb) :=
        (RAM.bitLength_mono (Nat.sub_le va vb)).trans (hfita.trans (le_max_left ..))
      have hbin : Fits w (BinOp.sub.eval (y.regs (slotReg next hnext)) (y.regs rRes)) := by
        rw [BinOp.eval, hrepa.1, hrepb.1]; exact fits_of_bitLength_le (hsubFit.trans hW)
      set z := y.set rRes (BinOp.sub.eval (y.regs (slotReg next hnext)) (y.regs rRes))
      have hzHp : z.regs rHp = y.regs rHp := set_regs_of_ne y (fin_ne_of_val_ne (by simp)) _
      dsimp only [SemEquiv] at heqa heqb
      subst heqa; subst heqb
      refine ⟨z, (Exec.bin (f := .sub) (d := rRes) hbin).within, hzHp ▸ hext,
        by rw [hzHp]; simp only [Expr.costAt, Nat.mul_add] at hsp ⊢; omega,
        by simpa only [Expr.eval] using hsubFit,
        ⟨by simp [z, BinOp.eval, hrepa.1, hrepb.1, Expr.eval],
          by simpa [BinOp.eval, hrepa.1, hrepb.1, Expr.eval] using hbin⟩⟩)
  exact ⟨z, (Expr.sub a b).eval OI ρ,
    he.mono (by simp only [Expr.costAt, Nat.mul_add]; omega),
    hzP.1, hzP.2.1, trivial, rfl, hzP.2.2.1, hzP.2.2.2, trivial⟩

/-- Compiled `.mulK` satisfies `CompileSpec`. -/
theorem compile_mulK {Γ : List (Ty B)} (k : ℕ) (a : Expr O Γ .nat)
    (hu : UsesKeyOrd keyOrd (.mulK k a)) (env : RegEnv Γ (totalRegs rOp rMap totalSlots))
    (next : ℕ) (h : next + (Expr.mulK k a).regSlots ≤ totalSlots)
    (specA : CompileSpec R M a hu env next (by simpa [Expr.regSlots] using h)) :
    CompileSpec R M (.mulK k a) hu env next h := by
  intro w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep hW hSp
  have hT : 64 ≤ compileTimeFactor R M := le_max_left ..
  have hbl : 1 ≤ RAM.bitLength k := RAM.one_le_bitLength k
  obtain ⟨y, va, he1, hext1, hsp1, _, heqa, _, hrepa, _⟩ :=
    specA w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep
      (by simp only [Expr.widthAt] at hW; omega)
      (hSp.of_le (by simp only [Expr.costAt, Nat.mul_add]; omega))
  dsimp only [SemEquiv] at heqa; subst heqa
  have hfitK : Fits w k := fits_of_bitLength_le (by simp only [Expr.widthAt] at hW; omega)
  have hmulFit : (Ty.nat).Fits S ((Expr.mulK k a).widthAt OI W ρ) (k * a.eval OI ρ) :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hres1 : (y.set rTmp0 k).regs rRes = a.eval OI ρ :=
    (set_regs_of_ne y (fin_ne_of_val_ne (by simp)) k).trans hrepa.1
  have htmp1 : (y.set rTmp0 k).regs rTmp0 = k := set_regs_self y rTmp0 k
  have hbin : Fits w (BinOp.mul.eval ((y.set rTmp0 k).regs rTmp0) ((y.set rTmp0 k).regs rRes)) := by
    rw [BinOp.eval, htmp1, hres1]; exact fits_of_bitLength_le (hmulFit.trans hW)
  obtain ⟨he2, hzHp, hzRes, hzMem⟩ := exec_natK_post y k .mul rTmp0 rRes hfitK hbin
  refine ⟨_, k * a.eval OI ρ,
    (he1.seq he2).mono (by simp only [Expr.costAt, Nat.mul_add]; nlinarith),
    hzHp ▸ hzMem ▸ hext1,
    by rw [hzHp]; simp only [Expr.costAt, Nat.mul_add] at hsp1 ⊢; omega,
    trivial, rfl, hmulFit,
    ⟨by rw [hzRes, BinOp.eval, htmp1, hres1], fits_of_bitLength_le (hmulFit.trans hW)⟩, trivial⟩

/-- Compiled `.divK` satisfies `CompileSpec`. -/
theorem compile_divK {Γ : List (Ty B)} (k : ℕ) (a : Expr O Γ .nat)
    (hu : UsesKeyOrd keyOrd (.divK k a)) (env : RegEnv Γ (totalRegs rOp rMap totalSlots))
    (next : ℕ) (h : next + (Expr.divK k a).regSlots ≤ totalSlots)
    (specA : CompileSpec R M a hu env next (by simpa [Expr.regSlots] using h)) :
    CompileSpec R M (.divK k a) hu env next h := by
  intro w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep hW hSp
  have hT : 64 ≤ compileTimeFactor R M := le_max_left ..
  have hbl : 1 ≤ RAM.bitLength k := RAM.one_le_bitLength k
  obtain ⟨y, va, he1, hext1, hsp1, _, heqa, hfita, hrepa, _⟩ :=
    specA w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep
      (by simp only [Expr.widthAt] at hW; omega)
      (hSp.of_le (by simp only [Expr.costAt, Nat.mul_add]; omega))
  dsimp only [SemEquiv] at heqa; subst heqa
  have hfitK : Fits w k := fits_of_bitLength_le (by simp only [Expr.widthAt] at hW; omega)
  have hdivFit : (Ty.nat).Fits S ((Expr.divK k a).widthAt OI W ρ) (a.eval OI ρ / k) :=
    (RAM.bitLength_mono (Nat.div_le_self _ k)).trans (hfita.trans (le_max_left ..))
  have hres1 : (y.set rTmp0 k).regs rRes = a.eval OI ρ :=
    (set_regs_of_ne y (fin_ne_of_val_ne (by simp)) k).trans hrepa.1
  have htmp1 : (y.set rTmp0 k).regs rTmp0 = k := set_regs_self y rTmp0 k
  have hbin : Fits w (BinOp.div.eval ((y.set rTmp0 k).regs rRes) ((y.set rTmp0 k).regs rTmp0)) := by
    rw [BinOp.eval, htmp1, hres1]; exact fits_of_bitLength_le (hdivFit.trans hW)
  obtain ⟨he2, hzHp, hzRes, hzMem⟩ := exec_natK_post y k .div rRes rTmp0 hfitK hbin
  refine ⟨_, a.eval OI ρ / k,
    (he1.seq he2).mono (by simp only [Expr.costAt, Nat.mul_add]; nlinarith),
    hzHp ▸ hzMem ▸ hext1,
    by rw [hzHp]; simp only [Expr.costAt, Nat.mul_add] at hsp1 ⊢; omega,
    trivial, rfl, hdivFit,
    ⟨by rw [hzRes, BinOp.eval, htmp1, hres1], fits_of_bitLength_le (hdivFit.trans hW)⟩, trivial⟩

/-- Compiled `.modK` satisfies `CompileSpec`. -/
theorem compile_modK {Γ : List (Ty B)} (k : ℕ) (a : Expr O Γ .nat)
    (hu : UsesKeyOrd keyOrd (.modK k a)) (env : RegEnv Γ (totalRegs rOp rMap totalSlots))
    (next : ℕ) (h : next + (Expr.modK k a).regSlots ≤ totalSlots)
    (specA : CompileSpec R M a hu env next (by simpa [Expr.regSlots] using h)) :
    CompileSpec R M (.modK k a) hu env next h := by
  intro w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep hW hSp
  have hT : 64 ≤ compileTimeFactor R M := le_max_left ..
  have hbl : 1 ≤ RAM.bitLength k := RAM.one_le_bitLength k
  obtain ⟨y, va, he1, hext1, hsp1, _, heqa, hfita, hrepa, _⟩ :=
    specA w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep
      (by simp only [Expr.widthAt] at hW; omega)
      (hSp.of_le (by simp only [Expr.costAt, Nat.mul_add]; omega))
  dsimp only [SemEquiv] at heqa; subst heqa
  have hfitK : Fits w k := fits_of_bitLength_le (by simp only [Expr.widthAt] at hW; omega)
  have hmodFit : (Ty.nat).Fits S ((Expr.modK k a).widthAt OI W ρ) (a.eval OI ρ % k) :=
    (RAM.bitLength_mono (Nat.mod_le _ k)).trans (hfita.trans (le_max_left ..))
  have hres1 : (y.set rTmp0 k).regs rRes = a.eval OI ρ :=
    (set_regs_of_ne y (fin_ne_of_val_ne (by simp)) k).trans hrepa.1
  have htmp1 : (y.set rTmp0 k).regs rTmp0 = k := set_regs_self y rTmp0 k
  have hbin : Fits w (BinOp.mod.eval ((y.set rTmp0 k).regs rRes) ((y.set rTmp0 k).regs rTmp0)) := by
    rw [BinOp.eval, htmp1, hres1]; exact fits_of_bitLength_le (hmodFit.trans hW)
  obtain ⟨he2, hzHp, hzRes, hzMem⟩ := exec_natK_post y k .mod rRes rTmp0 hfitK hbin
  refine ⟨_, a.eval OI ρ % k,
    (he1.seq he2).mono (by simp only [Expr.costAt, Nat.mul_add]; nlinarith),
    hzHp ▸ hzMem ▸ hext1,
    by rw [hzHp]; simp only [Expr.costAt, Nat.mul_add] at hsp1 ⊢; omega,
    trivial, rfl, hmodFit,
    ⟨by rw [hzRes, BinOp.eval, htmp1, hres1], fits_of_bitLength_le (hmodFit.trans hW)⟩, trivial⟩

/-! ## 3. Comparisons, Booleans, and Conditionals -/

/-- Compiled `.lt` satisfies `CompileSpec`. -/
theorem compile_lt {Γ : List (Ty B)} (a b : Expr O Γ .nat) (hu : UsesKeyOrd keyOrd (.lt a b))
    (env : RegEnv Γ (totalRegs rOp rMap totalSlots)) (next : ℕ)
    (h : next + (Expr.lt a b).regSlots ≤ totalSlots)
    (specA : CompileSpec R M a hu.left env next (by simp only [Expr.regSlots] at h; omega))
    (specB : CompileSpec R M b hu.right env (next + 1) (by simp only [Expr.regSlots] at h; omega)) :
    CompileSpec R M (.lt a b) hu env next h := by
  intro w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep hW hSp
  have hnext : next < totalSlots := by simp only [Expr.regSlots] at h; omega
  have hT : 64 ≤ compileTimeFactor R M := le_max_left ..
  let s0 : Fin (totalRegs rOp rMap totalSlots) := slotReg next hnext
  obtain ⟨z, he, hzP⟩ := eval_two_seq_cont R M (Tpost := 3) hnext hbelow specA specB
    (ram[ if s0 < rRes then [ rRes ← #1 ] else [ rRes ← #0 ] ])
    (P := fun z => PrefixFrame (x.regs rHp) (x.regs rHp) (z.regs rHp) x.mem z.mem ∧
      z.regs rHp ≤ x.regs rHp + compileSpaceFactor R M * (Expr.lt a b).costAt OI ρ ∧
      ValRep (BRep w) (z.regs rHp) z.mem .bool ((Expr.lt a b).eval OI ρ) (z.regs rRes))
    hbdd hpos hz ho hwf hfit hrep
    (by simp only [Expr.widthAt] at hW; omega) (by simp only [Expr.widthAt] at hW; omega)
    (hSp.of_le (by simp only [Expr.costAt, Nat.mul_add]; omega))
    (fun y va vb _ _ _ _ hext hsp _ _ heqa heqb _ _ hrepa _ hrepb _ _ => by
      dsimp only [SemEquiv] at heqa heqb; subst heqa; subst heqb
      obtain ⟨z, hez, hzHp, hzRes, hzMem⟩ := exec_bool_branch y (.lt s0 rRes)
        (decide (a.eval OI ρ < b.eval OI ρ))
        (by simp [Cond.Holds, s0, hrepa.1, hrepb.1]) (ho ▸ hbdd.1 rOne)
      exact ⟨z, hez, hzHp ▸ hzMem ▸ hext,
        by rw [hzHp]; simp only [Expr.costAt, Nat.mul_add] at hsp ⊢; omega, hzRes⟩)
  exact ⟨z, (Expr.lt a b).eval OI ρ,
    he.mono (by simp only [Expr.costAt, Nat.mul_add]; omega),
    hzP.1, hzP.2.1, trivial, rfl, trivial, hzP.2.2, trivial⟩

/-- Compiled `.eqN` satisfies `CompileSpec`. -/
theorem compile_eqN {Γ : List (Ty B)} (a b : Expr O Γ .nat) (hu : UsesKeyOrd keyOrd (.eqN a b))
    (env : RegEnv Γ (totalRegs rOp rMap totalSlots)) (next : ℕ)
    (h : next + (Expr.eqN a b).regSlots ≤ totalSlots)
    (specA : CompileSpec R M a hu.left env next (by simp only [Expr.regSlots] at h; omega))
    (specB : CompileSpec R M b hu.right env (next + 1) (by simp only [Expr.regSlots] at h; omega)) :
    CompileSpec R M (.eqN a b) hu env next h := by
  intro w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep hW hSp
  have hnext : next < totalSlots := by simp only [Expr.regSlots] at h; omega
  have hT : 64 ≤ compileTimeFactor R M := le_max_left ..
  let s0 : Fin (totalRegs rOp rMap totalSlots) := slotReg next hnext
  obtain ⟨z, he, hzP⟩ := eval_two_seq_cont R M (Tpost := 3) hnext hbelow specA specB
    (ram[ if s0 = rRes then [ rRes ← #1 ] else [ rRes ← #0 ] ])
    (P := fun z => PrefixFrame (x.regs rHp) (x.regs rHp) (z.regs rHp) x.mem z.mem ∧
      z.regs rHp ≤ x.regs rHp + compileSpaceFactor R M * (Expr.eqN a b).costAt OI ρ ∧
      ValRep (BRep w) (z.regs rHp) z.mem .bool ((Expr.eqN a b).eval OI ρ) (z.regs rRes))
    hbdd hpos hz ho hwf hfit hrep
    (by simp only [Expr.widthAt] at hW; omega) (by simp only [Expr.widthAt] at hW; omega)
    (hSp.of_le (by simp only [Expr.costAt, Nat.mul_add]; omega))
    (fun y va vb _ _ _ _ hext hsp _ _ heqa heqb _ _ hrepa _ hrepb _ _ => by
      dsimp only [SemEquiv] at heqa heqb; subst heqa; subst heqb
      obtain ⟨z, hez, hzHp, hzRes, hzMem⟩ := exec_bool_branch y (.eq s0 rRes)
        (decide (a.eval OI ρ = b.eval OI ρ))
        (by simp [Cond.Holds, s0, hrepa.1, hrepb.1]) (ho ▸ hbdd.1 rOne)
      exact ⟨z, hez, hzHp ▸ hzMem ▸ hext,
        by rw [hzHp]; simp only [Expr.costAt, Nat.mul_add] at hsp ⊢; omega, hzRes⟩)
  exact ⟨z, (Expr.eqN a b).eval OI ρ,
    he.mono (by simp only [Expr.costAt, Nat.mul_add]; omega),
    hzP.1, hzP.2.1, trivial, rfl, trivial, hzP.2.2, trivial⟩

/-- Compiled `.not` satisfies `CompileSpec`. -/
theorem compile_not {Γ : List (Ty B)} (a : Expr O Γ .bool) (hu : UsesKeyOrd keyOrd (.not a))
    (env : RegEnv Γ (totalRegs rOp rMap totalSlots)) (next : ℕ)
    (h : next + (Expr.not a).regSlots ≤ totalSlots)
    (specA : CompileSpec R M a hu env next (by simpa [Expr.regSlots] using h)) :
    CompileSpec R M (.not a) hu env next h := by
  intro w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep hW hSp
  have hT : 64 ≤ compileTimeFactor R M := le_max_left ..
  obtain ⟨y, va, he1, hext1, hsp1, _, heqa, _, hrepa, _⟩ :=
    specA w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep hW
      (hSp.of_le (by simp only [Expr.costAt, Nat.mul_add]; omega))
  obtain ⟨_, hyz, _, _, _⟩ := compileExpr_post R M hbelow hbdd hz ho he1 hext1 hrep
  dsimp only [SemEquiv] at heqa; subst heqa
  dsimp only [ValRep] at hrepa
  obtain ⟨z, hez, hzHp, hzRes, hzMem⟩ := exec_bool_branch y (.eq rRes rZero) (!(a.eval OI ρ))
    (by cases ha : a.eval OI ρ <;> simp [Cond.Holds, hyz, hrepa, ha]) (ho ▸ hbdd.1 rOne)
  exact ⟨z, !(a.eval OI ρ),
    (he1.seq hez).mono (by simp only [Expr.costAt, Nat.mul_add]; omega),
    hzHp ▸ hzMem ▸ hext1,
    by rw [hzHp]; simp only [Expr.costAt, Nat.mul_add] at hsp1 ⊢; omega,
    trivial, rfl, trivial, hzRes, trivial⟩

/-- Compiled `.and` satisfies `CompileSpec`. -/
theorem compile_and {Γ : List (Ty B)} (a b : Expr O Γ .bool) (hu : UsesKeyOrd keyOrd (.and a b))
    (env : RegEnv Γ (totalRegs rOp rMap totalSlots)) (next : ℕ)
    (h : next + (Expr.and a b).regSlots ≤ totalSlots)
    (specA : CompileSpec R M a hu.left env next (by simp only [Expr.regSlots] at h; omega))
    (specB : CompileSpec R M b hu.right env next (by simp only [Expr.regSlots] at h; omega)) :
    CompileSpec R M (.and a b) hu env next h := by
  intro w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep hW hSp
  have hT : 64 ≤ compileTimeFactor R M := le_max_left ..
  obtain ⟨y, va, he1, hext1, hsp1, _, heqa, _, hrepa, _⟩ :=
    specA w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep
      (by simp only [Expr.widthAt] at hW; omega)
      (hSp.of_le (by simp only [Expr.costAt, Nat.mul_add]; omega))
  obtain ⟨hbdd1, hyz, hyo, hrep1, _⟩ := compileExpr_post R M hbelow hbdd hz ho he1 hext1 hrep
  dsimp only [SemEquiv] at heqa
  cases ha : a.eval OI ρ with
  | false =>
    rw [ha] at heqa; subst heqa; dsimp only [ValRep] at hrepa
    obtain ⟨heC, hzHp, hzRes, hzMem⟩ := exec_const_res y (fits_zero w)
    have hcond : (Cond.eq rRes rZero).Holds y := by simp [Cond.Holds, hyz, hrepa]
    refine ⟨y.set rRes 0, false,
      (he1.seq (ExecWithin.branch_pos hcond heC)).mono
        (by simp only [Expr.costAt, Nat.mul_add]; omega),
      hzHp ▸ hzMem ▸ hext1,
      by rw [hzHp]; simp only [Expr.costAt, Nat.mul_add] at hsp1 ⊢; omega,
      trivial, by simp [SemEquiv, Expr.eval, ha], trivial, hzRes, trivial⟩
  | true =>
    rw [ha] at heqa; subst heqa; dsimp only [ValRep] at hrepa
    have hcond : ¬(Cond.eq rRes rZero).Holds y := by simp [Cond.Holds, hyz, hrepa]
    obtain ⟨z, vb, he2, hext2, hsp2, _, heqb, _, hrepb, _⟩ :=
      specB w W y ρ hbelow hbdd1 (hpos.trans hext1.le) hyz hyo hwf hfit hrep1
        (by simp only [Expr.widthAt] at hW; omega)
        (hSp.of_le (by simp only [Expr.costAt, Nat.mul_add] at hsp1 ⊢; omega))
    dsimp only [SemEquiv] at heqb; subst heqb
    refine ⟨z, b.eval OI ρ,
      (he1.seq (ExecWithin.branch_neg hcond he2)).mono
        (by simp only [Expr.costAt, Nat.mul_add]; omega),
      hext1.trans_frontier hext2,
      by simp only [Expr.costAt, Nat.mul_add] at hsp1 hsp2 ⊢; omega,
      trivial, by simp [SemEquiv, Expr.eval, ha], trivial, hrepb, trivial⟩

/-- Compiled `.ite` satisfies `CompileSpec`. -/
theorem compile_ite {Γ : List (Ty B)} {t : Ty B} (c : Expr O Γ .bool) (a b : Expr O Γ t)
    (hu : UsesKeyOrd keyOrd (.ite c a b)) (env : RegEnv Γ (totalRegs rOp rMap totalSlots))
    (next : ℕ) (h : next + (Expr.ite c a b).regSlots ≤ totalSlots)
    (specC : CompileSpec R M c hu.left env next (by simp only [Expr.regSlots] at h; omega))
    (specA : CompileSpec R M a hu.right.left env next (by simp only [Expr.regSlots] at h; omega))
    (specB : CompileSpec R M b hu.right.right env next (by simp only [Expr.regSlots] at h; omega)) :
    CompileSpec R M (.ite c a b) hu env next h := by
  intro w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep hW hSp
  have hT : 64 ≤ compileTimeFactor R M := le_max_left ..
  obtain ⟨y, vc, he1, hext1, hsp1, _, heqc, _, hrepc, _⟩ :=
    specC w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep
      (by simp only [Expr.widthAt] at hW; omega)
      (hSp.of_le (by simp only [Expr.costAt, Nat.mul_add]; omega))
  obtain ⟨hbdd1, hyz, hyo, hrep1, _⟩ := compileExpr_post R M hbelow hbdd hz ho he1 hext1 hrep
  dsimp only [SemEquiv] at heqc
  cases hc : c.eval OI ρ with
  | false =>
    rw [hc] at heqc; subst heqc; dsimp only [ValRep] at hrepc
    have hcond : (Cond.eq rRes rZero).Holds y := by simp [Cond.Holds, hyz, hrepc]
    have hcost : (Expr.ite c a b).costAt OI ρ = c.costAt OI ρ + b.costAt OI ρ + 1 := by
      simp [Expr.costAt, hc]
    have hwidth : (Expr.ite c a b).widthAt OI W ρ = max (c.widthAt OI W ρ) (b.widthAt OI W ρ) := by
      simp [Expr.widthAt, hc]
    obtain ⟨z, vb, he2, hext2, hsp2, hwfb, heqb, hfitb, hrepb, hvalb⟩ :=
      specB w W y ρ hbelow hbdd1 (hpos.trans hext1.le) hyz hyo hwf hfit hrep1
        (by rw [hwidth] at hW; omega)
        (hSp.of_le (by rw [hcost, Nat.mul_add, Nat.mul_add]; omega))
    refine ⟨z, vb,
      (he1.seq (ExecWithin.branch_pos hcond he2)).mono
        (by rw [hcost, Nat.mul_add, Nat.mul_add]; omega),
      hext1.trans_frontier hext2,
      by rw [hcost, Nat.mul_add, Nat.mul_add]; omega,
      hwfb, by simpa [Expr.eval, hc] using heqb,
      Ty.fits_mono (by rw [hwidth]; exact le_max_right ..) _ _ hfitb, hrepb, hvalb⟩
  | true =>
    rw [hc] at heqc; subst heqc; dsimp only [ValRep] at hrepc
    have hcond : ¬(Cond.eq rRes rZero).Holds y := by simp [Cond.Holds, hyz, hrepc]
    have hcost : (Expr.ite c a b).costAt OI ρ = c.costAt OI ρ + a.costAt OI ρ + 1 := by
      simp [Expr.costAt, hc]
    have hwidth : (Expr.ite c a b).widthAt OI W ρ = max (c.widthAt OI W ρ) (a.widthAt OI W ρ) := by
      simp [Expr.widthAt, hc]
    obtain ⟨z, va, he2, hext2, hsp2, hwfa, heqa, hfita, hrepa, hvala⟩ :=
      specA w W y ρ hbelow hbdd1 (hpos.trans hext1.le) hyz hyo hwf hfit hrep1
        (by rw [hwidth] at hW; omega)
        (hSp.of_le (by rw [hcost, Nat.mul_add, Nat.mul_add]; omega))
    refine ⟨z, va,
      (he1.seq (ExecWithin.branch_neg hcond he2)).mono
        (by rw [hcost, Nat.mul_add, Nat.mul_add]; omega),
      hext1.trans_frontier hext2,
      by rw [hcost, Nat.mul_add, Nat.mul_add]; omega,
      hwfa, by simpa [Expr.eval, hc] using heqa,
      Ty.fits_mono (by rw [hwidth]; exact le_max_right ..) _ _ hfita, hrepa, hvala⟩

/-! ## 4. Algebraic Constructors and Projections -/

/-- Compiled `.pair` satisfies `CompileSpec`. -/
theorem compile_pair {Γ : List (Ty B)} {t u : Ty B} (a : Expr O Γ t) (b : Expr O Γ u)
    (hu : UsesKeyOrd keyOrd (.pair a b)) (env : RegEnv Γ (totalRegs rOp rMap totalSlots))
    (next : ℕ) (h : next + (Expr.pair a b).regSlots ≤ totalSlots)
    (specA : CompileSpec R M a hu.left env next (by simp only [Expr.regSlots] at h; omega))
    (specB : CompileSpec R M b hu.right env (next + 1) (by simp only [Expr.regSlots] at h; omega)) :
    CompileSpec R M (.pair a b) hu env next h := by
  intro w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep hW hSp
  have hnext : next < totalSlots := by simp only [Expr.regSlots] at h; omega
  have hT : 64 ≤ compileTimeFactor R M := le_max_left ..
  have hS : 6 ≤ compileSpaceFactor R M := le_max_left ..
  let s0 : Fin (totalRegs rOp rMap totalSlots) := slotReg next hnext
  obtain ⟨z, he, v', hextZ, hspZ, hwfZ, heqZ, hfitZ, hrepZ, hvalZ⟩ :=
    eval_two_seq_cont R M (Tpost := 7) hnext hbelow specA specB
      (allocWords rHp rRes rTmp0 rOne ![s0, rRes])
      (P := fun z => ∃ v' : (Ty.prod t u).denote S,
        PrefixFrame (x.regs rHp) (x.regs rHp) (z.regs rHp) x.mem z.mem ∧
        z.regs rHp ≤ x.regs rHp + compileSpaceFactor R M * (Expr.pair a b).costAt OI ρ ∧
        WellFormedVal OI keyOrd (.prod t u) v' ∧
        SemEquiv OI keyOrd (.prod t u) v' ((Expr.pair a b).eval OI ρ) ∧
        (Ty.prod t u).Fits S ((Expr.pair a b).widthAt OI W ρ) v' ∧
        ValRep (BRep w) (z.regs rHp) z.mem (.prod t u) v' (z.regs rRes) ∧
        ValMapValid OI keyOrd (BRep w) (z.regs rHp) z.mem (.prod t u) v' (z.regs rRes))
      hbdd hpos hz ho hwf hfit hrep
      (by simp only [Expr.widthAt] at hW; omega) (by simp only [Expr.widthAt] at hW; omega)
      (hSp.of_le (by simp only [Expr.costAt, Nat.mul_add]; omega))
      (fun y va vb _ hposy _ hoy hext hsp hwfa hwfb heqa heqb hfita hfitb hrepa hvala hrepb
          hvalb _ => by
        obtain ⟨z, hez, hzHp, hext2, hzRep, hzVal, _⟩ :=
          ValMapValid.allocWords_pair rHp rRes rTmp0 rOne s0 rRes y hposy
            (fin_ne_of_val_ne (by simp)) (lt_ten_ne_slot (by simp) next hnext).symm
            (fin_ne_of_val_ne (by simp)) (fin_ne_of_val_ne (by simp))
            (fin_ne_of_val_ne (by simp)) (fin_ne_of_val_ne (by simp))
            (fin_ne_of_val_ne (by simp)) hoy
            (hSp.of_le (by simp only [Expr.costAt, Nat.mul_add] at hsp ⊢; omega))
            hrepa hrepb hvala hvalb
        exact ⟨z, hez.within, (va, vb), hext.trans_frontier hext2,
          by rw [hzHp]; simp only [Expr.costAt, Nat.mul_add] at hsp ⊢; omega,
          ⟨hwfa, hwfb⟩, ⟨heqa, heqb⟩,
          ⟨Ty.fits_mono (le_max_left ..) _ _ hfita,
           Ty.fits_mono (le_max_right ..) _ _ hfitb⟩, hzRep, hzVal⟩)
  exact ⟨z, v', he.mono (by simp only [Expr.costAt, Nat.mul_add]; omega),
    hextZ, hspZ, hwfZ, heqZ, hfitZ, hrepZ, hvalZ⟩

/-- Compiled `.fst` satisfies `CompileSpec`. -/
theorem compile_fst {Γ : List (Ty B)} {t u : Ty B} (a : Expr O Γ (.prod t u))
    (hu : UsesKeyOrd keyOrd (.fst a)) (env : RegEnv Γ (totalRegs rOp rMap totalSlots))
    (next : ℕ) (h : next + (Expr.fst a).regSlots ≤ totalSlots)
    (specA : CompileSpec R M a hu env next (by simpa [Expr.regSlots] using h)) :
    CompileSpec R M (.fst a) hu env next h := by
  intro w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep hW hSp
  have hT : 64 ≤ compileTimeFactor R M := le_max_left ..
  obtain ⟨y, ⟨va, vb⟩, he1, hext1, hsp1, hwfa, heqa, hfita, hrepa, hvala⟩ :=
    specA w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep hW
      (hSp.of_le (by simp only [Expr.costAt, Nat.mul_add]; omega))
  obtain ⟨he2, hrep2⟩ := ValRep.load_fst rRes rRes y hrepa
  set z := y.set rRes (y.mem (y.regs rRes))
  have hzHp : z.regs rHp = y.regs rHp := set_regs_of_ne y (fin_ne_of_val_ne (by simp)) _
  refine ⟨z, va, (he1.seq he2.within).mono (by simp only [Expr.costAt, Nat.mul_add]; omega),
    hzHp ▸ hext1, by rw [hzHp]; simp only [Expr.costAt, Nat.mul_add] at hsp1 ⊢; omega,
    hwfa.1, heqa.1, hfita.1, ?_, ?_⟩
  · rw [hzHp, set_regs_self]; exact hrep2
  · rw [hzHp, set_regs_self]; exact hvala.1

/-- Compiled `.snd` satisfies `CompileSpec`. -/
theorem compile_snd {Γ : List (Ty B)} {t u : Ty B} (a : Expr O Γ (.prod t u))
    (hu : UsesKeyOrd keyOrd (.snd a)) (env : RegEnv Γ (totalRegs rOp rMap totalSlots))
    (next : ℕ) (h : next + (Expr.snd a).regSlots ≤ totalSlots)
    (specA : CompileSpec R M a hu env next (by simpa [Expr.regSlots] using h)) :
    CompileSpec R M (.snd a) hu env next h := by
  intro w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep hW hSp
  have hT : 64 ≤ compileTimeFactor R M := le_max_left ..
  obtain ⟨y, ⟨va, vb⟩, he1, hext1, hsp1, hwfa, heqa, hfita, hrepa, hvala⟩ :=
    specA w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep hW
      (hSp.of_le (by simp only [Expr.costAt, Nat.mul_add]; omega))
  obtain ⟨_, _, hyo, _, _⟩ := compileExpr_post R M hbelow hbdd hz ho he1 hext1 hrep
  obtain ⟨-, hb, -, _, bW, hcell, _, hbv⟩ := hrepa
  have h1 : y.mem (y.regs rRes + 1) = bW := by simpa [Block.Realizes, Block.read] using hcell 1
  obtain ⟨z, he2, hzMem, hzRes, hzRegs⟩ := ValMapValid.load_offset1 rRes rRes rTmp0 rOne y hyo
    (hSp.of_le (by simp only [Expr.costAt, Nat.mul_add] at hsp1 ⊢; omega))
  have hzHp : z.regs rHp = y.regs rHp :=
    hzRegs rHp (fin_ne_of_val_ne (by simp)) (fin_ne_of_val_ne (by simp))
  exact ⟨z, vb, (he1.seq he2.within).mono (by simp only [Expr.costAt, Nat.mul_add]; omega),
    hzHp ▸ hzMem ▸ hext1, by rw [hzHp]; simp only [Expr.costAt, Nat.mul_add] at hsp1 ⊢; omega,
    hwfa.2, heqa.2, hfita.2,
    by rw [hzHp, hzMem, hzRes, h1]; exact hbv, by rw [hzHp, hzMem, hzRes]; exact hvala.2⟩

/-- Compiled `.inl` satisfies `CompileSpec`. -/
theorem compile_inl {Γ : List (Ty B)} {t u : Ty B} (a : Expr O Γ t)
    (hu : UsesKeyOrd keyOrd (Expr.inl (u := u) a))
    (env : RegEnv Γ (totalRegs rOp rMap totalSlots))
    (next : ℕ) (h : next + (Expr.inl (u := u) a).regSlots ≤ totalSlots)
    (specA : CompileSpec R M a hu env next (by simpa [Expr.regSlots] using h)) :
    CompileSpec R M (.inl a) hu env next h := by
  intro w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep hW hSp
  have hT : 64 ≤ compileTimeFactor R M := le_max_left ..
  have hS : 6 ≤ compileSpaceFactor R M := le_max_left ..
  obtain ⟨y, va, he1, hext1, hsp1, hwfa, heqa, hfita, hrepa, hvala⟩ :=
    specA w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep hW
      (hSp.of_le (by simp only [Expr.costAt, Nat.mul_add]; omega))
  obtain ⟨_, _, hyo, _, _⟩ := compileExpr_post R M hbelow hbdd hz ho he1 hext1 hrep
  obtain ⟨z, he2, hzHp, hext2, hzRep, hzVal, _⟩ :=
    ValMapValid.allocSum_inl (u := u) rHp rRes rTmp0 rTmp1 rOne rRes y (hpos.trans hext1.le)
      (fin_ne_of_val_ne (by simp)) (fin_ne_of_val_ne (by simp)) (fin_ne_of_val_ne (by simp))
      (fin_ne_of_val_ne (by simp)) (fin_ne_of_val_ne (by simp)) (fin_ne_of_val_ne (by simp))
      (fin_ne_of_val_ne (by simp)) (fin_ne_of_val_ne (by simp)) (fin_ne_of_val_ne (by simp))
      (fin_ne_of_val_ne (by simp)) hyo
      (hSp.of_le (by simp only [Expr.costAt, Nat.mul_add] at hsp1 ⊢; omega)) hrepa hvala
  exact ⟨z, .inl va, (he1.seq he2.within).mono (by simp only [Expr.costAt, Nat.mul_add]; omega),
    hext1.trans_frontier hext2,
    by rw [hzHp]; simp only [Expr.costAt, Nat.mul_add] at hsp1 ⊢; omega,
    hwfa, Or.inl ⟨va, a.eval OI ρ, rfl, rfl, heqa⟩, hfita, hzRep, hzVal⟩

/-- Compiled `.inr` satisfies `CompileSpec`. -/
theorem compile_inr {Γ : List (Ty B)} {t u : Ty B} (a : Expr O Γ u)
    (hu : UsesKeyOrd keyOrd (Expr.inr (t := t) a))
    (env : RegEnv Γ (totalRegs rOp rMap totalSlots))
    (next : ℕ) (h : next + (Expr.inr (t := t) a).regSlots ≤ totalSlots)
    (specA : CompileSpec R M a hu env next (by simpa [Expr.regSlots] using h)) :
    CompileSpec R M (.inr a) hu env next h := by
  intro w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep hW hSp
  have hT : 64 ≤ compileTimeFactor R M := le_max_left ..
  have hS : 6 ≤ compileSpaceFactor R M := le_max_left ..
  obtain ⟨y, vb, he1, hext1, hsp1, hwfb, heqb, hfitb, hrepb, hvalb⟩ :=
    specA w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep hW
      (hSp.of_le (by simp only [Expr.costAt, Nat.mul_add]; omega))
  obtain ⟨_, _, hyo, _, _⟩ := compileExpr_post R M hbelow hbdd hz ho he1 hext1 hrep
  obtain ⟨z, he2, hzHp, hext2, hzRep, hzVal, _⟩ :=
    ValMapValid.allocSum_inr (t := t) rHp rRes rTmp0 rTmp1 rOne rRes y (hpos.trans hext1.le)
      (fin_ne_of_val_ne (by simp)) (fin_ne_of_val_ne (by simp)) (fin_ne_of_val_ne (by simp))
      (fin_ne_of_val_ne (by simp)) (fin_ne_of_val_ne (by simp)) (fin_ne_of_val_ne (by simp))
      (fin_ne_of_val_ne (by simp)) (fin_ne_of_val_ne (by simp)) (fin_ne_of_val_ne (by simp))
      (fin_ne_of_val_ne (by simp)) hyo
      (hSp.of_le (by simp only [Expr.costAt, Nat.mul_add] at hsp1 ⊢; omega)) hrepb hvalb
  exact ⟨z, .inr vb, (he1.seq he2.within).mono (by simp only [Expr.costAt, Nat.mul_add]; omega),
    hext1.trans_frontier hext2,
    by rw [hzHp]; simp only [Expr.costAt, Nat.mul_add] at hsp1 ⊢; omega,
    hwfb, Or.inr ⟨vb, a.eval OI ρ, rfl, rfl, heqb⟩, hfitb, hzRep, hzVal⟩

/-- Compiled `.some` satisfies `CompileSpec`. -/
theorem compile_some {Γ : List (Ty B)} {t : Ty B} (a : Expr O Γ t)
    (hu : UsesKeyOrd keyOrd (.some a)) (env : RegEnv Γ (totalRegs rOp rMap totalSlots))
    (next : ℕ) (h : next + (Expr.some a).regSlots ≤ totalSlots)
    (specA : CompileSpec R M a hu env next (by simpa [Expr.regSlots] using h)) :
    CompileSpec R M (.some a) hu env next h := by
  intro w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep hW hSp
  have hT : 64 ≤ compileTimeFactor R M := le_max_left ..
  have hS : 6 ≤ compileSpaceFactor R M := le_max_left ..
  obtain ⟨y, va, he1, hext1, hsp1, hwfa, heqa, hfita, hrepa, hvala⟩ :=
    specA w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep hW
      (hSp.of_le (by simp only [Expr.costAt, Nat.mul_add]; omega))
  obtain ⟨_, _, hyo, _, _⟩ := compileExpr_post R M hbelow hbdd hz ho he1 hext1 hrep
  obtain ⟨z, he2, hzHp, hext2, hzRep, hzVal, _⟩ :=
    ValMapValid.allocWords_some rHp rRes rTmp0 rOne rRes y (hpos.trans hext1.le)
      (fin_ne_of_val_ne (by simp)) (fin_ne_of_val_ne (by simp)) (fin_ne_of_val_ne (by simp))
      (fin_ne_of_val_ne (by simp)) (fin_ne_of_val_ne (by simp)) (fin_ne_of_val_ne (by simp)) hyo
      (hSp.of_le (by simp only [Expr.costAt, Nat.mul_add] at hsp1 ⊢; omega)) hrepa hvala
  exact ⟨z, some va, (he1.seq he2.within).mono (by simp only [Expr.costAt, Nat.mul_add]; omega),
    hext1.trans_frontier hext2,
    by rw [hzHp]; simp only [Expr.costAt, Nat.mul_add] at hsp1 ⊢; omega,
    fun _ h => by cases h; exact hwfa, Or.inr ⟨va, a.eval OI ρ, rfl, rfl, heqa⟩, hfita, hzRep,
    hzVal⟩

/-! ## 5. Pattern Matches and `let`-Bindings -/

/-- Compiled `.caseOpt` satisfies `CompileSpec`. -/
theorem compile_caseOpt (hord : LawfulMapEqFamily OI keyOrd) (hcompat : OpsMapCompatible OI keyOrd)
    {Γ : List (Ty B)} {t u : Ty B} (e : Expr O Γ (.opt t))
    (n : Expr O Γ u) (s : Expr O (t :: Γ) u) (hu : UsesKeyOrd keyOrd (.caseOpt e n s))
    (env : RegEnv Γ (totalRegs rOp rMap totalSlots)) (next : ℕ)
    (h : next + (Expr.caseOpt e n s).regSlots ≤ totalSlots)
    (specE : CompileSpec R M e hu.left env next (by simp only [Expr.regSlots] at h; omega))
    (specN : CompileSpec R M n hu.right.left env next (by simp only [Expr.regSlots] at h; omega))
    (specS : CompileSpec R M s hu.right.right
      (RegEnv.cons (slotReg next (by simp only [Expr.regSlots] at h; omega)) env) (next + 1)
      (by simp only [Expr.regSlots] at h; omega)) :
    CompileSpec R M (.caseOpt e n s) hu env next h := by
  intro w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep hW hSp
  have hnext : next < totalSlots := by simp only [Expr.regSlots] at h; omega
  have hT : 64 ≤ compileTimeFactor R M := le_max_left ..
  have hWe : e.widthAt OI W ρ ≤ w := by
    simp only [Expr.widthAt] at hW
    split at hW
    · exact (Expr.le_widthAt OI n _ ρ).trans hW
    · exact (Expr.le_widthAt OI s _ _).trans hW
  obtain ⟨y, ve, he1, hext1, hsp1, hwfe, heqe, hfite, hrepe, hvale⟩ :=
    specE w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep hWe
      (hSp.of_le (by simp only [Expr.costAt, Nat.mul_add]; omega))
  obtain ⟨hbdd1, hyz, hyo, hrep1, _⟩ := compileExpr_post R M hbelow hbdd hz ho he1 hext1 hrep
  have hwfeE := Expr.eval_wellFormed hord hcompat e hu.1 hwf
  rcases heqe with ⟨hve, hee⟩ | ⟨a', a, hve, hee, haEq⟩
  · rw [hve] at hrepe; dsimp only [ValRep] at hrepe
    have hcond : (Cond.eq rRes rZero).Holds y := by simp [Cond.Holds, hyz, hrepe]
    obtain ⟨z, vn, he2, hext2, hsp2, hwfn, heqn, hfitn, hrepn, hvaln⟩ :=
      specN w (e.widthAt OI W ρ) y ρ hbelow hbdd1 (hpos.trans hext1.le) hyz hyo hwf
        (Env.fits_mono (Expr.le_widthAt OI e W ρ) ρ hfit) hrep1
        (by simpa only [Expr.widthAt, hee] using hW)
        (hSp.of_le (by simp only [Expr.costAt, hee, Nat.mul_add] at hsp1 ⊢; omega))
    exact ⟨z, vn,
      (he1.seq (ExecWithin.branch_pos hcond he2)).mono
        (by simp only [Expr.costAt, hee, Nat.mul_add]; omega),
      hext1.trans_frontier hext2,
      by simp only [Expr.costAt, hee, Nat.mul_add] at hsp1 hsp2 ⊢; omega,
      hwfn, by simpa only [Expr.eval, hee] using heqn,
      by simpa only [Expr.widthAt, hee] using hfitn, hrepn, hvaln⟩
  · rw [hve] at hwfe hfite hrepe hvale; rw [hee] at hwfeE
    have hcond : ¬(Cond.eq rRes rZero).Holds y := by
      obtain ⟨hposP, _⟩ := hrepe; simp [Cond.Holds, hyz]; omega
    let s0 : Fin (totalRegs rOp rMap totalSlots) := slotReg next hnext
    obtain ⟨heL, hrepA⟩ := ValRep.load_some s0 rRes y hrepe
    set y2 := y.set s0 (y.mem (y.regs rRes))
    have hy2Hp : y2.regs rHp = y.regs rHp :=
      set_regs_of_ne y (lt_ten_ne_slot (by simp) next hnext) _
    have hy2z : y2.regs rZero = 0 :=
      (set_regs_of_ne y (lt_ten_ne_slot (by simp) next hnext) _).trans hyz
    have hy2o : y2.regs rOne = 1 :=
      (set_regs_of_ne y (lt_ten_ne_slot (by simp) next hnext) _).trans hyo
    have hs0Rep : ValRep (BRep w) (y2.regs rHp) y2.mem t a' (y2.regs s0) := by
      rw [hy2Hp, set_regs_self]; exact hrepA
    have hs0Val : ValMapValid OI keyOrd (BRep w) (y2.regs rHp) y2.mem t a' (y2.regs s0) := by
      rw [hy2Hp, set_regs_self]; exact hvale
    obtain ⟨z, vs, heS, hextZ, hspZ, hwfs, heqs, hfits, hreps, hvals⟩ :=
      run_bound_body R M hord hcompat s hu.2.2 hnext _ specS hbelow (heL.within.bounded hbdd1)
        hpos hy2z hy2o (hy2Hp ▸ hext1) (hy2Hp ▸ hsp1) hwf hfit (Expr.le_widthAt OI e W ρ)
        (hwfe a' rfl) (hwfeE a rfl) haEq hfite hs0Rep hs0Val
        (hy2Hp ▸ hrep1.set_slot hbelow hnext le_rfl _)
        (by simpa only [Expr.widthAt, hee] using hW) (by simpa only [Expr.costAt, hee] using hSp)
    exact ⟨z, vs,
      (he1.seq (ExecWithin.branch_neg hcond (heL.within.seq heS))).mono
        (by simp only [Expr.costAt, hee, Nat.mul_add]; omega),
      hextZ, by simpa only [Expr.costAt, hee] using hspZ, hwfs,
      by simpa only [Expr.eval, hee] using heqs,
      by simpa only [Expr.widthAt, hee] using hfits, hreps, hvals⟩

/-- Compiled `.caseSum` satisfies `CompileSpec`. -/
theorem compile_caseSum (hord : LawfulMapEqFamily OI keyOrd) (hcompat : OpsMapCompatible OI keyOrd)
    {Γ : List (Ty B)} {t u v : Ty B} (e : Expr O Γ (.sum t u))
    (l : Expr O (t :: Γ) v) (r : Expr O (u :: Γ) v) (hu : UsesKeyOrd keyOrd (.caseSum e l r))
    (env : RegEnv Γ (totalRegs rOp rMap totalSlots)) (next : ℕ)
    (h : next + (Expr.caseSum e l r).regSlots ≤ totalSlots)
    (specE : CompileSpec R M e hu.left env next (by simp only [Expr.regSlots] at h; omega))
    (specL : CompileSpec R M l hu.right.left
      (RegEnv.cons (slotReg next (by simp only [Expr.regSlots] at h; omega)) env) (next + 1)
      (by simp only [Expr.regSlots] at h; omega))
    (specR : CompileSpec R M r hu.right.right
      (RegEnv.cons (slotReg next (by simp only [Expr.regSlots] at h; omega)) env) (next + 1)
      (by simp only [Expr.regSlots] at h; omega)) :
    CompileSpec R M (.caseSum e l r) hu env next h := by
  intro w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep hW hSp
  have hnext : next < totalSlots := by simp only [Expr.regSlots] at h; omega
  have hT : 64 ≤ compileTimeFactor R M := le_max_left ..
  have hWe : e.widthAt OI W ρ ≤ w := by
    simp only [Expr.widthAt] at hW
    split at hW
    · exact (Expr.le_widthAt OI l _ _).trans hW
    · exact (Expr.le_widthAt OI r _ _).trans hW
  obtain ⟨y, ve, he1, hext1, hsp1, hwfe, heqe, hfite, hrepe, hvale⟩ :=
    specE w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep hWe
      (hSp.of_le (by simp only [Expr.costAt, Nat.mul_add]; omega))
  obtain ⟨hbdd1, hyz, hyo, hrep1, _⟩ := compileExpr_post R M hbelow hbdd hz ho he1 hext1 hrep
  have hwfeE := Expr.eval_wellFormed hord hcompat e hu.1 hwf
  let s0 : Fin (totalRegs rOp rMap totalSlots) := slotReg next hnext
  obtain ⟨heTag, htagVal⟩ := ValRep.load_sum_tag rTmp0 rRes y hrepe
  set y2 := y.set rTmp0 (y.mem (y.regs rRes))
  have hbdd2 : y2.Bounded w := heTag.within.bounded hbdd1
  have hy2Hp : y2.regs rHp = y.regs rHp := set_regs_of_ne y (fin_ne_of_val_ne (by simp)) _
  have hy2z : y2.regs rZero = 0 := (set_regs_of_ne y (fin_ne_of_val_ne (by simp)) _).trans hyz
  have hy2o : y2.regs rOne = 1 := (set_regs_of_ne y (fin_ne_of_val_ne (by simp)) _).trans hyo
  have hy2Res : y2.regs rRes = y.regs rRes := set_regs_of_ne y (fin_ne_of_val_ne (by simp)) _
  have hy2T0 : y2.regs rTmp0 = if ve.isRight then 1 else 0 :=
    (set_regs_self y rTmp0 _).trans htagVal
  have hy2Rep : EnvRep OI keyOrd (BRep w) (y2.regs rHp) y2.mem env y2.regs ρ :=
    hrep1.frame_regs hbelow (hy2Hp ▸ PrefixFrame.refl le_rfl) fun k hk _ =>
      set_regs_of_ne y (lt_ten_ne_slot (by simp) k hk).symm _
  have hrepe2 : ValRep (BRep w) (y2.regs rHp) y2.mem (.sum t u) ve (y2.regs rRes) := by
    rw [hy2Hp, hy2Res]; exact hrepe
  have hvale2 : ValMapValid OI keyOrd (BRep w) (y2.regs rHp) y2.mem (.sum t u) ve (y2.regs rRes) :=
    by rw [hy2Hp, hy2Res]; exact hvale
  have hfitHp : Fits w (y2.regs rHp) :=
    hSp.of_le (by rw [hy2Hp]; simp only [Expr.costAt, Nat.mul_add] at hsp1 ⊢; omega)
  rcases heqe with ⟨a', a, hve, hee, haEq⟩ | ⟨b', b, hve, hee, hbEq⟩
  · rw [hve] at hwfe hfite hrepe2 hvale2 hy2T0; rw [hee] at hwfeE
    obtain ⟨-, hb2, -, aW, hcell2, ha2⟩ := hrepe2
    have h1 : y2.mem (y2.regs rRes + 1) = aW := by simpa [Block.Realizes, Block.read] using hcell2 1
    obtain ⟨y3, heRead, hy3Mem, hs0Eq, hy3Regs⟩ :=
      ValMapValid.load_offset1 s0 rRes rTmp1 rOne y2 hy2o (hfitHp.of_le (by omega))
    have hy3Hp : y3.regs rHp = y.regs rHp :=
      (hy3Regs rHp (lt_ten_ne_slot (by simp) next hnext) (fin_ne_of_val_ne (by simp))).trans hy2Hp
    have hy3z : y3.regs rZero = 0 :=
      (hy3Regs rZero (lt_ten_ne_slot (by simp) next hnext) (fin_ne_of_val_ne (by simp))).trans hy2z
    have hy3o : y3.regs rOne = 1 :=
      (hy3Regs rOne (lt_ten_ne_slot (by simp) next hnext) (fin_ne_of_val_ne (by simp))).trans hy2o
    have hcond : (Cond.eq rTmp0 rZero).Holds y3 := by
      have hT0 := hy3Regs rTmp0 (lt_ten_ne_slot (by simp) next hnext) (fin_ne_of_val_ne (by simp))
      simp [Cond.Holds, hT0, hy2T0, hy3z]
    have hy3Env : EnvRep OI keyOrd (BRep w) (y3.regs rHp) y3.mem env y3.regs ρ :=
      hy2Rep.frame_regs hbelow (by rw [hy3Hp, hy2Hp, hy3Mem]; exact PrefixFrame.refl le_rfl)
        fun k hk hlt => hy3Regs _ (slotReg_ne_of_ne hk hnext (by omega))
          (lt_ten_ne_slot (by simp) k hk).symm
    obtain ⟨z, vl, heL, hextZ, hspZ, hwfl, heql, hfitl, hrepl, hvall⟩ :=
      run_bound_body R M hord hcompat l hu.2.1 hnext _ specL hbelow (heRead.within.bounded hbdd2)
        hpos hy3z hy3o (hy3Hp ▸ hy3Mem ▸ hext1) (hy3Hp ▸ hsp1) hwf hfit (Expr.le_widthAt OI e W ρ)
        hwfe hwfeE haEq hfite
        (by rw [hy3Hp, ← hy2Hp, hy3Mem, hs0Eq, h1]; exact ha2)
        (by rw [hy3Hp, ← hy2Hp, hy3Mem, hs0Eq]; exact hvale2) hy3Env
        (by simpa only [Expr.widthAt, hee] using hW) (by simpa only [Expr.costAt, hee] using hSp)
    exact ⟨z, vl,
      (he1.seq (heTag.within.seq (heRead.within.seq (ExecWithin.branch_pos hcond heL)))).mono
        (by simp only [Expr.costAt, hee, Nat.mul_add]; omega),
      hextZ, by simpa only [Expr.costAt, hee] using hspZ, hwfl,
      by simpa only [Expr.eval, hee] using heql,
      by simpa only [Expr.widthAt, hee] using hfitl, hrepl, hvall⟩
  · rw [hve] at hwfe hfite hrepe2 hvale2 hy2T0; rw [hee] at hwfeE
    obtain ⟨-, hb2, -, bW, hcell2, hb2Rep⟩ := hrepe2
    have h1 : y2.mem (y2.regs rRes + 1) = bW := by simpa [Block.Realizes, Block.read] using hcell2 1
    obtain ⟨y3, heRead, hy3Mem, hs0Eq, hy3Regs⟩ :=
      ValMapValid.load_offset1 s0 rRes rTmp1 rOne y2 hy2o (hfitHp.of_le (by omega))
    have hy3Hp : y3.regs rHp = y.regs rHp :=
      (hy3Regs rHp (lt_ten_ne_slot (by simp) next hnext) (fin_ne_of_val_ne (by simp))).trans hy2Hp
    have hy3z : y3.regs rZero = 0 :=
      (hy3Regs rZero (lt_ten_ne_slot (by simp) next hnext) (fin_ne_of_val_ne (by simp))).trans hy2z
    have hy3o : y3.regs rOne = 1 :=
      (hy3Regs rOne (lt_ten_ne_slot (by simp) next hnext) (fin_ne_of_val_ne (by simp))).trans hy2o
    have hcond : ¬(Cond.eq rTmp0 rZero).Holds y3 := by
      have hT0 := hy3Regs rTmp0 (lt_ten_ne_slot (by simp) next hnext) (fin_ne_of_val_ne (by simp))
      simp [Cond.Holds, hT0, hy2T0, hy3z]
    have hy3Env : EnvRep OI keyOrd (BRep w) (y3.regs rHp) y3.mem env y3.regs ρ :=
      hy2Rep.frame_regs hbelow (by rw [hy3Hp, hy2Hp, hy3Mem]; exact PrefixFrame.refl le_rfl)
        fun k hk hlt => hy3Regs _ (slotReg_ne_of_ne hk hnext (by omega))
          (lt_ten_ne_slot (by simp) k hk).symm
    obtain ⟨z, vr, heR, hextZ, hspZ, hwfr, heqr, hfitr, hrepr, hvalr⟩ :=
      run_bound_body R M hord hcompat r hu.2.2 hnext _ specR hbelow (heRead.within.bounded hbdd2)
        hpos hy3z hy3o (hy3Hp ▸ hy3Mem ▸ hext1) (hy3Hp ▸ hsp1) hwf hfit (Expr.le_widthAt OI e W ρ)
        hwfe hwfeE hbEq hfite
        (by rw [hy3Hp, ← hy2Hp, hy3Mem, hs0Eq, h1]; exact hb2Rep)
        (by rw [hy3Hp, ← hy2Hp, hy3Mem, hs0Eq]; exact hvale2) hy3Env
        (by simpa only [Expr.widthAt, hee] using hW) (by simpa only [Expr.costAt, hee] using hSp)
    exact ⟨z, vr,
      (he1.seq (heTag.within.seq (heRead.within.seq (ExecWithin.branch_neg hcond heR)))).mono
        (by simp only [Expr.costAt, hee, Nat.mul_add]; omega),
      hextZ, by simpa only [Expr.costAt, hee] using hspZ, hwfr,
      by simpa only [Expr.eval, hee] using heqr,
      by simpa only [Expr.widthAt, hee] using hfitr, hrepr, hvalr⟩

/-- Compiled `.caseList` satisfies `CompileSpec`. -/
theorem compile_caseList (hord : LawfulMapEqFamily OI keyOrd)
    (hcompat : OpsMapCompatible OI keyOrd) {Γ : List (Ty B)} {t u : Ty B}
    (e : Expr O Γ (.list t)) (n : Expr O Γ u) (c : Expr O (t :: .list t :: Γ) u)
    (hu : UsesKeyOrd keyOrd (.caseList e n c))
    (env : RegEnv Γ (totalRegs rOp rMap totalSlots)) (next : ℕ)
    (h : next + (Expr.caseList e n c).regSlots ≤ totalSlots)
    (specE : CompileSpec R M e hu.left env next (by simp only [Expr.regSlots] at h; omega))
    (specN : CompileSpec R M n hu.right.left env next (by simp only [Expr.regSlots] at h; omega))
    (specC : CompileSpec R M c hu.right.right
      (RegEnv.cons (slotReg next (by simp only [Expr.regSlots] at h; omega))
        (RegEnv.cons (slotReg (next + 1) (by simp only [Expr.regSlots] at h; omega)) env))
      (next + 2) (by simp only [Expr.regSlots] at h; omega)) :
    CompileSpec R M (.caseList e n c) hu env next h := by
  intro w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep hW hSp
  have hnext : next < totalSlots := by simp only [Expr.regSlots] at h; omega
  have hnext1 : next + 1 < totalSlots := by simp only [Expr.regSlots] at h; omega
  have hT : 64 ≤ compileTimeFactor R M := le_max_left ..
  have hWe : e.widthAt OI W ρ ≤ w := by
    simp only [Expr.widthAt] at hW
    split at hW
    · exact (Expr.le_widthAt OI n _ ρ).trans hW
    · exact (Expr.le_widthAt OI c _ _).trans hW
  obtain ⟨y, ve, he1, hext1, hsp1, hwfe, heqe, hfite, hrepe, hvale⟩ :=
    specE w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep hWe
      (hSp.of_le (by simp only [Expr.costAt, Nat.mul_add]; omega))
  obtain ⟨hbdd1, hyz, hyo, hrep1, _⟩ := compileExpr_post R M hbelow hbdd hz ho he1 hext1 hrep
  have hwfeE := Expr.eval_wellFormed hord hcompat e hu.1 hwf
  cases hee : e.eval OI ρ with
  | nil =>
    rw [hee] at heqe
    cases heqe
    have hres0 : y.regs rRes = 0 := by
      generalize hpEq : y.regs rRes = p at hrepe
      cases hrepe; rfl
    have hcond : (Cond.eq rRes rZero).Holds y := by simp [Cond.Holds, hyz, hres0]
    obtain ⟨z, vn, he2, hext2, hsp2, hwfn, heqn, hfitn, hrepn, hvaln⟩ :=
      specN w (e.widthAt OI W ρ) y ρ hbelow hbdd1 (hpos.trans hext1.le) hyz hyo hwf
        (Env.fits_mono (Expr.le_widthAt OI e W ρ) ρ hfit) hrep1
        (by simpa only [Expr.widthAt, hee] using hW)
        (hSp.of_le (by simp only [Expr.costAt, hee, Nat.mul_add] at hsp1 ⊢; omega))
    exact ⟨z, vn,
      (he1.seq (ExecWithin.branch_pos hcond he2)).mono
        (by simp only [Expr.costAt, hee, Nat.mul_add]; omega),
      hext1.trans_frontier hext2,
      by simp only [Expr.costAt, hee, Nat.mul_add] at hsp1 hsp2 ⊢; omega,
      hwfn, by simpa only [Expr.eval, hee] using heqn,
      by simpa only [Expr.widthAt, hee] using hfitn, hrepn, hvaln⟩
  | cons a tl =>
    rw [hee] at heqe hwfeE
    cases heqe with
    | cons haEq htlEq =>
      rename_i a' tl'
      obtain ⟨hposP, hboundP, hrepHd, hrepTl⟩ :
          1 ≤ y.regs rRes ∧ y.regs rRes + 3 ≤ y.regs rHp ∧
          ValRep (BRep w) (y.regs rHp) y.mem t a' (y.mem (y.regs rRes)) ∧
          ValRep (BRep w) (y.regs rHp) y.mem (.list t) tl' (y.mem (y.regs rRes + 1)) :=
        match hrepe with
        | .cons (hdW := hdW) (tlPtr := tlPtr) hposP hboundP _ _ hcell hhd htl => by
          have h0 : y.mem (y.regs rRes) = hdW := by
            simpa [Block.Realizes, Block.read] using hcell 0
          have h1 : y.mem (y.regs rRes + 1) = tlPtr := by
            simpa [Block.Realizes, Block.read] using hcell 1
          exact ⟨hposP, hboundP, h0 ▸ hhd, h1 ▸ htl⟩
      have hcond : ¬(Cond.eq rRes rZero).Holds y := by simp [Cond.Holds, hyz]; omega
      let sHd : Fin (totalRegs rOp rMap totalSlots) := slotReg next hnext
      let sTl : Fin (totalRegs rOp rMap totalSlots) := slotReg (next + 1) hnext1
      set y2 := y.set sHd (y.mem (y.regs rRes))
      have heHd : Exec (B := .standard) w (ram[ sHd ← *rRes ]) y y2 1 := Exec.load
      have hbdd2 : y2.Bounded w := heHd.within.bounded hbdd1
      have hy2Hp : y2.regs rHp = y.regs rHp :=
        set_regs_of_ne y (lt_ten_ne_slot (by simp) next hnext) _
      have hy2z : y2.regs rZero = 0 :=
        (set_regs_of_ne y (lt_ten_ne_slot (by simp) next hnext) _).trans hyz
      have hy2o : y2.regs rOne = 1 :=
        (set_regs_of_ne y (lt_ten_ne_slot (by simp) next hnext) _).trans hyo
      have hy2Res : y2.regs rRes = y.regs rRes :=
        set_regs_of_ne y (lt_ten_ne_slot (by simp) next hnext) _
      have hy2Env : EnvRep OI keyOrd (BRep w) (y2.regs rHp) y2.mem env y2.regs ρ :=
        hy2Hp ▸ hrep1.set_slot hbelow hnext le_rfl _
      obtain ⟨y3, heTl, hy3Mem, hy3Tl, hy3Regs⟩ := ValMapValid.load_offset1 sTl rRes rTmp0 rOne y2
        hy2o ((hbdd1.1 rHp).of_le (by rw [hy2Res]; omega))
      have hy3Hp : y3.regs rHp = y.regs rHp :=
        (hy3Regs rHp (lt_ten_ne_slot (by simp) (next + 1) hnext1)
          (fin_ne_of_val_ne (by simp))).trans hy2Hp
      have hy3z : y3.regs rZero = 0 :=
        (hy3Regs rZero (lt_ten_ne_slot (by simp) (next + 1) hnext1)
          (fin_ne_of_val_ne (by simp))).trans hy2z
      have hy3o : y3.regs rOne = 1 :=
        (hy3Regs rOne (lt_ten_ne_slot (by simp) (next + 1) hnext1)
          (fin_ne_of_val_ne (by simp))).trans hy2o
      have hy3Hd : y3.regs sHd = y.mem (y.regs rRes) :=
        (hy3Regs sHd (slotReg_ne_of_ne hnext hnext1 (by omega))
          (lt_ten_ne_slot (by simp) next hnext).symm).trans (set_regs_self y sHd _)
      have hy3Tl' : y3.regs sTl = y.mem (y.regs rRes + 1) := by
        simpa only [y2, Data.set_mem, hy2Res] using hy3Tl
      have hy3Env : EnvRep OI keyOrd (BRep w) (y3.regs rHp) y3.mem env y3.regs ρ :=
        hy2Env.frame_regs hbelow (by rw [hy3Hp, hy2Hp, hy3Mem]; exact PrefixFrame.refl le_rfl)
          fun k hk hlt => hy3Regs _ (slotReg_ne_of_ne hk hnext1 (by omega))
            (lt_ten_ne_slot (by simp) k hk).symm
      have hbelowC :
          (RegEnv.cons (t := t) sHd (RegEnv.cons (t := .list t) sTl env)).Below (next + 2) := by
        intro _ v
        cases v with
        | zero => exact ⟨next, hnext, by omega, rfl⟩
        | succ v =>
          cases v with
          | zero => exact ⟨next + 1, hnext1, by omega, rfl⟩
          | succ v =>
            obtain ⟨k, hk, hlt, heq⟩ := hbelow v
            exact ⟨k, hk, by omega, heq⟩
      let ρ' : Env S (t :: .list t :: Γ) := .cons a' (.cons tl' ρ)
      let ρE : Env S (t :: .list t :: Γ) := .cons a (.cons tl ρ)
      have hwf' : EnvWellFormed OI keyOrd ρ' :=
        ⟨hwfe a' List.mem_cons_self, fun x hx => hwfe x (List.mem_cons_of_mem _ hx), hwf⟩
      have hwfE : EnvWellFormed OI keyOrd ρE :=
        ⟨hwfeE a List.mem_cons_self, fun x hx => hwfeE x (List.mem_cons_of_mem _ hx), hwf⟩
      have heqEnv : EnvEquiv OI keyOrd ρ' ρE := ⟨haEq, htlEq, EnvEquiv.refl hwf⟩
      have hcostEq := Expr.costAt_congr_envEquiv hord hcompat c hu.2.2 hwf' hwfE heqEnv
      have hwidthEq := Expr.widthAt_congr_envEquiv hord hcompat c hu.2.2 (e.widthAt OI W ρ)
        hwf' hwfE heqEnv
      have hevalEq := Expr.eval_congr_envEquiv hord hcompat c hu.2.2 hwf' hwfE heqEnv
      have hfitC : Env.Fits S (e.widthAt OI W ρ) ρ' :=
        ⟨hfite.2 a' List.mem_cons_self, Ty.fits_of_sublist (List.sublist_cons_self a' tl') hfite,
          Env.fits_mono (Expr.le_widthAt OI e W ρ) ρ hfit⟩
      have hrepC : EnvRep OI keyOrd (BRep w) (y3.regs rHp) y3.mem
          (RegEnv.cons sHd (RegEnv.cons sTl env)) y3.regs ρ' :=
        EnvRep.cons (by rw [hy3Hp, hy3Mem, hy3Hd]; exact hrepHd)
          (by rw [hy3Hp, hy3Mem, hy3Hd]; exact hvale.1)
          (EnvRep.cons (by rw [hy3Hp, hy3Mem, hy3Tl']; exact hrepTl)
            (by rw [hy3Hp, hy3Mem, hy3Tl']; exact hvale.2) hy3Env)
      obtain ⟨z, vc, heC, hext2, hsp2, hwfc, heqc, hfitc, hrepc, hvalc⟩ :=
        specC w (e.widthAt OI W ρ) y3 ρ' hbelowC (heTl.within.bounded hbdd2)
          (by rw [hy3Hp]; exact hpos.trans hext1.le) hy3z hy3o hwf' hfitC hrepC
          (by rw [hwidthEq]; simpa only [Expr.widthAt, hee] using hW)
          (hSp.of_le (by
            rw [hy3Hp, hcostEq]; simp only [ρE, Expr.costAt, hee, Nat.mul_add] at hsp1 ⊢; omega))
      exact ⟨z, vc,
        (he1.seq (ExecWithin.branch_neg hcond
          (heHd.within.seq (heTl.within.seq (hcostEq ▸ heC))))).mono
          (by simp only [ρE, Expr.costAt, hee, Nat.mul_add]; omega),
        hext1.trans_frontier (hy3Hp ▸ hy3Mem ▸ hext2),
        by rw [hy3Hp, hcostEq] at hsp2
           simp only [ρE, Expr.costAt, hee, Nat.mul_add] at hsp1 hsp2 ⊢; omega,
        hwfc, by simpa only [Expr.eval, hee] using heqc.trans hevalEq,
        by rw [hwidthEq] at hfitc; simpa only [Expr.widthAt, hee] using hfitc, hrepc, hvalc⟩

/-- Compiled `.letE` satisfies `CompileSpec`. -/
theorem compile_letE (hord : LawfulMapEqFamily OI keyOrd) (hcompat : OpsMapCompatible OI keyOrd)
    {Γ : List (Ty B)} {t u : Ty B} (e : Expr O Γ t) (b : Expr O (t :: Γ) u)
    (hu : UsesKeyOrd keyOrd (.letE e b)) (env : RegEnv Γ (totalRegs rOp rMap totalSlots))
    (next : ℕ) (h : next + (Expr.letE e b).regSlots ≤ totalSlots)
    (specE : CompileSpec R M e hu.left env next (by simp only [Expr.regSlots] at h; omega))
    (specB : CompileSpec R M b hu.right
      (RegEnv.cons (slotReg next (by simp only [Expr.regSlots] at h; omega)) env) (next + 1)
      (by simp only [Expr.regSlots] at h; omega)) :
    CompileSpec R M (.letE e b) hu env next h := by
  intro w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep hW hSp
  have hnext : next < totalSlots := by simp only [Expr.regSlots] at h; omega
  have hT : 64 ≤ compileTimeFactor R M := le_max_left ..
  obtain ⟨y, ve, he1, hext1, hsp1, hwfe, heqe, hfite, hrepe, hvale⟩ :=
    specE w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep
      ((Expr.le_widthAt OI b _ _).trans hW)
      (hSp.of_le (by simp only [Expr.costAt, Nat.mul_add]; omega))
  obtain ⟨hbdd1, hyz, hyo, hrep1, _⟩ := compileExpr_post R M hbelow hbdd hz ho he1 hext1 hrep
  obtain ⟨heS, hbdd2, hy2Hp, hy2z, hy2o, hy2Mem, _, hs0Rep, hs0Val, hrep2⟩ :=
    save_res_slot hbelow hnext hbdd1 hyz hyo hrep1 hrepe hvale
  obtain ⟨z, vb, heB, hextZ, hspZ, hwfb, heqb, hfitb, hrepb, hvalb⟩ :=
    run_bound_body R M hord hcompat b hu.2 hnext _ specB hbelow hbdd2 hpos hy2z hy2o
      (hy2Hp ▸ hy2Mem ▸ hext1) (hy2Hp ▸ hsp1) hwf hfit (Expr.le_widthAt OI e W ρ) hwfe
      (Expr.eval_wellFormed hord hcompat e hu.1 hwf) heqe hfite hs0Rep hs0Val hrep2
      hW (by simpa only [Expr.costAt] using hSp)
  exact ⟨z, vb,
    (he1.seq (heS.seq heB)).mono (by simp only [Expr.costAt, Nat.mul_add]; omega),
    hextZ, by simpa only [Expr.costAt] using hspZ, hwfb, heqb, hfitb, hrepb, hvalb⟩

/-! ## 6. Atomic Operations, List Constructors, and Persistent Maps -/

private theorem copy_bank_teardown {w : ℕ} (y : Data (totalRegs rOp rMap totalSlots))
    (srcHp srcRes : Fin (totalRegs rOp rMap totalSlots)) (hne : srcRes ≠ rHp) :
    ∃ z, ExecWithin (B := .standard) w (ram[ rHp ← srcHp; rRes ← srcRes ]) y z 2 ∧
      z.regs rHp = y.regs srcHp ∧ z.regs rRes = y.regs srcRes ∧ z.mem = y.mem := by
  set y1 := y.set rHp (y.regs srcHp)
  set z := y1.set rRes (y1.regs srcRes)
  exact ⟨z, ExecWithin.copy.seq ExecWithin.copy,
    (set_regs_of_ne y1 (fin_ne_of_val_ne (by simp)) _).trans (set_regs_self y _ _),
    (set_regs_self y1 _ _).trans (set_regs_of_ne y hne _), rfl⟩

private theorem copy_op_inputs_cont {w Tpost : ℕ} (y : Data (totalRegs rOp rMap totalSlots))
    (post : Code .standard (totalRegs rOp rMap totalSlots))
    {P : Data (totalRegs rOp rMap totalSlots) → Prop}
    (hbdd : y.Bounded w) (hyo : y.regs rOne = 1)
    (hpost : ∀ y4 : Data (totalRegs rOp rMap totalSlots),
      y4.Bounded w → y4.mem = y.mem →
      y4.regs (opBank R.argReg) = y.regs rRes →
      y4.regs (opBank R.hpReg) = y.regs rHp →
      y4.regs (opBank R.oneReg) = 1 →
      ∃ z, ExecWithin w post y4 z Tpost ∧ P z) :
    let oArg : Fin (totalRegs rOp rMap totalSlots) := opBank R.argReg
    let oHp : Fin (totalRegs rOp rMap totalSlots) := opBank R.hpReg
    let oOne : Fin (totalRegs rOp rMap totalSlots) := opBank R.oneReg
    ∃ z, ExecWithin (B := .standard) w
        (ram[ oArg ← rRes; oHp ← rHp; oOne ← rOne; ⟪post⟫ ]) y z (3 + Tpost) ∧ P z := by
  intro oArg oHp oOne
  have hnd := R.inputRegs_nodup.map (opBank_injective (rOp := rOp) (rMap := rMap)
    (totalSlots := totalSlots))
  simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
    or_false, not_or, ← ne_eq] at hnd
  obtain ⟨⟨hArgHp, hArgOne⟩, hHpOne, _⟩ := hnd
  set y2 := y.set oArg (y.regs rRes)
  set y3 := y2.set oHp (y2.regs rHp)
  set y4 := y3.set oOne (y3.regs rOne)
  have heSetup : ExecWithin (B := .standard) w (ram[ oArg ← rRes; oHp ← rHp; oOne ← rOne ])
      y y4 3 := ExecWithin.copy.seq (ExecWithin.copy.seq ExecWithin.copy)
  have hy2Hp : y2.regs rHp = y.regs rHp := set_regs_of_ne y (lt_ten_ne_opBank (by simp) _) _
  have hy2o : y2.regs rOne = 1 := (set_regs_of_ne y (lt_ten_ne_opBank (by simp) _) _).trans hyo
  have hy3o : y3.regs rOne = 1 := (set_regs_of_ne y2 (lt_ten_ne_opBank (by simp) _) _).trans hy2o
  obtain ⟨z, heP, hPz⟩ := hpost y4 (heSetup.bounded hbdd) rfl
    ((set_regs_of_ne y3 hArgOne _).trans ((set_regs_of_ne y2 hArgHp _).trans (set_regs_self y _ _)))
    ((set_regs_of_ne y3 hHpOne _).trans ((set_regs_self y2 _ _).trans hy2Hp))
    ((set_regs_self y3 _ _).trans hy3o)
  exact ⟨z, (ExecWithin.copy.seq (ExecWithin.copy.seq (ExecWithin.copy.seq heP))).mono (by omega),
    hPz⟩

private theorem copy_mapGet_inputs_cont {w Tpost : ℕ} (y : Data (totalRegs rOp rMap totalSlots))
    (s0 : Fin (totalRegs rOp rMap totalSlots))
    (post : Code .standard (totalRegs rOp rMap totalSlots))
    {P : Data (totalRegs rOp rMap totalSlots) → Prop}
    (hbdd : y.Bounded w) (hyz : y.regs rZero = 0) (hyo : y.regs rOne = 1)
    (hpost : ∀ y5 : Data (totalRegs rOp rMap totalSlots),
      y5.Bounded w → y5.mem = y.mem →
      y5.regs (mapBank M.mapReg) = y.regs s0 →
      y5.regs (mapBank M.keyReg) = y.regs rRes →
      y5.regs (mapBank M.hpReg) = y.regs rHp →
      y5.regs (mapBank M.zeroReg) = 0 →
      y5.regs (mapBank M.oneReg) = 1 →
      ∃ z, ExecWithin w post y5 z Tpost ∧ P z) :
    let mMap : Fin (totalRegs rOp rMap totalSlots) := mapBank M.mapReg
    let mKey : Fin (totalRegs rOp rMap totalSlots) := mapBank M.keyReg
    let mHp : Fin (totalRegs rOp rMap totalSlots) := mapBank M.hpReg
    let mZero : Fin (totalRegs rOp rMap totalSlots) := mapBank M.zeroReg
    let mOne : Fin (totalRegs rOp rMap totalSlots) := mapBank M.oneReg
    ∃ z, ExecWithin (B := .standard) w
        (ram[ mMap ← s0; mKey ← rRes; mHp ← rHp; mZero ← rZero; mOne ← rOne; ⟪post⟫ ])
        y z (5 + Tpost) ∧ P z := by
  intro mMap mKey mHp mZero mOne
  have hnd := M.inputRegs_nodup.map (mapBank_injective (rOp := rOp) (rMap := rMap)
    (totalSlots := totalSlots))
  simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
    or_false, not_or, ← ne_eq] at hnd
  obtain ⟨⟨hMK, _, hMHp, hMZ, hMO⟩, ⟨_, hKHp, hKZ, hKO⟩, _, ⟨hHpZ, hHpO⟩, hZO, _⟩ := hnd
  set y1 := y.set mMap (y.regs s0)
  set y2 := y1.set mKey (y1.regs rRes)
  set y3 := y2.set mHp (y2.regs rHp)
  set y4 := y3.set mZero (y3.regs rZero)
  set y5 := y4.set mOne (y4.regs rOne)
  have heSetup : ExecWithin (B := .standard) w
      (ram[ mMap ← s0; mKey ← rRes; mHp ← rHp; mZero ← rZero; mOne ← rOne ]) y y5 5 :=
    ExecWithin.copy.seq (ExecWithin.copy.seq (ExecWithin.copy.seq
      (ExecWithin.copy.seq ExecWithin.copy)))
  have hy1Res : y1.regs rRes = y.regs rRes := set_regs_of_ne y (lt_ten_ne_mapBank (by simp) _) _
  have hy2Hp : y2.regs rHp = y.regs rHp :=
    (set_regs_of_ne y1 (lt_ten_ne_mapBank (by simp) _) _).trans
      (set_regs_of_ne y (lt_ten_ne_mapBank (by simp) _) _)
  have hy3z : y3.regs rZero = 0 :=
    (set_regs_of_ne y2 (lt_ten_ne_mapBank (by simp) _) _).trans
      ((set_regs_of_ne y1 (lt_ten_ne_mapBank (by simp) _) _).trans
        ((set_regs_of_ne y (lt_ten_ne_mapBank (by simp) _) _).trans hyz))
  have hy4o : y4.regs rOne = 1 :=
    (set_regs_of_ne y3 (lt_ten_ne_mapBank (by simp) _) _).trans
      ((set_regs_of_ne y2 (lt_ten_ne_mapBank (by simp) _) _).trans
        ((set_regs_of_ne y1 (lt_ten_ne_mapBank (by simp) _) _).trans
          ((set_regs_of_ne y (lt_ten_ne_mapBank (by simp) _) _).trans hyo)))
  obtain ⟨z, heP, hPz⟩ := hpost y5 (heSetup.bounded hbdd) rfl
    ((set_regs_of_ne y4 hMO _).trans ((set_regs_of_ne y3 hMZ _).trans
      ((set_regs_of_ne y2 hMHp _).trans ((set_regs_of_ne y1 hMK _).trans (set_regs_self y _ _)))))
    ((set_regs_of_ne y4 hKO _).trans ((set_regs_of_ne y3 hKZ _).trans
      ((set_regs_of_ne y2 hKHp _).trans ((set_regs_self y1 _ _).trans hy1Res))))
    ((set_regs_of_ne y4 hHpO _).trans ((set_regs_of_ne y3 hHpZ _).trans
      ((set_regs_self y2 _ _).trans hy2Hp)))
    ((set_regs_of_ne y4 hZO _).trans ((set_regs_self y3 _ _).trans hy3z))
    ((set_regs_self y4 _ _).trans hy4o)
  exact ⟨z, (ExecWithin.copy.seq (ExecWithin.copy.seq (ExecWithin.copy.seq
    (ExecWithin.copy.seq (ExecWithin.copy.seq heP))))).mono (by omega), hPz⟩

private theorem copy_mapSet_inputs_cont {w Tpost : ℕ} (y : Data (totalRegs rOp rMap totalSlots))
    (s0 s1 : Fin (totalRegs rOp rMap totalSlots)) (hs1 : s1 ≠ mapBank M.mapReg)
    (post : Code .standard (totalRegs rOp rMap totalSlots))
    {P : Data (totalRegs rOp rMap totalSlots) → Prop}
    (hbdd : y.Bounded w) (hyz : y.regs rZero = 0) (hyo : y.regs rOne = 1)
    (hpost : ∀ y6 : Data (totalRegs rOp rMap totalSlots),
      y6.Bounded w → y6.mem = y.mem →
      y6.regs (mapBank M.mapReg) = y.regs s0 →
      y6.regs (mapBank M.keyReg) = y.regs s1 →
      y6.regs (mapBank M.valReg) = y.regs rRes →
      y6.regs (mapBank M.hpReg) = y.regs rHp →
      y6.regs (mapBank M.zeroReg) = 0 →
      y6.regs (mapBank M.oneReg) = 1 →
      ∃ z, ExecWithin w post y6 z Tpost ∧ P z) :
    let mMap : Fin (totalRegs rOp rMap totalSlots) := mapBank M.mapReg
    let mKey : Fin (totalRegs rOp rMap totalSlots) := mapBank M.keyReg
    let mVal : Fin (totalRegs rOp rMap totalSlots) := mapBank M.valReg
    let mHp : Fin (totalRegs rOp rMap totalSlots) := mapBank M.hpReg
    let mZero : Fin (totalRegs rOp rMap totalSlots) := mapBank M.zeroReg
    let mOne : Fin (totalRegs rOp rMap totalSlots) := mapBank M.oneReg
    ∃ z, ExecWithin (B := .standard) w
        (ram[ mMap ← s0; mKey ← s1; mVal ← rRes; mHp ← rHp; mZero ← rZero; mOne ← rOne; ⟪post⟫ ])
        y z (6 + Tpost) ∧ P z := by
  intro mMap mKey mVal mHp mZero mOne
  have hnd := M.inputRegs_nodup.map (mapBank_injective (rOp := rOp) (rMap := rMap)
    (totalSlots := totalSlots))
  simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
    or_false, not_or, ← ne_eq] at hnd
  obtain ⟨⟨hMK, hMV, hMHp, hMZ, hMO⟩, ⟨hKV, hKHp, hKZ, hKO⟩,
    ⟨hVHp, hVZ, hVO⟩, ⟨hHpZ, hHpO⟩, hZO, _⟩ := hnd
  set y1 := y.set mMap (y.regs s0)
  set y2 := y1.set mKey (y1.regs s1)
  set y3 := y2.set mVal (y2.regs rRes)
  set y4 := y3.set mHp (y3.regs rHp)
  set y5 := y4.set mZero (y4.regs rZero)
  set y6 := y5.set mOne (y5.regs rOne)
  have heSetup : ExecWithin (B := .standard) w
      (ram[ mMap ← s0; mKey ← s1; mVal ← rRes; mHp ← rHp; mZero ← rZero; mOne ← rOne ]) y y6 6 :=
    ExecWithin.copy.seq (ExecWithin.copy.seq (ExecWithin.copy.seq
      (ExecWithin.copy.seq (ExecWithin.copy.seq ExecWithin.copy))))
  have hy1s1 : y1.regs s1 = y.regs s1 := set_regs_of_ne y hs1 _
  have hy2Res : y2.regs rRes = y.regs rRes :=
    (set_regs_of_ne y1 (lt_ten_ne_mapBank (by simp) _) _).trans
      (set_regs_of_ne y (lt_ten_ne_mapBank (by simp) _) _)
  have hy3Hp : y3.regs rHp = y.regs rHp :=
    (set_regs_of_ne y2 (lt_ten_ne_mapBank (by simp) _) _).trans
      ((set_regs_of_ne y1 (lt_ten_ne_mapBank (by simp) _) _).trans
        (set_regs_of_ne y (lt_ten_ne_mapBank (by simp) _) _))
  have hy4z : y4.regs rZero = 0 :=
    (set_regs_of_ne y3 (lt_ten_ne_mapBank (by simp) _) _).trans
      ((set_regs_of_ne y2 (lt_ten_ne_mapBank (by simp) _) _).trans
        ((set_regs_of_ne y1 (lt_ten_ne_mapBank (by simp) _) _).trans
          ((set_regs_of_ne y (lt_ten_ne_mapBank (by simp) _) _).trans hyz)))
  have hy5o : y5.regs rOne = 1 :=
    (set_regs_of_ne y4 (lt_ten_ne_mapBank (by simp) _) _).trans
      ((set_regs_of_ne y3 (lt_ten_ne_mapBank (by simp) _) _).trans
        ((set_regs_of_ne y2 (lt_ten_ne_mapBank (by simp) _) _).trans
          ((set_regs_of_ne y1 (lt_ten_ne_mapBank (by simp) _) _).trans
            ((set_regs_of_ne y (lt_ten_ne_mapBank (by simp) _) _).trans hyo))))
  obtain ⟨z, heP, hPz⟩ := hpost y6 (heSetup.bounded hbdd) rfl
    ((set_regs_of_ne y5 hMO _).trans ((set_regs_of_ne y4 hMZ _).trans
      ((set_regs_of_ne y3 hMHp _).trans ((set_regs_of_ne y2 hMV _).trans
        ((set_regs_of_ne y1 hMK _).trans (set_regs_self y _ _))))))
    ((set_regs_of_ne y5 hKO _).trans ((set_regs_of_ne y4 hKZ _).trans
      ((set_regs_of_ne y3 hKHp _).trans ((set_regs_of_ne y2 hKV _).trans
        ((set_regs_self y1 _ _).trans hy1s1)))))
    ((set_regs_of_ne y5 hVO _).trans ((set_regs_of_ne y4 hVZ _).trans
      ((set_regs_of_ne y3 hVHp _).trans ((set_regs_self y2 _ _).trans hy2Res))))
    ((set_regs_of_ne y5 hHpO _).trans ((set_regs_of_ne y4 hHpZ _).trans
      ((set_regs_self y3 _ _).trans hy3Hp)))
    ((set_regs_of_ne y5 hZO _).trans ((set_regs_self y4 _ _).trans hy4z))
    ((set_regs_self y5 _ _).trans hy5o)
  exact ⟨z, (ExecWithin.copy.seq (ExecWithin.copy.seq (ExecWithin.copy.seq
    (ExecWithin.copy.seq (ExecWithin.copy.seq (ExecWithin.copy.seq heP)))))).mono (by omega), hPz⟩

/-- Compiled `.op` satisfies `CompileSpec`. -/
theorem compile_op (hO : OI.SizeHonest) (hord : LawfulMapEqFamily OI keyOrd)
    (hcompat : OpsMapCompatible OI keyOrd) (hOpValid : OpsMapValid OI keyOrd BRep)
    {Γ : List (Ty B)} (o : O.Op) (a : Expr O Γ (O.dom o)) (hu : UsesKeyOrd keyOrd (.op o a))
    (env : RegEnv Γ (totalRegs rOp rMap totalSlots)) (next : ℕ)
    (h : next + (Expr.op o a).regSlots ≤ totalSlots)
    (specA : CompileSpec R M a hu env next (by simpa [Expr.regSlots] using h)) :
    CompileSpec R M (.op o a) hu env next h := by
  intro w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep hW hSp
  have hSR : R.spaceFactor ≤ compileSpaceFactor R M := (le_max_left ..).trans (le_max_right ..)
  have hTR : R.timeFactor + 6 ≤ compileTimeFactor R M := (le_max_left ..).trans (le_max_right ..)
  have hcost : (Expr.op o a).costAt OI ρ = a.costAt OI ρ + (O.cost o + 1) := by
    simp only [Expr.costAt]; omega
  obtain ⟨y, va, he1, hext1, hsp1, hwfa, heqa, hfita, hrepa, _⟩ :=
    specA w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep
      (by simp only [Expr.widthAt] at hW; omega) (hSp.of_le (by rw [hcost, Nat.mul_add]; omega))
  obtain ⟨hbdd1, _, hyo, _, _⟩ := compileExpr_post R M hbelow hbdd hz ho he1 hext1 hrep
  let oHp : Fin (totalRegs rOp rMap totalSlots) := opBank R.hpReg
  let oRes : Fin (totalRegs rOp rMap totalSlots) := opBank R.resReg
  obtain ⟨z, heRest, hzP⟩ := copy_op_inputs_cont R (Tpost := R.timeFactor * (O.cost o + 1) + 2) y
    (ram[ ⟪(R.code o).rename opBank⟫; rHp ← oHp; rRes ← oRes ])
    (P := fun z => PrefixFrame (x.regs rHp) (x.regs rHp) (z.regs rHp) x.mem z.mem ∧
      z.regs rHp ≤ x.regs rHp + compileSpaceFactor R M * (Expr.op o a).costAt OI ρ ∧
      ValRep (BRep w) (z.regs rHp) z.mem (O.cod o) (OI.eval o va) (z.regs rRes))
    hbdd1 hyo (fun y4 hbdd4 hy4Mem hy4Arg hy4Hp hy4One => by
      have hspMul : R.spaceFactor * (O.cost o + 1) ≤ compileSpaceFactor R M * (O.cost o + 1) :=
        Nat.mul_le_mul_right _ hSR
      have hspSum : compileSpaceFactor R M * (Expr.op o a).costAt OI ρ =
          compileSpaceFactor R M * a.costAt OI ρ + compileSpaceFactor R M * (O.cost o + 1) := by
        rw [hcost, Nat.mul_add]
      obtain ⟨y5, heOp, hextOp, hspOp, hrepOp⟩ :=
        (R.rename opBank (opBank_injective (rOp := rOp) (rMap := rMap)
          (totalSlots := totalSlots))).exec w o y4 va (a.widthAt OI W ρ) hbdd4
          (by dsimp only [UniformOpsRealization.rename]; rw [hy4Hp]; exact hpos.trans hext1.le)
          hy4One hfita hW
          (by dsimp only [UniformOpsRealization.rename]; rw [hy4Hp, hy4Arg, hy4Mem]; exact hrepa)
          (hSp.of_le (by
            dsimp only [UniformOpsRealization.rename]; rw [hy4Hp, hspSum]; omega))
      dsimp only [UniformOpsRealization.rename] at heOp hextOp hspOp hrepOp
      obtain ⟨z, heTear, hzHp, hzRes, hzMem⟩ :=
        copy_bank_teardown y5 (opBank R.hpReg) (opBank R.resReg) (lt_ten_ne_opBank (by simp) _).symm
      exact ⟨z, heOp.seq heTear,
        hext1.trans_frontier (by rw [hzHp, hzMem]; simpa only [hy4Hp, hy4Mem] using hextOp),
        by rw [hzHp, hspSum]; rw [hy4Hp] at hspOp; omega,
        by rw [hzHp, hzRes, hzMem]; exact hrepOp⟩)
  have htm : (R.timeFactor + 6) * (O.cost o + 1) ≤ compileTimeFactor R M * (O.cost o + 1) :=
    Nat.mul_le_mul_right _ hTR
  have htmSum : compileTimeFactor R M * (Expr.op o a).costAt OI ρ =
      compileTimeFactor R M * a.costAt OI ρ + compileTimeFactor R M * (O.cost o + 1) := by
    rw [hcost, Nat.mul_add]
  exact ⟨z, OI.eval o va,
    (he1.seq heRest).mono (by rw [htmSum]; rw [Nat.add_mul] at htm; omega),
    hzP.1, hzP.2.1, hcompat.wellFormed_cod o va hwfa,
    hcompat.respects_equiv o va (a.eval OI ρ) hwfa
      (Expr.eval_wellFormed hord hcompat a hu hwf) heqa,
    hO o va (a.widthAt OI W ρ) hfita,
    hzP.2.2, hOpValid w o (z.regs rHp) z.mem va (z.regs rRes) hzP.2.2⟩

/-- Compiled `.cons` satisfies `CompileSpec`. -/
theorem compile_cons {Γ : List (Ty B)} {t : Ty B} (a : Expr O Γ t) (l : Expr O Γ (.list t))
    (hu : UsesKeyOrd keyOrd (.cons a l)) (env : RegEnv Γ (totalRegs rOp rMap totalSlots))
    (next : ℕ) (h : next + (Expr.cons a l).regSlots ≤ totalSlots)
    (specA : CompileSpec R M a hu.left env next (by simp only [Expr.regSlots] at h; omega))
    (specL : CompileSpec R M l hu.right env (next + 1) (by simp only [Expr.regSlots] at h; omega)) :
    CompileSpec R M (.cons a l) hu env next h := by
  intro w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep hW hSp
  have hnext : next < totalSlots := by simp only [Expr.regSlots] at h; omega
  have hT : 64 ≤ compileTimeFactor R M := le_max_left ..
  have hS : 6 ≤ compileSpaceFactor R M := le_max_left ..
  let s0 : Fin (totalRegs rOp rMap totalSlots) := slotReg next hnext
  obtain ⟨z, he, v', hextZ, hspZ, hwfZ, heqZ, hfitZ, hrepZ, hvalZ⟩ :=
    eval_two_seq_cont R M (Tpost := 15) hnext hbelow specA specL
      (allocCons rHp rRes rTmp0 rTmp1 rZero rOne s0 rRes)
      (P := fun z => ∃ v' : (Ty.list t).denote S,
        PrefixFrame (x.regs rHp) (x.regs rHp) (z.regs rHp) x.mem z.mem ∧
        z.regs rHp ≤ x.regs rHp + compileSpaceFactor R M * (Expr.cons a l).costAt OI ρ ∧
        WellFormedVal OI keyOrd (.list t) v' ∧
        SemEquiv OI keyOrd (.list t) v' ((Expr.cons a l).eval OI ρ) ∧
        (Ty.list t).Fits S ((Expr.cons a l).widthAt OI W ρ) v' ∧
        ValRep (BRep w) (z.regs rHp) z.mem (.list t) v' (z.regs rRes) ∧
        ValMapValid OI keyOrd (BRep w) (z.regs rHp) z.mem (.list t) v' (z.regs rRes))
      hbdd hpos hz ho hwf hfit hrep
      (by simp only [Expr.widthAt] at hW; omega) (by simp only [Expr.widthAt] at hW; omega)
      (hSp.of_le (by simp only [Expr.costAt, Nat.mul_add]; omega))
      (fun y va vl _ hposy hzy hoy hext hsp hwfa hwfl heqa heql hfita hfitl hrepa hvala hrepl
          hvall _ => by
        have hlenEq : vl.length = (l.eval OI ρ).length := heql.length_eq
        have hfitLen : Fits w (vl.length + 1) :=
          fits_of_bitLength_le (by rw [hlenEq]; simp only [Expr.widthAt] at hW; omega)
        have hfitCons : (Ty.list t).Fits S ((Expr.cons a l).widthAt OI W ρ) (va :: vl) := by
          simpa only [Expr.widthAt, hlenEq] using Ty.fits_cons hfita hfitl
        obtain ⟨z, hez, hzHp, hext2, hzRep, hzHd, hzTl, _⟩ :=
          ValMapValid.allocCons rHp rRes rTmp0 rTmp1 rZero rOne s0 rRes y hposy
            (fin_ne_of_val_ne (by simp)) (fin_ne_of_val_ne (by simp))
            (fin_ne_of_val_ne (by simp)) (fin_ne_of_val_ne (by simp))
            (fin_ne_of_val_ne (by simp)) (fin_ne_of_val_ne (by simp))
            (fin_ne_of_val_ne (by simp)) (lt_ten_ne_slot (by simp) next hnext).symm
            (lt_ten_ne_slot (by simp) next hnext).symm (fin_ne_of_val_ne (by simp))
            (fin_ne_of_val_ne (by simp)) (fin_ne_of_val_ne (by simp)) hzy hoy
            (hSp.of_le (by simp only [Expr.costAt, Nat.mul_add] at hsp ⊢; omega))
            hfitLen hrepa hrepl
        refine ⟨z, hez, va :: vl, hext.trans_frontier hext2,
          by rw [hzHp]; simp only [Expr.costAt, Nat.mul_add] at hsp ⊢; omega,
          fun u hu' => ?_, .cons heqa heql, hfitCons, hzRep,
          ⟨by rw [hzHd]; exact ValMapValid.frame hext2 hrepa hvala,
           by rw [hzTl]; exact ValMapValid.frame hext2 hrepl hvall⟩⟩
        rcases List.mem_cons.1 hu' with rfl | hu'
        · exact hwfa
        · exact hwfl u hu')
  exact ⟨z, v', he.mono (by simp only [Expr.costAt, Nat.mul_add]; omega),
    hextZ, hspZ, hwfZ, heqZ, hfitZ, hrepZ, hvalZ⟩

/-- Compiled `.len` satisfies `CompileSpec`. -/
theorem compile_len {Γ : List (Ty B)} {t : Ty B} (l : Expr O Γ (.list t))
    (hu : UsesKeyOrd keyOrd (.len l)) (env : RegEnv Γ (totalRegs rOp rMap totalSlots))
    (next : ℕ) (h : next + (Expr.len l).regSlots ≤ totalSlots)
    (specL : CompileSpec R M l hu env next (by simpa [Expr.regSlots] using h)) :
    CompileSpec R M (.len l) hu env next h := by
  intro w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep hW hSp
  have hT : 64 ≤ compileTimeFactor R M := le_max_left ..
  obtain ⟨y, vl, he1, hext1, hsp1, _, heql, hfitl, hrepl, _⟩ :=
    specL w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep hW
      (hSp.of_le (by simp only [Expr.costAt, Nat.mul_add]; omega))
  obtain ⟨_, hyz, _, _, _⟩ := compileExpr_post R M hbelow hbdd hz ho he1 hext1 hrep
  obtain ⟨z, he2, hzRes, hzMem, hzRegs⟩ :=
    ValRep.listLen_execWithin rRes rRes rTmp0 rZero y (fin_ne_of_val_ne (by simp)) hyz
      (hSp.of_le (by simp only [Expr.costAt, Nat.mul_add] at hsp1 ⊢; omega)) hrepl
  have hzHp : z.regs rHp = y.regs rHp :=
    hzRegs rHp (fin_ne_of_val_ne (by simp)) (fin_ne_of_val_ne (by simp))
  exact ⟨z, vl.length, (he1.seq he2).mono (by simp only [Expr.costAt, Nat.mul_add]; omega),
    hzHp ▸ hzMem ▸ hext1, by rw [hzHp]; simp only [Expr.costAt, Nat.mul_add] at hsp1 ⊢; omega,
    trivial, heql.length_eq, Ty.fits_length hfitl,
    ⟨hzRes, fits_of_bitLength_le (hfitl.1.trans hW)⟩, trivial⟩

/-- Compiled `.mGet` satisfies `CompileSpec`. -/
theorem compile_mGet (hord : LawfulMapEqFamily OI keyOrd) (hcompat : OpsMapCompatible OI keyOrd)
    {Γ : List (Ty B)} {cap : ℕ} {k v : Ty B} (eqE ltE : Expr O [k, k] .bool)
    (m : Expr O Γ (.map cap k v)) (key : Expr O Γ k)
    (hu : UsesKeyOrd keyOrd (.mGet eqE ltE m key))
    (env : RegEnv Γ (totalRegs rOp rMap totalSlots)) (next : ℕ)
    (h : next + (Expr.mGet eqE ltE m key).regSlots ≤ totalSlots)
    (specM : CompileSpec R M m hu.right.right.right.left env next
      (by simp only [Expr.regSlots] at h; omega))
    (specK : CompileSpec R M key hu.right.right.right.right env (next + 1)
      (by simp only [Expr.regSlots] at h; omega)) :
    CompileSpec R M (.mGet eqE ltE m key) hu env next h := by
  intro w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep hW hSp
  have ⟨hko, hkf, hvf, hum, huk⟩ := hu
  have hnext : next < totalSlots := by simp only [Expr.regSlots] at h; omega
  have hSM : M.spaceFactor ≤ compileSpaceFactor R M := (le_max_right ..).trans (le_max_right ..)
  have hTM : M.timeFactor + 10 ≤ compileTimeFactor R M := (le_max_right ..).trans (le_max_right ..)
  have hov : 1 ≤ mapGetOverhead cap eqE.cost ltE.cost := by simp [mapGetOverhead]
  let s0 : Fin (totalRegs rOp rMap totalSlots) := slotReg next hnext
  let mMap : Fin (totalRegs rOp rMap totalSlots) := mapBank M.mapReg
  let mKey : Fin (totalRegs rOp rMap totalSlots) := mapBank M.keyReg
  let mHp : Fin (totalRegs rOp rMap totalSlots) := mapBank M.hpReg
  let mZero : Fin (totalRegs rOp rMap totalSlots) := mapBank M.zeroReg
  let mOne : Fin (totalRegs rOp rMap totalSlots) := mapBank M.oneReg
  let mRes : Fin (totalRegs rOp rMap totalSlots) := mapBank M.resReg
  have hcost : (Expr.mGet eqE ltE m key).costAt OI ρ =
      (m.costAt OI ρ + key.costAt OI ρ) + mapGetOverhead cap eqE.cost ltE.cost := rfl
  have hspSum : compileSpaceFactor R M * (Expr.mGet eqE ltE m key).costAt OI ρ =
      compileSpaceFactor R M * (m.costAt OI ρ + key.costAt OI ρ) +
        compileSpaceFactor R M * mapGetOverhead cap eqE.cost ltE.cost := by
    rw [hcost, Nat.mul_add]
  have htmSum : compileTimeFactor R M * (Expr.mGet eqE ltE m key).costAt OI ρ =
      compileTimeFactor R M * (m.costAt OI ρ + key.costAt OI ρ) +
        compileTimeFactor R M * mapGetOverhead cap eqE.cost ltE.cost := by
    rw [hcost, Nat.mul_add]
  obtain ⟨z, he, v', hextZ, hspZ, hwfZ, heqZ, hfitZ, hrepZ⟩ := eval_two_seq_cont R M
    (Tpost := 5 + (M.timeFactor * mapGetOverhead cap eqE.cost ltE.cost + 2)) hnext hbelow
    specM specK
    (ram[ mMap ← s0; mKey ← rRes; mHp ← rHp; mZero ← rZero; mOne ← rOne;
          ⟪(M.getCode cap k v ⟨eqE, ltE⟩ (keyOrd_eq_some_of_uses hu.left)).rename mapBank⟫;
          rHp ← mHp; rRes ← mRes ])
    (P := fun z => ∃ v' : (Ty.opt v).denote S,
      PrefixFrame (x.regs rHp) (x.regs rHp) (z.regs rHp) x.mem z.mem ∧
      z.regs rHp ≤ x.regs rHp + compileSpaceFactor R M * (Expr.mGet eqE ltE m key).costAt OI ρ ∧
      WellFormedVal OI keyOrd (.opt v) v' ∧
      SemEquiv OI keyOrd (.opt v) v' ((Expr.mGet eqE ltE m key).eval OI ρ) ∧
      (Ty.opt v).Fits S ((Expr.mGet eqE ltE m key).widthAt OI W ρ) v' ∧
      ValRep (BRep w) (z.regs rHp) z.mem (.opt v) v' (z.regs rRes))
    hbdd hpos hz ho hwf hfit hrep
    (by simp only [Expr.widthAt] at hW; omega) (by simp only [Expr.widthAt] at hW; omega)
    (hSp.of_le (by rw [hspSum]; omega))
    (fun y vm vk hbddy hposy hzy hoy hext hsp hwfm hwfk heqm heqk hfitm hfitk hrepm hvalm hrepk
        _ _ =>
      copy_mapGet_inputs_cont M (Tpost := M.timeFactor * mapGetOverhead cap eqE.cost ltE.cost + 2)
        y s0 (ram[ ⟪(M.getCode cap k v ⟨eqE, ltE⟩ (keyOrd_eq_some_of_uses hu.left)).rename mapBank⟫;
                   rHp ← mHp; rRes ← mRes ])
        hbddy hzy hoy (fun y5 hbdd5 hy5Mem hy5M hy5K hy5Hp hy5Z hy5O => by
          have hspMul : M.spaceFactor * mapGetOverhead cap eqE.cost ltE.cost ≤
              compileSpaceFactor R M * mapGetOverhead cap eqE.cost ltE.cost :=
            Nat.mul_le_mul_right _ hSM
          obtain ⟨yG, res, heG, hextG, hspG, hwfR, heqR, hfitR, hrepR⟩ :=
            (M.rename mapBank (mapBank_injective (rOp := rOp) (rMap := rMap)
              (totalSlots := totalSlots))).get_exec w cap k v ⟨eqE, ltE⟩
              (keyOrd_eq_some_of_uses hu.left) y5 vm vk
              (max (m.widthAt OI W ρ) (key.widthAt OI W ρ)) hkf hvf hbdd5
              (by dsimp only [MapOpsRealization.rename]; rw [hy5Hp]; exact hposy)
              hy5Z hy5O hwfm (Ty.fits_mono (le_max_left ..) _ _ hfitm)
              (Ty.fits_mono (le_max_right ..) _ _ hfitk) hW
              (by dsimp only [MapOpsRealization.rename]; rw [hy5Hp, hy5M, hy5Mem]; exact hrepm)
              (by dsimp only [MapOpsRealization.rename]; rw [hy5Hp, hy5M, hy5Mem]; exact hvalm)
              (by dsimp only [MapOpsRealization.rename]; rw [hy5Hp, hy5K, hy5Mem]; exact hrepk)
              (hSp.of_le (by
                dsimp only [MapOpsRealization.rename]; rw [hy5Hp, hspSum]; omega))
          dsimp only [MapOpsRealization.rename] at heG hextG hspG heqR hfitR hrepR
          obtain ⟨z, heTear, hzHp, hzRes, hzMem⟩ :=
            copy_bank_teardown yG (mapBank M.hpReg) (mapBank M.resReg)
              (lt_ten_ne_mapBank (by simp) _).symm
          have hsyn : SemEquiv OI keyOrd (.opt v)
              (mapLookup OI eqE (vm.take cap) vk) ((Expr.mGet eqE ltE m key).eval OI ρ) :=
            Expr.eval_congr_envEquiv hord hcompat
              (Expr.mGet (Γ := [.map cap k v, k]) eqE ltE .v0 .v1)
              ⟨hko, hkf, hvf, trivial, trivial⟩
              (ρ₁ := .cons vm (.cons vk .nil))
              (ρ₂ := .cons (m.eval OI ρ) (.cons (key.eval OI ρ) .nil))
              ⟨hwfm, hwfk, trivial⟩
              ⟨Expr.eval_wellFormed hord hcompat m hum hwf,
               Expr.eval_wellFormed hord hcompat key huk hwf, trivial⟩
              ⟨heqm, heqk, trivial⟩
          exact ⟨z, heG.seq heTear, res,
            hext.trans_frontier (by rw [hzHp, hzMem]; simpa only [hy5Hp, hy5Mem] using hextG),
            by rw [hzHp, hspSum]; rw [hy5Hp] at hspG; omega,
            hwfR, heqR.trans hsyn, hfitR,
            by rw [hzHp, hzRes, hzMem]; exact hrepR⟩))
  have htm := Nat.mul_le_mul_right (mapGetOverhead cap eqE.cost ltE.cost) hTM
  exact ⟨z, v', he.mono (by rw [htmSum]; rw [Nat.add_mul] at htm; omega),
    hextZ, hspZ, hwfZ, heqZ, hfitZ, hrepZ,
    ValMapValid.of_mapFree (t := .opt v) hvf v' (z.regs rRes)⟩

/-- Compiled `.mSet` satisfies `CompileSpec`. -/
theorem compile_mSet (hord : LawfulMapEqFamily OI keyOrd) (hcompat : OpsMapCompatible OI keyOrd)
    {Γ : List (Ty B)} {cap : ℕ} {k v : Ty B} (eqE ltE : Expr O [k, k] .bool)
    (m : Expr O Γ (.map cap k v)) (key : Expr O Γ k) (val : Expr O Γ v)
    (hu : UsesKeyOrd keyOrd (.mSet eqE ltE m key val))
    (env : RegEnv Γ (totalRegs rOp rMap totalSlots)) (next : ℕ)
    (h : next + (Expr.mSet eqE ltE m key val).regSlots ≤ totalSlots)
    (specM : CompileSpec R M m hu.right.right.right.left env next
      (by simp only [Expr.regSlots] at h; omega))
    (specK : CompileSpec R M key hu.right.right.right.right.left env (next + 1)
      (by simp only [Expr.regSlots] at h; omega))
    (specV : CompileSpec R M val hu.right.right.right.right.right env (next + 2)
      (by simp only [Expr.regSlots] at h; omega)) :
    CompileSpec R M (.mSet eqE ltE m key val) hu env next h := by
  intro w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep hW hSp
  have ⟨hko, hkf, hvf, hum, huk, huv⟩ := hu
  have hnext : next < totalSlots := by simp only [Expr.regSlots] at h; omega
  have hnext1 : next + 1 < totalSlots := by simp only [Expr.regSlots] at h; omega
  have hSM : M.spaceFactor ≤ compileSpaceFactor R M := (le_max_right ..).trans (le_max_right ..)
  have hTM : M.timeFactor + 10 ≤ compileTimeFactor R M := (le_max_right ..).trans (le_max_right ..)
  have hov : 1 ≤ mapSetOverhead cap eqE.cost ltE.cost := by simp [mapSetOverhead]
  let s0 : Fin (totalRegs rOp rMap totalSlots) := slotReg next hnext
  let s1 : Fin (totalRegs rOp rMap totalSlots) := slotReg (next + 1) hnext1
  let mMap : Fin (totalRegs rOp rMap totalSlots) := mapBank M.mapReg
  let mKey : Fin (totalRegs rOp rMap totalSlots) := mapBank M.keyReg
  let mVal : Fin (totalRegs rOp rMap totalSlots) := mapBank M.valReg
  let mHp : Fin (totalRegs rOp rMap totalSlots) := mapBank M.hpReg
  let mZero : Fin (totalRegs rOp rMap totalSlots) := mapBank M.zeroReg
  let mOne : Fin (totalRegs rOp rMap totalSlots) := mapBank M.oneReg
  let mRes : Fin (totalRegs rOp rMap totalSlots) := mapBank M.resReg
  have hcost : (Expr.mSet eqE ltE m key val).costAt OI ρ =
      ((m.costAt OI ρ + key.costAt OI ρ) + val.costAt OI ρ) +
        mapSetOverhead cap eqE.cost ltE.cost := rfl
  have hspSum : compileSpaceFactor R M * (Expr.mSet eqE ltE m key val).costAt OI ρ =
      compileSpaceFactor R M * (m.costAt OI ρ + key.costAt OI ρ) +
        compileSpaceFactor R M * val.costAt OI ρ +
        compileSpaceFactor R M * mapSetOverhead cap eqE.cost ltE.cost := by
    rw [hcost, Nat.mul_add, Nat.mul_add]
  have htmSum : compileTimeFactor R M * (Expr.mSet eqE ltE m key val).costAt OI ρ =
      compileTimeFactor R M * (m.costAt OI ρ + key.costAt OI ρ) +
        compileTimeFactor R M * val.costAt OI ρ +
        compileTimeFactor R M * mapSetOverhead cap eqE.cost ltE.cost := by
    rw [hcost, Nat.mul_add, Nat.mul_add]
  let Pset : Data (totalRegs rOp rMap totalSlots) → Prop := fun z =>
    ∃ v' : (Ty.map cap k v).denote S,
      PrefixFrame (x.regs rHp) (x.regs rHp) (z.regs rHp) x.mem z.mem ∧
      z.regs rHp ≤ x.regs rHp +
        compileSpaceFactor R M * (Expr.mSet eqE ltE m key val).costAt OI ρ ∧
      WellFormedVal OI keyOrd (.map cap k v) v' ∧
      SemEquiv OI keyOrd (.map cap k v) v' ((Expr.mSet eqE ltE m key val).eval OI ρ) ∧
      (Ty.map cap k v).Fits S ((Expr.mSet eqE ltE m key val).widthAt OI W ρ) v' ∧
      ValRep (BRep w) (z.regs rHp) z.mem (.map cap k v) v' (z.regs rRes) ∧
      ValMapValid OI keyOrd (BRep w) (z.regs rHp) z.mem (.map cap k v) v' (z.regs rRes)
  obtain ⟨z, he, v', hextZ, hspZ, hwfZ, heqZ, hfitZ, hrepZ, hvalZ⟩ := eval_two_seq_cont R M
    (Tpost := 1 + (compileTimeFactor R M * val.costAt OI ρ +
      (6 + (M.timeFactor * mapSetOverhead cap eqE.cost ltE.cost + 2)))) hnext hbelow
    specM specK
    (ram[ s1 ← rRes;
          ⟪compileExpr R M val hu.right.right.right.right.right env (next + 2)
            (by simp only [Expr.regSlots] at h; omega)⟫;
          mMap ← s0; mKey ← s1; mVal ← rRes; mHp ← rHp; mZero ← rZero; mOne ← rOne;
          ⟪(M.setCode cap k v ⟨eqE, ltE⟩ (keyOrd_eq_some_of_uses hu.left)).rename mapBank⟫;
          rHp ← mHp; rRes ← mRes ])
    (P := Pset)
    hbdd hpos hz ho hwf hfit hrep
    (by simp only [Expr.widthAt] at hW; omega) (by simp only [Expr.widthAt] at hW; omega)
    (hSp.of_le (by rw [hspSum]; omega))
    (fun y vm vk hbddy hposy hzy hoy hext hsp hwfm hwfk heqm heqk hfitm hfitk hrepm hvalm hrepk
        hvalk hrepy => by
      obtain ⟨heS1, hbddA, hyAHp, hyAz, hyAo, hyAMem, _, hs1Rep, _, hrepA⟩ :=
        save_res_slot (hbelow.mono (Nat.le_succ _)) hnext1 hbddy hzy hoy hrepy hrepk hvalk
      set yA := y.set s1 (y.regs rRes)
      have hmA : ValRep (BRep w) (yA.regs rHp) yA.mem (.map cap k v) vm (yA.regs s0) := by
        rw [hyAHp, set_regs_of_ne y (slotReg_ne_of_ne hnext hnext1 (by omega))]; exact hrepm
      have hmValA : ValMapValid OI keyOrd (BRep w) (yA.regs rHp) yA.mem (.map cap k v) vm
          (yA.regs s0) := by
        rw [hyAHp, set_regs_of_ne y (slotReg_ne_of_ne hnext hnext1 (by omega))]; exact hvalm
      obtain ⟨yB, vv, heV, hextV, hspV, hwfv, heqv, hfitv, hrepv, _⟩ :=
        specV w W yA ρ (hbelow.mono (by omega)) hbddA (by rw [hyAHp]; exact hposy) hyAz hyAo hwf
          hfit hrepA (by simp only [Expr.widthAt] at hW; omega)
          (hSp.of_le (by rw [hyAHp, hspSum]; omega))
      obtain ⟨hbddB, hyBz, hyBo, _, hslotsB⟩ :=
        compileExpr_post R M (hbelow.mono (by omega)) hbddA hyAz hyAo heV hextV hrepA
      have hextB : PrefixFrame (x.regs rHp) (x.regs rHp) (yB.regs rHp) x.mem yB.mem :=
        hext.trans_frontier (by rw [← hyAHp, ← hyAMem]; exact hextV)
      have hmB : ValRep (BRep w) (yB.regs rHp) yB.mem (.map cap k v) vm (yB.regs s0) := by
        rw [hslotsB next hnext (by omega)]; exact ValRep.frame hextV hmA
      have hmValB : ValMapValid OI keyOrd (BRep w) (yB.regs rHp) yB.mem (.map cap k v) vm
          (yB.regs s0) := by
        rw [hslotsB next hnext (by omega)]; exact ValMapValid.frame hextV hmA hmValA
      have hkB : ValRep (BRep w) (yB.regs rHp) yB.mem k vk (yB.regs s1) := by
        rw [hslotsB (next + 1) hnext1 (by omega)]; exact ValRep.frame hextV hs1Rep
      obtain ⟨z, hePost, hPz⟩ := copy_mapSet_inputs_cont M
        (Tpost := M.timeFactor * mapSetOverhead cap eqE.cost ltE.cost + 2) yB s0 s1
        (mapBank_ne_slot M.mapReg (next + 1) hnext1).symm
        (ram[ ⟪(M.setCode cap k v ⟨eqE, ltE⟩ (keyOrd_eq_some_of_uses hu.left)).rename mapBank⟫;
              rHp ← mHp; rRes ← mRes ])
        (P := Pset) hbddB hyBz hyBo (fun y6 hbdd6 hy6Mem hy6M hy6K hy6V hy6Hp hy6Z hy6O => by
          have hspMul : M.spaceFactor * mapSetOverhead cap eqE.cost ltE.cost ≤
              compileSpaceFactor R M * mapSetOverhead cap eqE.cost ltE.cost :=
            Nat.mul_le_mul_right _ hSM
          obtain ⟨yS, res, heS, hextS, hspS, hwfR, heqR, hfitR, hrepR, hvalR⟩ :=
            (M.rename mapBank (mapBank_injective (rOp := rOp) (rMap := rMap)
              (totalSlots := totalSlots))).set_exec w cap k v ⟨eqE, ltE⟩
              (keyOrd_eq_some_of_uses hu.left) y6 vm vk vv
              (max (max (m.widthAt OI W ρ) (key.widthAt OI W ρ)) (val.widthAt OI W ρ))
              hkf hvf hbdd6
              (by dsimp only [MapOpsRealization.rename]; rw [hy6Hp]; exact hpos.trans hextB.le)
              hy6Z hy6O hwfm (Ty.fits_mono (by omega) _ _ hfitm)
              (Ty.fits_mono (by omega) _ _ hfitk) (Ty.fits_mono (le_max_right ..) _ _ hfitv) hW
              (by dsimp only [MapOpsRealization.rename]; rw [hy6Hp, hy6M, hy6Mem]; exact hmB)
              (by dsimp only [MapOpsRealization.rename]; rw [hy6Hp, hy6M, hy6Mem]; exact hmValB)
              (by dsimp only [MapOpsRealization.rename]; rw [hy6Hp, hy6K, hy6Mem]; exact hkB)
              (by dsimp only [MapOpsRealization.rename]; rw [hy6Hp, hy6V, hy6Mem]; exact hrepv)
              (hSp.of_le (by
                dsimp only [MapOpsRealization.rename]
                rw [hy6Hp, hspSum]; rw [hyAHp] at hspV; omega))
          dsimp only [MapOpsRealization.rename] at heS hextS hspS heqR hfitR hrepR hvalR
          obtain ⟨z, heTear, hzHp, hzRes, hzMem⟩ :=
            copy_bank_teardown yS (mapBank M.hpReg) (mapBank M.resReg)
              (lt_ten_ne_mapBank (by simp) _).symm
          have hsyn : SemEquiv OI keyOrd (.map cap k v)
              (mSetVal OI cap eqE vm vk vv) ((Expr.mSet eqE ltE m key val).eval OI ρ) :=
            Expr.eval_congr_envEquiv hord hcompat
              (Expr.mSet (Γ := [.map cap k v, k, v]) eqE ltE .v0 .v1
                (.var (.succ (.succ .zero))))
              ⟨hko, hkf, hvf, trivial, trivial, trivial⟩
              (ρ₁ := .cons vm (.cons vk (.cons vv .nil)))
              (ρ₂ := .cons (m.eval OI ρ) (.cons (key.eval OI ρ) (.cons (val.eval OI ρ) .nil)))
              ⟨hwfm, hwfk, hwfv, trivial⟩
              ⟨Expr.eval_wellFormed hord hcompat m hum hwf,
               Expr.eval_wellFormed hord hcompat key huk hwf,
               Expr.eval_wellFormed hord hcompat val huv hwf, trivial⟩
              ⟨heqm, heqk, heqv, trivial⟩
          exact ⟨z, heS.seq heTear, res,
            hextB.trans_frontier (by rw [hzHp, hzMem]; simpa only [hy6Hp, hy6Mem] using hextS),
            by rw [hzHp, hspSum]; rw [hy6Hp] at hspS; rw [hyAHp] at hspV; omega,
            hwfR, heqR.trans hsyn, hfitR,
            by rw [hzHp, hzRes, hzMem]; exact hrepR,
            by rw [hzHp, hzRes, hzMem]; exact hvalR⟩)
      exact ⟨z, heS1.seq (heV.seq hePost), hPz⟩)
  have htm := Nat.mul_le_mul_right (mapSetOverhead cap eqE.cost ltE.cost) hTM
  exact ⟨z, v', he.mono (by rw [htmSum]; rw [Nat.add_mul] at htm; omega),
    hextZ, hspZ, hwfZ, heqZ, hfitZ, hrepZ, hvalZ⟩

end OpsLemmas

end Cslib.Computability.CostedIR
