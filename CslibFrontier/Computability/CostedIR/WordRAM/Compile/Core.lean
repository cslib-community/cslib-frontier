/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.CostedIR.WordRAM.Compile.ListOps
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.Width
import CslibFrontier.Foundations.Data.Nat.BinarySize

/-!
# Core compiler from `CostedIR.Expr` to structured `Cslib.WordRAM.Code`

Defines the fixed register-bank layout, static slot count `Expr.regSlots`, recursive compiler
`compileExpr` covering every constructor of `CostedIR.Expr`, syntactic frame/width/determinism
theorems (`compileExpr_preserves_zero`, `compileExpr_preserves_one`,
`compileExpr_preserves_slot`, `compileExpr_not_readsWidth`, `compileExpr_isRandFree`), and the
uniform `CompileSpec` contract with shared sequencing helpers. Per-constructor execution lemmas
live in `CslibFrontier/Computability/CostedIR/WordRAM/Compile/Ops.lean` (non-loop constructors) and
`CslibFrontier/Computability/CostedIR/WordRAM/Compile/Loops.lean` (bounded list loops);
the top-level induction and flat `WordRAM.Program` endpoints live in
`CslibFrontier/Computability/CostedIR/WordRAM/Compile.lean`.

## Register layout (`r = 10 + rOp + rMap + totalSlots`)

* `0 = rHp`: append-only bump-arena frontier (`≥ 1`).
* `1 = rZero`: constant `0` (preserved by every compiled expression).
* `2 = rOne`: constant `1` (preserved by every compiled expression).
* `3 = rRes`: expression result word.
* `4..9 = rTmp0..rTmp5`: six scratch registers (`revTakeIntoCode` / `revCode` / `allocWords`).
* `10 .. 10 + rOp - 1`: private register bank for `UniformOpsRealization`.
* `10 + rOp .. 10 + rOp + rMap - 1`: private register bank for `MapOpsRealization`.
* `10 + rOp + rMap + k`: variable and intermediate-save slots `slot k`.

## Main definitions

- `rHp`, `rZero`, `rOne`, `rRes`, `rTmp0`, `rTmp1`, `rTmp2`, `rTmp3`, `rTmp4`, `rTmp5`,
  `opBank`, `mapBank`, `slotReg`: fixed register-bank addresses.
- `RegEnv`, `RegEnv.cons`, `EnvRep`, `OpsMapValid`: variable-to-register maps, environment
  representation (combining `ValRep` and `ValMapValid`), and atomic-op map-validity preservation.
- `Expr.regSlots`, `compileSpaceFactor`, `compileTimeFactor`, `compileExpr`: static slot count,
  linear cost/space multipliers, and structured Word-RAM compiler.
- `CompileSpec`: uniform correctness, time, space, `WellFormedVal`, `SemEquiv`, and `ValMapValid`
  contract.

## Main results

- `compileExpr_preserves_zero`, `compileExpr_preserves_one`, `compileExpr_preserves_slot`,
  `compileExpr_not_readsWidth`, `compileExpr_isRandFree`: static invariants of `compileExpr`.
- `eval_two_seq_cont`: shared two-argument sequencing combinator.
-/

public section

namespace Cslib.Computability.CostedIR

open Cslib Cslib.WordRAM

/-! ## 1. Fixed Register-Bank Layout -/

section Layout

variable {rOp rMap totalSlots : ℕ}

/-- Total register count of the compiled machine. -/
abbrev totalRegs (rOp rMap totalSlots : ℕ) : ℕ := 10 + rOp + rMap + totalSlots

/-- Heap-frontier register (`0`). -/
abbrev rHp : Fin (totalRegs rOp rMap totalSlots) := ⟨0, by unfold totalRegs; omega⟩
/-- Constant-`0` register (`1`). -/
abbrev rZero : Fin (totalRegs rOp rMap totalSlots) := ⟨1, by unfold totalRegs; omega⟩
/-- Constant-`1` register (`2`). -/
abbrev rOne : Fin (totalRegs rOp rMap totalSlots) := ⟨2, by unfold totalRegs; omega⟩
/-- Expression-result register (`3`). -/
abbrev rRes : Fin (totalRegs rOp rMap totalSlots) := ⟨3, by unfold totalRegs; omega⟩
/-- Scratch register `0` (`4`). -/
abbrev rTmp0 : Fin (totalRegs rOp rMap totalSlots) := ⟨4, by unfold totalRegs; omega⟩
/-- Scratch register `1` (`5`). -/
abbrev rTmp1 : Fin (totalRegs rOp rMap totalSlots) := ⟨5, by unfold totalRegs; omega⟩
/-- Scratch register `2` (`6`). -/
abbrev rTmp2 : Fin (totalRegs rOp rMap totalSlots) := ⟨6, by unfold totalRegs; omega⟩
/-- Scratch register `3` (`7`). -/
abbrev rTmp3 : Fin (totalRegs rOp rMap totalSlots) := ⟨7, by unfold totalRegs; omega⟩
/-- Scratch register `4` (`8`). -/
abbrev rTmp4 : Fin (totalRegs rOp rMap totalSlots) := ⟨8, by unfold totalRegs; omega⟩
/-- Scratch register `5` (`9`). -/
abbrev rTmp5 : Fin (totalRegs rOp rMap totalSlots) := ⟨9, by unfold totalRegs; omega⟩

/-- Private register-bank embedding for atomic operations (`10 .. 10 + rOp - 1`). -/
@[expose] def opBank (i : Fin rOp) : Fin (totalRegs rOp rMap totalSlots) :=
  ⟨10 + i.val, by unfold totalRegs; have := i.isLt; omega⟩

/-- Private register-bank embedding for map operations (`10 + rOp .. 10 + rOp + rMap - 1`). -/
@[expose] def mapBank (i : Fin rMap) : Fin (totalRegs rOp rMap totalSlots) :=
  ⟨10 + rOp + i.val, by unfold totalRegs; have := i.isLt; omega⟩

/-- Variable / temporary save slot `k` (`10 + rOp + rMap + k`). -/
@[expose] def slotReg (k : ℕ) (hk : k < totalSlots) : Fin (totalRegs rOp rMap totalSlots) :=
  ⟨10 + rOp + rMap + k, by unfold totalRegs; omega⟩

/-- `opBank` is injective. -/
theorem opBank_injective : Function.Injective (opBank (rOp := rOp) (rMap := rMap)
    (totalSlots := totalSlots)) := fun _ _ h => Fin.ext (by
  have := congrArg Fin.val h; simp only [opBank] at this; omega)

/-- `mapBank` is injective. -/
theorem mapBank_injective : Function.Injective (mapBank (rOp := rOp) (rMap := rMap)
    (totalSlots := totalSlots)) := fun _ _ h => Fin.ext (by
  have := congrArg Fin.val h; simp only [mapBank] at this; omega)

/-- The nine registers `[rHp, rTmp0, rTmp1, rTmp2, rTmp3, rTmp4, rTmp5, rZero, rOne]` are
pairwise distinct. -/
theorem nodup_scratch9 :
    List.Nodup [rHp (rOp := rOp) (rMap := rMap) (totalSlots := totalSlots),
      rTmp0, rTmp1, rTmp2, rTmp3, rTmp4, rTmp5, rZero, rOne] := by
  simp [List.nodup_cons, Fin.ext_iff]

/-- The eight registers `[rHp, rTmp0, rTmp2, rTmp3, rTmp4, rTmp5, rZero, rOne]` are distinct. -/
theorem nodup_scratch8 :
    List.Nodup [rHp (rOp := rOp) (rMap := rMap) (totalSlots := totalSlots),
      rTmp0, rTmp2, rTmp3, rTmp4, rTmp5, rZero, rOne] :=
  nodup_scratch9.sublist (by simp)

/-- Every fixed register `< 10` is distinct from every slot register `slotReg k hk`. -/
theorem lt_ten_ne_slot {i : Fin (totalRegs rOp rMap totalSlots)} (hi : i.val < 10)
    (k : ℕ) (hk : k < totalSlots) : i ≠ slotReg k hk :=
  Fin.ne_of_val_ne (by simp only [slotReg]; omega)

/-- Every fixed register `< 10` is distinct from every `opBank` register. -/
theorem lt_ten_ne_opBank {i : Fin (totalRegs rOp rMap totalSlots)} (hi : i.val < 10)
    (j : Fin rOp) : i ≠ opBank j :=
  Fin.ne_of_val_ne (by simp only [opBank]; omega)

/-- Every fixed register `< 10` is distinct from every `mapBank` register. -/
theorem lt_ten_ne_mapBank {i : Fin (totalRegs rOp rMap totalSlots)} (hi : i.val < 10)
    (j : Fin rMap) : i ≠ mapBank j :=
  Fin.ne_of_val_ne (by simp only [mapBank]; omega)

/-- Every `mapBank` register is distinct from every `slotReg`. -/
theorem mapBank_ne_slot (i : Fin rMap) (k : ℕ) (hk : k < totalSlots) :
    mapBank (rOp := rOp) (totalSlots := totalSlots) i ≠ slotReg k hk :=
  Fin.ne_of_val_ne (by simp only [mapBank, slotReg]; have := i.isLt; omega)

/-- Distinct slot indices denote distinct slot registers. -/
theorem slotReg_ne_of_ne {k₁ k₂ : ℕ} (hk₁ : k₁ < totalSlots) (hk₂ : k₂ < totalSlots)
    (h : k₁ ≠ k₂) :
    slotReg (rOp := rOp) (rMap := rMap) k₁ hk₁ ≠ slotReg k₂ hk₂ :=
  Fin.ne_of_val_ne (by simp only [slotReg]; omega)

end Layout

/-! ## 2. Variable-to-Register Maps and Environment Representation -/

/-- Assignment of a machine register to each de Bruijn variable in context `Γ`. -/
structure RegEnv {B : Type} (Γ : List (Ty B)) (r : ℕ) where
  /-- Register holding variable `v`. -/
  get : ∀ {t : Ty B}, Var Γ t → Fin r

/-- Empty register environment. -/
@[expose] def RegEnv.nil {B : Type} {r : ℕ} : RegEnv (B := B) [] r where
  get v := nomatch v

/-- Extend a register environment with a new binding for de Bruijn variable `0`. -/
@[expose] def RegEnv.cons {B : Type} {Γ : List (Ty B)} {t : Ty B} {r : ℕ}
    (reg : Fin r) (env : RegEnv Γ r) : RegEnv (t :: Γ) r where
  get := fun {_} v => match v with
    | .zero => reg
    | .succ v => env.get v

/-- Every variable in `env` lives in the slot prefix strictly below `slotReg next`. -/
@[expose] def RegEnv.Below {B : Type} {Γ : List (Ty B)} {rOp rMap totalSlots : ℕ}
    (env : RegEnv Γ (totalRegs rOp rMap totalSlots)) (next : ℕ) : Prop :=
  ∀ {t} (v : Var Γ t), ∃ k, ∃ hk : k < totalSlots, k < next ∧ env.get v = slotReg k hk

/-- Extending a `Below m` environment with `slotReg k hk` for `k < m` yields a `Below m`
environment. -/
theorem RegEnv.Below.cons {B : Type} {Γ : List (Ty B)} {t : Ty B} {rOp rMap totalSlots m k : ℕ}
    {env : RegEnv Γ (totalRegs rOp rMap totalSlots)} (h : env.Below m)
    (hk : k < totalSlots) (hlt : k < m) :
    (RegEnv.cons (t := t) (slotReg k hk) env).Below m := by
  intro _ v
  cases v with
  | zero => exact ⟨k, hk, hlt, rfl⟩
  | succ v => exact h v

/-- Weakening `RegEnv.Below` to a larger free-slot cursor. -/
theorem RegEnv.Below.mono {B : Type} {Γ : List (Ty B)} {rOp rMap totalSlots n₁ n₂ : ℕ}
    {env : RegEnv Γ (totalRegs rOp rMap totalSlots)} (h : env.Below n₁) (hle : n₁ ≤ n₂) :
    env.Below n₂ := fun v =>
  let ⟨k, hk, hlt, heq⟩ := h v
  ⟨k, hk, lt_of_lt_of_le hlt hle, heq⟩

/-- Environment representation: every variable in `Γ` is faithfully represented in its assigned
register under both `ValRep` and `ValMapValid`. -/
@[expose] def EnvRep {B : Type} {S : SortInterp B} {O : OpSig B}
    (OI : OpsInterp S O) (keyOrd : (k : Ty B) → Option (MapKeyOrd O k))
    {w r : ℕ} (BRep : BaseRepr S w)
    (hp : ℕ) (mem : ℕ → ℕ) {Γ : List (Ty B)} (env : RegEnv Γ r)
    (regs : Fin r → ℕ) (ρ : Env S Γ) : Prop :=
  ∀ {t} (v : Var Γ t),
    ValRep BRep hp mem t (ρ.get v) (regs (env.get v)) ∧
    ValMapValid OI keyOrd BRep hp mem t (ρ.get v) (regs (env.get v))

/-- `EnvRep` survives append-only prefix frames and register updates that preserve `env` slots. -/
theorem EnvRep.frame_regs {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
    {w rOp rMap totalSlots next : ℕ}
    {BRep : BaseRepr S w} {hp hp' : ℕ} {mem mem' : ℕ → ℕ} {Γ : List (Ty B)}
    {env : RegEnv Γ (totalRegs rOp rMap totalSlots)} {regs regs' : Fin _ → ℕ} {ρ : Env S Γ}
    (hbelow : env.Below next) (hext : PrefixFrame hp hp hp' mem mem')
    (hregs : ∀ (k : ℕ) (hk : k < totalSlots), k < next → regs' (slotReg k hk) = regs (slotReg k hk))
    (h : EnvRep OI keyOrd BRep hp mem env regs ρ) :
    EnvRep OI keyOrd BRep hp' mem' env regs' ρ := fun v => by
  obtain ⟨k, hk, hlt, heq⟩ := hbelow v
  rw [heq, hregs k hk hlt, ← heq]
  exact ⟨ValRep.frame hext (h v).1, ValMapValid.frame hext (h v).1 (h v).2⟩

/-- `EnvRep` extends along `RegEnv.cons` and `Env.cons`. -/
theorem EnvRep.cons {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
    {w r : ℕ} {BRep : BaseRepr S w}
    {hp : ℕ} {mem : ℕ → ℕ} {Γ : List (Ty B)} {t : Ty B} {env : RegEnv Γ r}
    {regs : Fin r → ℕ} {ρ : Env S Γ} {reg : Fin r} {a : t.denote S}
    (ha : ValRep BRep hp mem t a (regs reg))
    (hva : ValMapValid OI keyOrd BRep hp mem t a (regs reg))
    (hρ : EnvRep OI keyOrd BRep hp mem env regs ρ) :
    EnvRep OI keyOrd BRep hp mem (RegEnv.cons reg env) regs (.cons a ρ) := fun v => by
  cases v with
  | zero => exact ⟨ha, hva⟩
  | succ v => exact hρ v

/-- Updating a single register strictly above `env.Below next` preserves `EnvRep`. -/
theorem EnvRep.set_slot {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
    {w rOp rMap totalSlots next : ℕ}
    {BRep : BaseRepr S w} {hp : ℕ} {mem : ℕ → ℕ} {Γ : List (Ty B)}
    {env : RegEnv Γ (totalRegs rOp rMap totalSlots)} {regs : Fin _ → ℕ} {ρ : Env S Γ}
    (hbelow : env.Below next) {k : ℕ} (hk : k < totalSlots) (hge : next ≤ k) (v : ℕ)
    (h : EnvRep OI keyOrd BRep hp mem env regs ρ) :
    EnvRep OI keyOrd BRep hp mem env (Function.update regs (slotReg k hk) v) ρ :=
  h.frame_regs hbelow (PrefixFrame.refl le_rfl) fun j hj hlt =>
    Function.update_of_ne (by simp [slotReg, Fin.ext_iff]; omega) _ _

/-- Atomic-operation outputs preserve `ValMapValid` (automatic via `OpsMapValid.of_mapFree`
whenever every atomic operation has a map-free codomain). -/
@[expose] def OpsMapValid {B : Type} {S : SortInterp B} {O : OpSig B}
    (OI : OpsInterp S O) (keyOrd : (k : Ty B) → Option (MapKeyOrd O k))
    (BRep : ∀ w, BaseRepr S w) : Prop :=
  ∀ w o hp mem a ptr,
    ValRep (BRep w) hp mem (O.cod o) (OI.eval o a) ptr →
    ValMapValid OI keyOrd (BRep w) hp mem (O.cod o) (OI.eval o a) ptr

/-- Any atomic-operation signature whose codomains are map-free satisfies `OpsMapValid`. -/
theorem OpsMapValid.of_mapFree {B : Type} {S : SortInterp B} {O : OpSig B}
    (OI : OpsInterp S O) (keyOrd : (k : Ty B) → Option (MapKeyOrd O k))
    (BRep : ∀ w, BaseRepr S w) (hmf : ∀ o, (O.cod o).mapFree = true) :
    OpsMapValid OI keyOrd BRep :=
  fun _ o _ _ _ _ _ => ValMapValid.of_mapFree (hmf o) _ _

/-! ## 3. Static Slot Count and Compiler Definition (`compileExpr`) -/

/-- Static number of variable/save slots needed above `next` to compile `e`. -/
@[expose] def Expr.regSlots {B : Type} {O : OpSig B} :
    {Γ : List (Ty B)} → {t : Ty B} → Expr O Γ t → ℕ
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _
  | _, _, .none | _, _, .nil | _, _, .mEmpty => 0
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a
  | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a
  | _, _, .op _ a | _, _, .len a => a.regSlots
  | _, _, .and a b => max a.regSlots b.regSlots
  | _, _, .ite c a b => max c.regSlots (max a.regSlots b.regSlots)
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b
  | _, _, .pair a b | _, _, .letE a b | _, _, .cons a b | _, _, .take a b
  | _, _, .mGet _ _ a b => max a.regSlots (1 + b.regSlots)
  | _, _, .caseOpt e n s => max e.regSlots (max n.regSlots (1 + s.regSlots))
  | _, _, .caseSum e l r => max e.regSlots (1 + max l.regSlots r.regSlots)
  | _, _, .caseList e n c => max e.regSlots (max n.regSlots (2 + c.regSlots))
  | _, _, .appendL a b => max a.regSlots (max (1 + b.regSlots) 2)
  | _, _, .findB l p | _, _, .anyB l p => max l.regSlots (2 + p.regSlots)
  | _, _, .mapB l f => max l.regSlots (3 + f.regSlots)
  | _, _, .foldrB l z f => max l.regSlots (max (1 + z.regSlots) (3 + f.regSlots))
  | _, _, .whileB b init step => max b.regSlots (max (1 + init.regSlots) (2 + step.regSlots))
  | _, _, .mSet _ _ m key val => max m.regSlots (max (1 + key.regSlots) (2 + val.regSlots))

/-- Linear arena-word multiplier per unit of `Expr.costAt`. -/
@[expose] def compileSpaceFactor {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {BRep : ∀ w, BaseRepr S w}
    {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)} {rOp rMap : ℕ}
    (R : UniformOpsRealization OI BRep rOp) (M : MapOpsRealization OI BRep keyOrd rMap) : ℕ :=
  max 6 (max R.spaceFactor M.spaceFactor)

/-- Linear instruction-count multiplier per unit of `Expr.costAt`. -/
@[expose] def compileTimeFactor {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {BRep : ∀ w, BaseRepr S w}
    {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)} {rOp rMap : ℕ}
    (R : UniformOpsRealization OI BRep rOp) (M : MapOpsRealization OI BRep keyOrd rMap) : ℕ :=
  max 64 (max (R.timeFactor + 6) (M.timeFactor + 10))

/-- Extract `keyOrd k = some ⟨eqE, ltE⟩` from a `UsesKeyOrd` comparator witness. -/
theorem keyOrd_eq_some_of_uses {B : Type} {O : OpSig B}
    {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)} {k : Ty B} {eqE ltE : Expr O [k, k] .bool}
    (h : ∃ ko, keyOrd k = some ko ∧ ko.eqE = eqE ∧ ko.ltE = ltE) :
    keyOrd k = some ⟨eqE, ltE⟩ := by
  obtain ⟨⟨_, _⟩, hk, rfl, rfl⟩ := h
  exact hk

/-- Compile any `CostedIR.Expr` satisfying `UsesKeyOrd keyOrd` to deterministic, width-blind
structured Word-RAM `Code .standard`. The compiled code writes the represented result into `rRes`,
advances `rHp` monotonically, and preserves `rZero`, `rOne`, and every slot `< next`. -/
@[expose] def compileExpr {B : Type} {S : SortInterp B} {O : OpSig B} {OI : OpsInterp S O}
    {BRep : ∀ w, BaseRepr S w} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
    {rOp rMap totalSlots : ℕ}
    (R : UniformOpsRealization OI BRep rOp) (M : MapOpsRealization OI BRep keyOrd rMap) :
    {Γ : List (Ty B)} → {t : Ty B} → (e : Expr O Γ t) → UsesKeyOrd keyOrd e →
    RegEnv Γ (totalRegs rOp rMap totalSlots) → (next : ℕ) → next + e.regSlots ≤ totalSlots →
    Code .standard (totalRegs rOp rMap totalSlots)
  | _, _, .var v, _, env, _, _ => let rv := env.get v; ram[ rRes ← rv ]
  | _, _, .unit, _, _, _, _ => ram[ rRes ← #0 ]
  | _, _, .bool b, _, _, _, _ => ram[ rRes ← #(if b then 1 else 0) ]
  | _, _, .nat n, _, _, _, _ => ram[ rRes ← #n ]
  | _, _, .add a b, hu, env, next, h =>
      let s0 := slotReg next (by simp only [Expr.regSlots] at h; omega)
      ram[ ⟪compileExpr R M a hu.1 env next (by simp only [Expr.regSlots] at h; omega)⟫;
           s0 ← rRes;
           ⟪compileExpr R M b hu.2 env (next + 1) (by simp only [Expr.regSlots] at h; omega)⟫;
           rRes ← s0 + rRes ]
  | _, _, .sub a b, hu, env, next, h =>
      let s0 := slotReg next (by simp only [Expr.regSlots] at h; omega)
      ram[ ⟪compileExpr R M a hu.1 env next (by simp only [Expr.regSlots] at h; omega)⟫;
           s0 ← rRes;
           ⟪compileExpr R M b hu.2 env (next + 1) (by simp only [Expr.regSlots] at h; omega)⟫;
           rRes ← s0 - rRes ]
  | _, _, .mulK k a, hu, env, next, h =>
      ram[ ⟪compileExpr R M a hu env next (by simpa [Expr.regSlots] using h)⟫;
           rTmp0 ← #k; rRes ← rTmp0 * rRes ]
  | _, _, .divK k a, hu, env, next, h =>
      ram[ ⟪compileExpr R M a hu env next (by simpa [Expr.regSlots] using h)⟫;
           rTmp0 ← #k; rRes ← rRes / rTmp0 ]
  | _, _, .modK k a, hu, env, next, h =>
      ram[ ⟪compileExpr R M a hu env next (by simpa [Expr.regSlots] using h)⟫;
           rTmp0 ← #k; rRes ← rRes % rTmp0 ]
  | _, _, .lt a b, hu, env, next, h =>
      let s0 := slotReg next (by simp only [Expr.regSlots] at h; omega)
      ram[ ⟪compileExpr R M a hu.1 env next (by simp only [Expr.regSlots] at h; omega)⟫;
           s0 ← rRes;
           ⟪compileExpr R M b hu.2 env (next + 1) (by simp only [Expr.regSlots] at h; omega)⟫;
           if s0 < rRes then [ rRes ← #1 ] else [ rRes ← #0 ] ]
  | _, _, .eqN a b, hu, env, next, h =>
      let s0 := slotReg next (by simp only [Expr.regSlots] at h; omega)
      ram[ ⟪compileExpr R M a hu.1 env next (by simp only [Expr.regSlots] at h; omega)⟫;
           s0 ← rRes;
           ⟪compileExpr R M b hu.2 env (next + 1) (by simp only [Expr.regSlots] at h; omega)⟫;
           if s0 = rRes then [ rRes ← #1 ] else [ rRes ← #0 ] ]
  | _, _, .not a, hu, env, next, h =>
      ram[ ⟪compileExpr R M a hu env next (by simpa [Expr.regSlots] using h)⟫;
           if rRes = rZero then [ rRes ← #1 ] else [ rRes ← #0 ] ]
  | _, _, .and a b, hu, env, next, h =>
      ram[ ⟪compileExpr R M a hu.1 env next (by simp only [Expr.regSlots] at h; omega)⟫;
           if rRes = rZero then [ rRes ← #0 ]
           else [ ⟪compileExpr R M b hu.2 env next (by simp only [Expr.regSlots] at h; omega)⟫ ] ]
  | _, _, .ite c a b, hu, env, next, h =>
      ram[ ⟪compileExpr R M c hu.left env next (by simp only [Expr.regSlots] at h; omega)⟫;
           if rRes = rZero then
             [ ⟪compileExpr R M b hu.right.right env next
                 (by simp only [Expr.regSlots] at h; omega)⟫ ]
           else
             [ ⟪compileExpr R M a hu.right.left env next
                 (by simp only [Expr.regSlots] at h; omega)⟫ ] ]
  | _, _, .pair a b, hu, env, next, h =>
      let s0 := slotReg next (by simp only [Expr.regSlots] at h; omega)
      ram[ ⟪compileExpr R M a hu.1 env next (by simp only [Expr.regSlots] at h; omega)⟫;
           s0 ← rRes;
           ⟪compileExpr R M b hu.2 env (next + 1) (by simp only [Expr.regSlots] at h; omega)⟫;
           ⟪allocWords rHp rRes rTmp0 rOne ![s0, rRes]⟫ ]
  | _, _, .fst a, hu, env, next, h =>
      ram[ ⟪compileExpr R M a hu env next (by simpa [Expr.regSlots] using h)⟫; rRes ← *rRes ]
  | _, _, .snd a, hu, env, next, h =>
      ram[ ⟪compileExpr R M a hu env next (by simpa [Expr.regSlots] using h)⟫;
           ⟪readAt rTmp0 rRes rRes rOne⟫ ]
  | _, _, .inl a, hu, env, next, h =>
      ram[ ⟪compileExpr R M a hu env next (by simpa [Expr.regSlots] using h)⟫;
           ⟪allocSum false rHp rRes rTmp0 rTmp1 rOne rRes⟫ ]
  | _, _, .inr a, hu, env, next, h =>
      ram[ ⟪compileExpr R M a hu env next (by simpa [Expr.regSlots] using h)⟫;
           ⟪allocSum true rHp rRes rTmp0 rTmp1 rOne rRes⟫ ]
  | _, _, .none, _, _, _, _ => ram[ rRes ← #0 ]
  | _, _, .some a, hu, env, next, h =>
      ram[ ⟪compileExpr R M a hu env next (by simpa [Expr.regSlots] using h)⟫;
           ⟪allocWords rHp rRes rTmp0 rOne ![rRes]⟫ ]
  | _, _, .caseOpt e n s, hu, env, next, h =>
      let s0 := slotReg next (by simp only [Expr.regSlots] at h; omega)
      ram[ ⟪compileExpr R M e hu.left env next (by simp only [Expr.regSlots] at h; omega)⟫;
           if rRes = rZero then
             [ ⟪compileExpr R M n hu.right.left env next
                 (by simp only [Expr.regSlots] at h; omega)⟫ ]
           else [
             s0 ← *rRes;
             ⟪compileExpr R M s hu.right.right (RegEnv.cons s0 env) (next + 1)
               (by simp only [Expr.regSlots] at h; omega)⟫ ] ]
  | _, _, .caseSum e l r, hu, env, next, h =>
      let s0 := slotReg next (by simp only [Expr.regSlots] at h; omega)
      ram[ ⟪compileExpr R M e hu.left env next (by simp only [Expr.regSlots] at h; omega)⟫;
           rTmp0 ← *rRes;
           ⟪readAt rTmp1 s0 rRes rOne⟫;
           if rTmp0 = rZero then
             [ ⟪compileExpr R M l hu.right.left (RegEnv.cons s0 env) (next + 1)
                 (by simp only [Expr.regSlots] at h; omega)⟫ ]
           else
             [ ⟪compileExpr R M r hu.right.right (RegEnv.cons s0 env) (next + 1)
                 (by simp only [Expr.regSlots] at h; omega)⟫ ] ]
  | _, _, .caseList e n c, hu, env, next, h =>
      let sHd := slotReg next (by simp only [Expr.regSlots] at h; omega)
      let sTl := slotReg (next + 1) (by simp only [Expr.regSlots] at h; omega)
      ram[ ⟪compileExpr R M e hu.left env next (by simp only [Expr.regSlots] at h; omega)⟫;
           if rRes = rZero then
             [ ⟪compileExpr R M n hu.right.left env next
                 (by simp only [Expr.regSlots] at h; omega)⟫ ]
           else [
             sHd ← *rRes;
             ⟪readAt rTmp0 sTl rRes rOne⟫;
             ⟪compileExpr R M c hu.right.right (RegEnv.cons sHd (RegEnv.cons sTl env)) (next + 2)
               (by simp only [Expr.regSlots] at h; omega)⟫ ] ]
  | _, _, .letE e b, hu, env, next, h =>
      let s0 := slotReg next (by simp only [Expr.regSlots] at h; omega)
      ram[ ⟪compileExpr R M e hu.1 env next (by simp only [Expr.regSlots] at h; omega)⟫;
           s0 ← rRes;
           ⟪compileExpr R M b hu.2 (RegEnv.cons s0 env) (next + 1)
             (by simp only [Expr.regSlots] at h; omega)⟫ ]
  | _, _, .op o a, hu, env, next, h =>
      let oArg := opBank R.argReg
      let oHp := opBank R.hpReg
      let oOne := opBank R.oneReg
      let oRes := opBank R.resReg
      ram[ ⟪compileExpr R M a hu env next (by simpa [Expr.regSlots] using h)⟫;
           oArg ← rRes; oHp ← rHp; oOne ← rOne;
           ⟪(R.code o).rename opBank⟫;
           rHp ← oHp; rRes ← oRes ]
  | _, _, .nil, _, _, _, _ => ram[ rRes ← #0 ]
  | _, _, .cons x l, hu, env, next, h =>
      let s0 := slotReg next (by simp only [Expr.regSlots] at h; omega)
      ram[ ⟪compileExpr R M x hu.1 env next (by simp only [Expr.regSlots] at h; omega)⟫;
           s0 ← rRes;
           ⟪compileExpr R M l hu.2 env (next + 1) (by simp only [Expr.regSlots] at h; omega)⟫;
           ⟪allocCons rHp rRes rTmp0 rTmp1 rZero rOne s0 rRes⟫ ]
  | _, _, .len l, hu, env, next, h =>
      ram[ ⟪compileExpr R M l hu env next (by simpa [Expr.regSlots] using h)⟫;
           ⟪listLen rRes rRes rTmp0 rZero⟫ ]
  | _, _, .take n l, hu, env, next, h =>
      let s0 := slotReg next (by simp only [Expr.regSlots] at h; omega)
      ram[ ⟪compileExpr R M n hu.1 env next (by simp only [Expr.regSlots] at h; omega)⟫;
           s0 ← rRes;
           ⟪compileExpr R M l hu.2 env (next + 1) (by simp only [Expr.regSlots] at h; omega)⟫;
           rTmp0 ← rRes; rTmp1 ← s0; rTmp2 ← #0;
           ⟪revTakeIntoCode rHp rTmp0 rTmp1 rTmp2 rTmp3 rTmp4 rTmp5 rZero rOne⟫;
           rTmp0 ← rTmp2;
           ⟪revCode rHp rTmp0 rTmp2 rTmp3 rTmp4 rTmp5 rZero rOne⟫;
           rRes ← rTmp2 ]
  | _, _, .appendL a b, hu, env, next, h =>
      let s0 := slotReg next (by simp only [Expr.regSlots] at h; omega)
      let s1 := slotReg (next + 1) (by simp only [Expr.regSlots] at h; omega)
      ram[ ⟪compileExpr R M a hu.1 env next (by simp only [Expr.regSlots] at h; omega)⟫;
           s0 ← rRes;
           ⟪compileExpr R M b hu.2 env (next + 1) (by simp only [Expr.regSlots] at h; omega)⟫;
           s1 ← rRes;
           rTmp0 ← s0;
           ⟪revCode rHp rTmp0 rTmp2 rTmp3 rTmp4 rTmp5 rZero rOne⟫;
           rTmp0 ← rTmp2;
           ⟪listLen rTmp1 s0 rTmp3 rZero⟫;
           rTmp2 ← s1;
           ⟪revTakeIntoCode rHp rTmp0 rTmp1 rTmp2 rTmp3 rTmp4 rTmp5 rZero rOne⟫;
           rRes ← rTmp2 ]
  | _, _, .findB l p, hu, env, next, h =>
      let sCur := slotReg next (by simp only [Expr.regSlots] at h; omega)
      let sElem := slotReg (next + 1) (by simp only [Expr.regSlots] at h; omega)
      ram[ ⟪compileExpr R M l hu.1 env next (by simp only [Expr.regSlots] at h; omega)⟫;
           sCur ← rRes; rRes ← #0;
           while rZero < sCur do [
             sElem ← *sCur;
             ⟪readAt rTmp0 sCur sCur rOne⟫;
             ⟪compileExpr R M p hu.2 (RegEnv.cons sElem env) (next + 2)
               (by simp only [Expr.regSlots] at h; omega)⟫;
             if rRes = rZero then [ ⟪.skip⟫ ]
             else [ ⟪allocWords rHp rRes rTmp0 rOne ![sElem]⟫; sCur ← #0 ] ] ]
  | _, _, .anyB l p, hu, env, next, h =>
      let sCur := slotReg next (by simp only [Expr.regSlots] at h; omega)
      let sElem := slotReg (next + 1) (by simp only [Expr.regSlots] at h; omega)
      ram[ ⟪compileExpr R M l hu.1 env next (by simp only [Expr.regSlots] at h; omega)⟫;
           sCur ← rRes; rRes ← #0;
           while rZero < sCur do [
             sElem ← *sCur;
             ⟪readAt rTmp0 sCur sCur rOne⟫;
             ⟪compileExpr R M p hu.2 (RegEnv.cons sElem env) (next + 2)
               (by simp only [Expr.regSlots] at h; omega)⟫;
             if rRes = rZero then [ ⟪.skip⟫ ] else [ sCur ← #0 ] ] ]
  | _, _, .mapB l f, hu, env, next, h =>
      let sCur := slotReg next (by simp only [Expr.regSlots] at h; omega)
      let sAcc := slotReg (next + 1) (by simp only [Expr.regSlots] at h; omega)
      let sElem := slotReg (next + 2) (by simp only [Expr.regSlots] at h; omega)
      ram[ ⟪compileExpr R M l hu.1 env next (by simp only [Expr.regSlots] at h; omega)⟫;
           sCur ← rRes; sAcc ← #0;
           while rZero < sCur do [
             sElem ← *sCur;
             ⟪readAt rTmp0 sCur sCur rOne⟫;
             ⟪compileExpr R M f hu.2 (RegEnv.cons sElem env) (next + 3)
               (by simp only [Expr.regSlots] at h; omega)⟫;
             ⟪allocCons rHp sAcc rTmp0 rTmp1 rZero rOne rRes sAcc⟫ ];
           rTmp0 ← sAcc;
           ⟪revCode rHp rTmp0 rTmp2 rTmp3 rTmp4 rTmp5 rZero rOne⟫;
           rRes ← rTmp2 ]
  | _, _, .foldrB l z f, hu, env, next, h =>
      let sCur := slotReg next (by simp only [Expr.regSlots] at h; omega)
      let sAcc := slotReg (next + 1) (by simp only [Expr.regSlots] at h; omega)
      let sElem := slotReg (next + 2) (by simp only [Expr.regSlots] at h; omega)
      ram[ ⟪compileExpr R M l hu.left env next (by simp only [Expr.regSlots] at h; omega)⟫;
           sCur ← rRes;
           ⟪compileExpr R M z hu.right.left env (next + 1)
             (by simp only [Expr.regSlots] at h; omega)⟫;
           sAcc ← rRes;
           rTmp0 ← sCur;
           ⟪revCode rHp rTmp0 rTmp2 rTmp3 rTmp4 rTmp5 rZero rOne⟫;
           sCur ← rTmp2;
           while rZero < sCur do [
             sElem ← *sCur;
             ⟪readAt rTmp0 sCur sCur rOne⟫;
             ⟪compileExpr R M f hu.right.right (RegEnv.cons sElem (RegEnv.cons sAcc env)) (next + 3)
               (by simp only [Expr.regSlots] at h; omega)⟫;
             sAcc ← rRes ];
           rRes ← sAcc ]
  | _, _, .whileB b init step, hu, env, next, h =>
      let sCount := slotReg next (by simp only [Expr.regSlots] at h; omega)
      let sState := slotReg (next + 1) (by simp only [Expr.regSlots] at h; omega)
      ram[ ⟪compileExpr R M b hu.left env next (by simp only [Expr.regSlots] at h; omega)⟫;
           sCount ← rRes;
           ⟪compileExpr R M init hu.right.left env (next + 1)
             (by simp only [Expr.regSlots] at h; omega)⟫;
           sState ← rRes;
           while rZero < sCount do [
             sCount ← sCount - rOne;
             ⟪compileExpr R M step hu.right.right (RegEnv.cons sState env) (next + 2)
               (by simp only [Expr.regSlots] at h; omega)⟫;
             if rRes = rZero then [ sCount ← #0 ]
             else [ sState ← *rRes ] ];
           rRes ← sState ]
  | _, _, .mEmpty, _, _, _, _ => ram[ rRes ← #0 ]
  | _, _, .mGet (cap := cap) (k := k) (v := v) eqE ltE m key, hu, env, next, h =>
      let s0 := slotReg next (by simp only [Expr.regSlots] at h; omega)
      let mMap := mapBank M.mapReg
      let mKey := mapBank M.keyReg
      let mHp := mapBank M.hpReg
      let mZero := mapBank M.zeroReg
      let mOne := mapBank M.oneReg
      let mRes := mapBank M.resReg
      ram[ ⟪compileExpr R M m hu.right.right.right.left env next
             (by simp only [Expr.regSlots] at h; omega)⟫;
           s0 ← rRes;
           ⟪compileExpr R M key hu.right.right.right.right env (next + 1)
             (by simp only [Expr.regSlots] at h; omega)⟫;
           mMap ← s0; mKey ← rRes; mHp ← rHp; mZero ← rZero; mOne ← rOne;
           ⟪(M.getCode cap k v ⟨eqE, ltE⟩ (keyOrd_eq_some_of_uses hu.left)).rename mapBank⟫;
           rHp ← mHp; rRes ← mRes ]
  | _, _, .mSet (cap := cap) (k := k) (v := v) eqE ltE m key val, hu, env, next, h =>
      let s0 := slotReg next (by simp only [Expr.regSlots] at h; omega)
      let s1 := slotReg (next + 1) (by simp only [Expr.regSlots] at h; omega)
      let mMap := mapBank M.mapReg
      let mKey := mapBank M.keyReg
      let mVal := mapBank M.valReg
      let mHp := mapBank M.hpReg
      let mZero := mapBank M.zeroReg
      let mOne := mapBank M.oneReg
      let mRes := mapBank M.resReg
      ram[ ⟪compileExpr R M m hu.right.right.right.left env next
             (by simp only [Expr.regSlots] at h; omega)⟫;
           s0 ← rRes;
           ⟪compileExpr R M key hu.right.right.right.right.left env (next + 1)
             (by simp only [Expr.regSlots] at h; omega)⟫;
           s1 ← rRes;
           ⟪compileExpr R M val hu.right.right.right.right.right env (next + 2)
             (by simp only [Expr.regSlots] at h; omega)⟫;
           mMap ← s0; mKey ← s1; mVal ← rRes; mHp ← rHp; mZero ← rZero; mOne ← rOne;
           ⟪(M.setCode cap k v ⟨eqE, ltE⟩ (keyOrd_eq_some_of_uses hu.left)).rename mapBank⟫;
           rHp ← mHp; rRes ← mRes ]

/-! ## 4. Static Properties of `compileExpr` -/

section StaticProps

variable {B : Type} {S : SortInterp B} {O : OpSig B} {OI : OpsInterp S O}
  {BRep : ∀ w, BaseRepr S w} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
  {rOp rMap totalSlots : ℕ}
  (R : UniformOpsRealization OI BRep rOp) (M : MapOpsRealization OI BRep keyOrd rMap)

private def SafeReg (next : ℕ) (j : Fin (totalRegs rOp rMap totalSlots)) : Prop :=
  j = rZero ∨ j = rOne ∨ (10 + rOp + rMap ≤ j.val ∧ j.val < 10 + rOp + rMap + next)

private theorem SafeReg.mono {next n' : ℕ} {j : Fin (totalRegs rOp rMap totalSlots)}
    (hj : SafeReg next j) (hle : next ≤ n') : SafeReg n' j := by
  rcases hj with h1 | h2 | ⟨h3, h4⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr ⟨h3, by omega⟩)

private theorem SafeReg.ne_lt10 {next : ℕ} {j k : Fin (totalRegs rOp rMap totalSlots)}
    (hj : SafeReg next j) (hlt : k.val < 10) (h1 : k.val ≠ 1) (h2 : k.val ≠ 2) : j ≠ k := by
  intro hEq; subst hEq; simp only [SafeReg, rZero, rOne, Fin.ext_iff] at hj; omega

private theorem SafeReg.ne_slot {next k : ℕ} (hk : k < totalSlots)
    {j : Fin (totalRegs rOp rMap totalSlots)} (hj : SafeReg next j) (hle : next ≤ k) :
    j ≠ slotReg k hk := by
  intro hEq; subst hEq; simp only [SafeReg, slotReg, rZero, rOne, Fin.ext_iff] at hj; omega

private theorem SafeReg.ne_opBank {next : ℕ} {j : Fin (totalRegs rOp rMap totalSlots)}
    (hj : SafeReg next j) (i : Fin rOp) : opBank i ≠ j := by
  intro hEq; subst hEq; have := i.isLt
  simp only [SafeReg, opBank, rZero, rOne, Fin.ext_iff] at hj; omega

private theorem SafeReg.ne_mapBank {next : ℕ} {j : Fin (totalRegs rOp rMap totalSlots)}
    (hj : SafeReg next j) (i : Fin rMap) : mapBank i ≠ j := by
  intro hEq; subst hEq; have := i.isLt
  simp only [SafeReg, mapBank, rZero, rOne, Fin.ext_iff] at hj; omega

private theorem compileExpr_preserves_aux {Γ : List (Ty B)} {t : Ty B} (e : Expr O Γ t)
    (hu : UsesKeyOrd keyOrd e) (env : RegEnv Γ (totalRegs rOp rMap totalSlots))
    (next : ℕ) (h : next + e.regSlots ≤ totalSlots) (j : Fin (totalRegs rOp rMap totalSlots))
    (hj : SafeReg next j) :
    (compileExpr R M e hu env next h).Preserves j := by
  have hHp : j ≠ rHp := hj.ne_lt10 (by simp) (by simp) (by simp)
  have hRes : j ≠ rRes := hj.ne_lt10 (by simp) (by simp) (by simp)
  have hT0 : j ≠ rTmp0 := hj.ne_lt10 (by simp) (by simp) (by simp)
  have hT1 : j ≠ rTmp1 := hj.ne_lt10 (by simp) (by simp) (by simp)
  have hT2 : j ≠ rTmp2 := hj.ne_lt10 (by simp) (by simp) (by simp)
  have hT3 : j ≠ rTmp3 := hj.ne_lt10 (by simp) (by simp) (by simp)
  have hT4 : j ≠ rTmp4 := hj.ne_lt10 (by simp) (by simp) (by simp)
  have hT5 : j ≠ rTmp5 := hj.ne_lt10 (by simp) (by simp) (by simp)
  have hOp : ∀ i : Fin rOp, opBank i ≠ j := hj.ne_opBank
  have hMap : ∀ i : Fin rMap, mapBank i ≠ j := hj.ne_mapBank
  have hOpRen : ∀ c : Code .standard rOp, (c.rename opBank).Preserves j :=
    fun c => Code.preserves_rename_of_forall_ne c opBank j hOp
  have hMapRen : ∀ c : Code .standard rMap, (c.rename mapBank).Preserves j :=
    fun c => Code.preserves_rename_of_forall_ne c mapBank j hMap
  have hRev := revCode_preserves (r := totalRegs rOp rMap totalSlots)
    rHp rTmp0 rTmp2 rTmp3 rTmp4 rTmp5 rZero rOne hHp hT0 hT2 hT3 hT4 hT5
  have hTake := revTakeIntoCode_preserves (r := totalRegs rOp rMap totalSlots)
    rHp rTmp0 rTmp1 rTmp2 rTmp3 rTmp4 rTmp5 rZero rOne hHp hT0 hT1 hT2 hT3 hT4 hT5
  have hSum : ∀ f s, (allocSum f rHp rRes rTmp0 rTmp1 rOne s).Preserves j :=
    fun f s => allocSum_preserves f rHp rRes rTmp0 rTmp1 rOne s hHp hRes hT0 hT1
  have hAW : ∀ {m} [NeZero m] (ws : Fin m → Fin (totalRegs rOp rMap totalSlots)),
      (allocWords rHp rRes rTmp0 rOne ws).Preserves j :=
    fun ws => allocWords_preserves rHp rRes rTmp0 rOne ws hHp hRes hT0
  have hLen : ∀ d p c (hd : j ≠ d) (hc : j ≠ c), (listLen d p c rZero).Preserves j :=
    fun d p c hd hc => readNullableField_preserves d p c rZero 2 hd hc
  have hCons : ∀ d a b (hd : j ≠ d), (allocCons rHp d rTmp0 rTmp1 rZero rOne a b).Preserves j :=
    fun d a b hd => allocCons_preserves rHp d rTmp0 rTmp1 rZero rOne a b hHp hd hT0 hT1
  induction e generalizing next <;>
    simp only [compileExpr, readAt, Code.Preserves, Op.dest, Op.bin, ne_eq, Option.some.injEq,
      hHp.symm, hRes.symm, hT0.symm, hT1.symm, hT2.symm, hOp, hMap, hOpRen, hMapRen, hRev, hTake,
      hSum, hAW, hLen _ _ _ hRes hT0, hLen _ _ _ hT1 hT3, hCons _ _ _ hRes,
      fun hk => (hj.ne_slot hk (Nat.le_refl _)).symm,
      fun d hk => (hj.ne_slot hk (Nat.le_add_right next d)).symm,
      fun d hk a b => hCons _ a b (hj.ne_slot hk (Nat.le_add_right next d)),
      not_false_eq_true, true_and, and_true] <;>
    (repeat (any_goals apply And.intro)) <;>
    (clear hHp hRes hT0 hT1 hT2 hT3 hT4 hT5 hOp hMap hOpRen hMapRen hRev hTake hSum hAW hLen hCons;
      apply_assumption; refine hj.mono ?_; omega)

/-- Compiled expressions preserve the constant-`0` register `rZero`. -/
theorem compileExpr_preserves_zero {Γ : List (Ty B)} {t : Ty B} (e : Expr O Γ t)
    (hu : UsesKeyOrd keyOrd e) (env : RegEnv Γ (totalRegs rOp rMap totalSlots))
    (next : ℕ) (h : next + e.regSlots ≤ totalSlots) :
    (compileExpr R M e hu env next h).Preserves rZero :=
  compileExpr_preserves_aux R M e hu env next h rZero (Or.inl rfl)

/-- Compiled expressions preserve the constant-`1` register `rOne`. -/
theorem compileExpr_preserves_one {Γ : List (Ty B)} {t : Ty B} (e : Expr O Γ t)
    (hu : UsesKeyOrd keyOrd e) (env : RegEnv Γ (totalRegs rOp rMap totalSlots))
    (next : ℕ) (h : next + e.regSlots ≤ totalSlots) :
    (compileExpr R M e hu env next h).Preserves rOne :=
  compileExpr_preserves_aux R M e hu env next h rOne (Or.inr (Or.inl rfl))

/-- Compiled expressions preserve every slot strictly below `next`. -/
theorem compileExpr_preserves_slot {Γ : List (Ty B)} {t : Ty B} (e : Expr O Γ t)
    (hu : UsesKeyOrd keyOrd e) (env : RegEnv Γ (totalRegs rOp rMap totalSlots))
    (next : ℕ) (h : next + e.regSlots ≤ totalSlots) {k : ℕ} (hk : k < totalSlots) (hlt : k < next) :
    (compileExpr R M e hu env next h).Preserves (slotReg k hk) :=
  compileExpr_preserves_aux R M e hu env next h (slotReg k hk)
    (Or.inr (Or.inr ⟨by simp [slotReg], by simp [slotReg]; omega⟩))

/-- Compiled expressions never read the physical word width `w`. -/
theorem compileExpr_not_readsWidth {Γ : List (Ty B)} {t : Ty B} (e : Expr O Γ t)
    (hu : UsesKeyOrd keyOrd e) (env : RegEnv Γ (totalRegs rOp rMap totalSlots))
    (next : ℕ) (h : next + e.regSlots ≤ totalSlots) :
    ¬(compileExpr R M e hu env next h).ReadsWidth := by
  induction e generalizing next <;>
    simp only [compileExpr, readAt, listLen, Code.ReadsWidth, Op.ReadsWidth, Op.bin,
      Code.readsWidth_rename, R.not_readsWidth, M.get_not_readsWidth, M.set_not_readsWidth,
      allocSum_not_readsWidth, allocWords_not_readsWidth, allocCons_not_readsWidth,
      readNullableField_not_readsWidth, revTakeIntoCode_not_readsWidth, revCode_not_readsWidth,
      reduceCtorEq, or_false, false_or, not_or, not_false_eq_true] <;>
    (repeat (any_goals apply And.intro)) <;>
    apply_assumption

/-- Compiled expressions are deterministic (`rand`-free). -/
theorem compileExpr_isRandFree {Γ : List (Ty B)} {t : Ty B} (e : Expr O Γ t)
    (hu : UsesKeyOrd keyOrd e) (env : RegEnv Γ (totalRegs rOp rMap totalSlots))
    (next : ℕ) (h : next + e.regSlots ≤ totalSlots) :
    (compileExpr R M e hu env next h).IsRandFree := by
  induction e generalizing next <;>
    simp only [compileExpr, readAt, listLen, Code.IsRandFree,
      Code.isRandFree_rename, R.isRandFree, M.get_isRandFree, M.set_isRandFree,
      allocSum_isRandFree, allocWords_isRandFree, allocCons_isRandFree,
      readNullableField_isRandFree, revTakeIntoCode_isRandFree, revCode_isRandFree,
      true_and, and_true] <;>
    (repeat (any_goals apply And.intro)) <;>
    apply_assumption

end StaticProps

/-! ## 5. Compiler Specification (`CompileSpec`) and Non-Loop Execution Lemmas -/

/-- Execution specification of a compiled expression `e`: from any well-formed, fitting,
represented environment with physical word width `w` satisfying `e.widthAt OI W ρ ≤ w` and
sufficient arena headroom, `compileExpr` halts in at most `compileTimeFactor R M * e.costAt OI ρ`
instructions and allocates at most `compileSpaceFactor R M * e.costAt OI ρ` arena words. The result
in `rRes` is a well-formed, `ValMapValid` representation of a value equivalent to `e.eval OI ρ`
under `SemEquiv`, fitting at `e.widthAt OI W ρ`.
-/
@[expose] def CompileSpec {B : Type} {S : SortInterp B} {O : OpSig B} {OI : OpsInterp S O}
    {BRep : ∀ w, BaseRepr S w} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
    {rOp rMap totalSlots : ℕ}
    (R : UniformOpsRealization OI BRep rOp) (M : MapOpsRealization OI BRep keyOrd rMap)
    {Γ : List (Ty B)} {t : Ty B} (e : Expr O Γ t) (hu : UsesKeyOrd keyOrd e)
    (env : RegEnv Γ (totalRegs rOp rMap totalSlots)) (next : ℕ)
    (h : next + e.regSlots ≤ totalSlots) : Prop :=
  ∀ (w W : ℕ) (x : Data (totalRegs rOp rMap totalSlots)) (ρ : Env S Γ),
    env.Below next →
    x.Bounded w →
    1 ≤ x.regs rHp → x.regs rZero = 0 → x.regs rOne = 1 →
    EnvWellFormed OI keyOrd ρ → Env.Fits S W ρ →
    EnvRep OI keyOrd (BRep w) (x.regs rHp) x.mem env x.regs ρ →
    e.widthAt OI W ρ ≤ w →
    Fits w (x.regs rHp + compileSpaceFactor R M * e.costAt OI ρ) →
    ∃ y v',
      ExecWithin w (compileExpr R M e hu env next h) x y (compileTimeFactor R M * e.costAt OI ρ) ∧
      PrefixFrame (x.regs rHp) (x.regs rHp) (y.regs rHp) x.mem y.mem ∧
      y.regs rHp ≤ x.regs rHp + compileSpaceFactor R M * e.costAt OI ρ ∧
      WellFormedVal OI keyOrd t v' ∧
      SemEquiv OI keyOrd t v' (e.eval OI ρ) ∧
      t.Fits S (e.widthAt OI W ρ) v' ∧
      ValRep (BRep w) (y.regs rHp) y.mem t v' (y.regs rRes) ∧
      ValMapValid OI keyOrd (BRep w) (y.regs rHp) y.mem t v' (y.regs rRes)

/-- Helper: extract post-execution preservation (`rZero`, `rOne`, `EnvRep`, `Bounded`) from
`compileExpr`. -/
theorem compileExpr_post {B : Type} {S : SortInterp B} {O : OpSig B} {OI : OpsInterp S O}
    {BRep : ∀ w, BaseRepr S w} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
    {rOp rMap totalSlots : ℕ}
    (R : UniformOpsRealization OI BRep rOp) (M : MapOpsRealization OI BRep keyOrd rMap)
    {Γ : List (Ty B)} {t : Ty B} {e : Expr O Γ t} {hu : UsesKeyOrd keyOrd e}
    {env : RegEnv Γ (totalRegs rOp rMap totalSlots)} {next : ℕ}
    {h : next + e.regSlots ≤ totalSlots} {w T : ℕ} {x y : Data _} {ρ : Env S Γ}
    (hbelow : env.Below next) (hbdd : x.Bounded w) (hz : x.regs rZero = 0) (ho : x.regs rOne = 1)
    (he : ExecWithin w (compileExpr R M e hu env next h) x y T)
    (hext : PrefixFrame (x.regs rHp) (x.regs rHp) (y.regs rHp) x.mem y.mem)
    (hrep : EnvRep OI keyOrd (BRep w) (x.regs rHp) x.mem env x.regs ρ) :
    y.Bounded w ∧ y.regs rZero = 0 ∧ y.regs rOne = 1 ∧
      EnvRep OI keyOrd (BRep w) (y.regs rHp) y.mem env y.regs ρ ∧
      (∀ (k : ℕ) (hk : k < totalSlots), k < next → y.regs (slotReg k hk) = x.regs (slotReg k hk)) :=
  ⟨he.bounded hbdd,
   (he.regs_eq (compileExpr_preserves_zero R M e hu env next h)).trans hz,
   (he.regs_eq (compileExpr_preserves_one R M e hu env next h)).trans ho,
   hrep.frame_regs hbelow hext fun _ hk hlt =>
     he.regs_eq (compileExpr_preserves_slot R M e hu env next h hk hlt),
   fun _ hk hlt => he.regs_eq (compileExpr_preserves_slot R M e hu env next h hk hlt)⟩

/-- Helper: saving `rRes` into `slotReg next` takes 1 instruction and preserves `rHp`, `rZero`,
`rOne`, `EnvRep`, `Bounded`, `ValRep`, `ValMapValid`, and every earlier slot. -/
theorem save_res_slot {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
    {w rOp rMap totalSlots next : ℕ}
    {BRep : BaseRepr S w} {Γ : List (Ty B)} {t : Ty B}
    {env : RegEnv Γ (totalRegs rOp rMap totalSlots)} {x : Data _} {ρ : Env S Γ} {a : t.denote S}
    (hbelow : env.Below next) (hnext : next < totalSlots)
    (hbdd : x.Bounded w) (hz : x.regs rZero = 0) (ho : x.regs rOne = 1)
    (hrep : EnvRep OI keyOrd BRep (x.regs rHp) x.mem env x.regs ρ)
    (ha : ValRep BRep (x.regs rHp) x.mem t a (x.regs rRes))
    (hva : ValMapValid OI keyOrd BRep (x.regs rHp) x.mem t a (x.regs rRes)) :
    let s := slotReg next hnext
    let x' := x.set s (x.regs rRes)
    ExecWithin (B := .standard) w (ram[ s ← rRes ]) x x' 1 ∧
      x'.Bounded w ∧ x'.regs rHp = x.regs rHp ∧ x'.regs rZero = 0 ∧ x'.regs rOne = 1 ∧
      x'.mem = x.mem ∧ x'.regs s = x.regs rRes ∧
      ValRep BRep (x'.regs rHp) x'.mem t a (x'.regs s) ∧
      ValMapValid OI keyOrd BRep (x'.regs rHp) x'.mem t a (x'.regs s) ∧
      EnvRep OI keyOrd BRep (x'.regs rHp) x'.mem env x'.regs ρ := by
  intro s x'
  have hhp : x'.regs rHp = x.regs rHp := Data.set_regs_of_ne (lt_ten_ne_slot (by simp) next hnext) _
  refine ⟨ExecWithin.copy, hbdd.set (hbdd.1 rRes), hhp,
    (Data.set_regs_of_ne (lt_ten_ne_slot (by simp) next hnext) _).trans hz,
    (Data.set_regs_of_ne (lt_ten_ne_slot (by simp) next hnext) _).trans ho, rfl,
    Data.set_regs_self x s _,
    by rw [hhp, Data.set_regs_self]; exact ha,
    by rw [hhp, Data.set_regs_self]; exact hva,
    hhp ▸ hrep.set_slot hbelow hnext le_rfl (x.regs rRes)⟩

/-- Execute `dstHd ← *src; readAt rTmp0 dstTl src rOne` on a nonempty `ValRep` cons cell,
loading the head into `dstHd` and the tail pointer into `dstTl` while preserving memory and
all registers outside `{dstHd, dstTl, rTmp0}`, and composing with any right-associated
continuation. -/
theorem load_cons_exec {B : Type} {S : SortInterp B} {O : OpSig B} {OI : OpsInterp S O}
    {BRep : ∀ w, BaseRepr S w} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
    {rOp rMap totalSlots w : ℕ} {t : Ty B}
    (src dstHd dstTl : Fin (totalRegs rOp rMap totalSlots))
    (hsrcHd : src ≠ dstHd) (hdTl : dstHd ≠ dstTl)
    (hHdO : rOne ≠ dstHd) (hHdT0 : dstHd ≠ rTmp0)
    (x : Data (totalRegs rOp rMap totalSlots)) {a : t.denote S} {tl : List (t.denote S)}
    (hbdd : x.Bounded w) (ho : x.regs rOne = 1) (hfitHp : Fits w (x.regs rHp))
    (hrep : ValRep (BRep w) (x.regs rHp) x.mem (.list t) (a :: tl) (x.regs src))
    (hval : ValMapValid OI keyOrd (BRep w) (x.regs rHp) x.mem (.list t) (a :: tl) (x.regs src)) :
    ∃ y, (∀ {post T z}, ExecWithin w post y z T →
        ExecWithin w (ram[ dstHd ← *src; ⟪readAt rTmp0 dstTl src rOne⟫; ⟪post⟫ ]) x z (3 + T)) ∧
      y.Bounded w ∧ y.mem = x.mem ∧
      (∀ j, j ≠ dstHd → j ≠ dstTl → j ≠ rTmp0 → y.regs j = x.regs j) ∧
      ValRep (BRep w) (x.regs rHp) x.mem t a (y.regs dstHd) ∧
      ValMapValid OI keyOrd (BRep w) (x.regs rHp) x.mem t a (y.regs dstHd) ∧
      ValRep (BRep w) (x.regs rHp) x.mem (.list t) tl (y.regs dstTl) ∧
      ValMapValid OI keyOrd (BRep w) (x.regs rHp) x.mem (.list t) tl (y.regs dstTl) := by
  obtain ⟨hbound, hrepHd, hrepTl⟩ :
      x.regs src + 1 ≤ x.regs rHp ∧
      ValRep (BRep w) (x.regs rHp) x.mem t a (x.mem (x.regs src)) ∧
      ValRep (BRep w) (x.regs rHp) x.mem (.list t) tl (x.mem (x.regs src + 1)) :=
    match hrep with
    | .cons (hdW := hdW) (tlPtr := tlPtr) _ hb _ _ hcell hhd htl => by
      have h0 : x.mem (x.regs src) = hdW := by
        simpa [Block.Realizes, Block.read] using hcell 0
      have h1 : x.mem (x.regs src + 1) = tlPtr := by
        simpa [Block.Realizes, Block.read] using hcell 1
      exact ⟨by omega, h0 ▸ hhd, h1 ▸ htl⟩
  set y₁ := x.set dstHd (x.mem (x.regs src))
  have hy₁ : ∀ j, j ≠ dstHd → y₁.regs j = x.regs j := fun _ h => Data.set_regs_of_ne h _
  have hy₁src : y₁.regs src = x.regs src := hy₁ src hsrcHd
  obtain ⟨y₂, heTl, hy₂Mem, hy₂Tl, hy₂Regs⟩ := readAt_offset1_exec dstTl src rTmp0 rOne y₁
    ((hy₁ rOne hHdO).trans ho) (hfitHp.of_le (by rw [hy₁src]; omega))
  have hy₂Hd : y₂.regs dstHd = x.mem (x.regs src) :=
    (hy₂Regs dstHd hdTl hHdT0).trans (Data.set_regs_self x dstHd _)
  have hy₂Tl' : y₂.regs dstTl = x.mem (x.regs src + 1) := by
    simpa only [y₁, Data.set_mem, hy₁src] using hy₂Tl
  exact ⟨y₂, fun h => (ExecWithin.load.seq (heTl.within.seq h)).mono (by omega),
    heTl.within.bounded ((ExecWithin.load (B := .standard)).bounded hbdd), hy₂Mem,
    fun j h1 h2 h3 => (hy₂Regs j h2 h3).trans (hy₁ j h1),
    hy₂Hd.symm ▸ hrepHd, hy₂Hd.symm ▸ hval.1, hy₂Tl'.symm ▸ hrepTl, hy₂Tl'.symm ▸ hval.2⟩

section NonLoopLemmas

variable {B : Type} {S : SortInterp B} {O : OpSig B} {OI : OpsInterp S O}
  {BRep : ∀ w, BaseRepr S w} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
  {rOp rMap totalSlots : ℕ}
  (R : UniformOpsRealization OI BRep rOp) (M : MapOpsRealization OI BRep keyOrd rMap)

/-- Helper: sequential evaluation of `a`, saving to `s0 = slotReg next`, evaluating `b`, and
continuing with `post` in right-associated `Code.seq` order. -/
theorem eval_two_seq_cont {Γ : List (Ty B)} {ta tb : Ty B}
    {a : Expr O Γ ta} {b : Expr O Γ tb} {hua : UsesKeyOrd keyOrd a} {hub : UsesKeyOrd keyOrd b}
    {env : RegEnv Γ (totalRegs rOp rMap totalSlots)} {next : ℕ}
    {ha : next + a.regSlots ≤ totalSlots} {hb : next + 1 + b.regSlots ≤ totalSlots}
    (hnext : next < totalSlots) (hbelow : env.Below next)
    (specA : CompileSpec R M a hua env next ha)
    (specB : CompileSpec R M b hub env (next + 1) hb)
    {w W Tpost : ℕ} {x : Data _} {ρ : Env S Γ}
    (post : Code .standard (totalRegs rOp rMap totalSlots))
    {P : Data (totalRegs rOp rMap totalSlots) → Prop}
    (hbdd : x.Bounded w) (hpos : 1 ≤ x.regs rHp) (hz : x.regs rZero = 0) (ho : x.regs rOne = 1)
    (hwf : EnvWellFormed OI keyOrd ρ) (hfit : Env.Fits S W ρ)
    (hrep : EnvRep OI keyOrd (BRep w) (x.regs rHp) x.mem env x.regs ρ)
    (hWa : a.widthAt OI W ρ ≤ w) (hWb : b.widthAt OI W ρ ≤ w)
    (hSp : Fits w (x.regs rHp + compileSpaceFactor R M * (a.costAt OI ρ + b.costAt OI ρ)))
    (hpost : ∀ (y : Data _) (va : ta.denote S) (vb : tb.denote S),
      y.Bounded w → 1 ≤ y.regs rHp → y.regs rZero = 0 → y.regs rOne = 1 →
      PrefixFrame (x.regs rHp) (x.regs rHp) (y.regs rHp) x.mem y.mem →
      y.regs rHp ≤ x.regs rHp + compileSpaceFactor R M * (a.costAt OI ρ + b.costAt OI ρ) →
      WellFormedVal OI keyOrd ta va → WellFormedVal OI keyOrd tb vb →
      SemEquiv OI keyOrd ta va (a.eval OI ρ) → SemEquiv OI keyOrd tb vb (b.eval OI ρ) →
      ta.Fits S (a.widthAt OI W ρ) va → tb.Fits S (b.widthAt OI W ρ) vb →
      ValRep (BRep w) (y.regs rHp) y.mem ta va (y.regs (slotReg next hnext)) →
      ValMapValid OI keyOrd (BRep w) (y.regs rHp) y.mem ta va (y.regs (slotReg next hnext)) →
      ValRep (BRep w) (y.regs rHp) y.mem tb vb (y.regs rRes) →
      ValMapValid OI keyOrd (BRep w) (y.regs rHp) y.mem tb vb (y.regs rRes) →
      EnvRep OI keyOrd (BRep w) (y.regs rHp) y.mem env y.regs ρ →
      ∃ z, ExecWithin w post y z Tpost ∧ P z) :
    let s0 := slotReg next hnext
    ∃ z, ExecWithin w (ram[ ⟪compileExpr R M a hua env next ha⟫; s0 ← rRes;
          ⟪compileExpr R M b hub env (next + 1) hb⟫; ⟪post⟫ ])
        x z (compileTimeFactor R M * (a.costAt OI ρ + b.costAt OI ρ) + 1 + Tpost) ∧ P z := by
  intro s0
  obtain ⟨x₁, va, he1, hext1, hsp1, hwfa, heqa, hfita, hrepa, hvala⟩ :=
    specA w W x ρ hbelow hbdd hpos hz ho hwf hfit hrep hWa
      (hSp.of_le (by rw [Nat.mul_add]; omega))
  obtain ⟨hbdd1, hz1, ho1, hrep1, -⟩ :=
    compileExpr_post R M hbelow hbdd hz ho he1 hext1 hrep
  obtain ⟨heS, hbdd2, hhp2, hz2, ho2, hmem2, -, hs0Rep, hs0Val, hrep2⟩ :=
    save_res_slot hbelow hnext hbdd1 hz1 ho1 hrep1 hrepa hvala
  set x₂ := x₁.set s0 (x₁.regs rRes)
  have hSp2 : Fits w (x₂.regs rHp + compileSpaceFactor R M * b.costAt OI ρ) :=
    hSp.of_le (by rw [hhp2, Nat.mul_add]; omega)
  obtain ⟨y, vb, he3, hext3, hsp3, hwfb, heqb, hfitb, hrepb, hvalb⟩ :=
    specB w W x₂ ρ (hbelow.mono (Nat.le_succ _)) hbdd2 (by have := hext1.le; omega) hz2 ho2
      hwf hfit hrep2 hWb hSp2
  obtain ⟨hbddy, hzy, hoy, hrepy, hslots⟩ :=
    compileExpr_post R M (hbelow.mono (Nat.le_succ _)) hbdd2 hz2 ho2 he3 hext3 hrep2
  have hextAll : PrefixFrame (x.regs rHp) (x.regs rHp) (y.regs rHp) x.mem y.mem :=
    hext1.trans_frontier (by rw [← hhp2, ← hmem2]; exact hext3)
  have hs0y : ValRep (BRep w) (y.regs rHp) y.mem ta va (y.regs s0) := by
    rw [hslots next hnext (Nat.lt_succ_self next)]
    exact ValRep.frame hext3 hs0Rep
  have hs0vy : ValMapValid OI keyOrd (BRep w) (y.regs rHp) y.mem ta va (y.regs s0) := by
    rw [hslots next hnext (Nat.lt_succ_self next)]
    exact ValMapValid.frame hext3 hs0Rep hs0Val
  obtain ⟨z, hePost, hPz⟩ := hpost y va vb hbddy (by have := hextAll.le; omega) hzy hoy hextAll
    (by rw [Nat.mul_add]; omega) hwfa hwfb heqa heqb hfita hfitb hs0y hs0vy hrepb hvalb hrepy
  have ht : compileTimeFactor R M * a.costAt OI ρ +
      (1 + (compileTimeFactor R M * b.costAt OI ρ + Tpost)) ≤
      compileTimeFactor R M * (a.costAt OI ρ + b.costAt OI ρ) + 1 + Tpost := by
    rw [Nat.mul_add]; omega
  exact ⟨z, (he1.seq (heS.seq (he3.seq hePost))).mono ht, hPz⟩

end NonLoopLemmas

end Cslib.Computability.CostedIR
