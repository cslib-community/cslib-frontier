/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module

-- upstream: candidate
public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.FourRussians.Lowering
public import CslibFrontier.Computability.WordRAM.Function
public import CslibFrontier.Computability.WordRAM.Realization.Basic
import CslibFrontier.Computability.WordRAM.BoundedExecRename
import CslibFrontier.Computability.WordRAM.FourRussians.TableBuild
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map

/-!
# Whole-Algorithm Four-Russians Reduction on the Standard Word RAM

Compiles arbitrary structured, flat, randomized, and `RealizesBounded` algorithms over a
`MixedOpFamily` into single fixed standard Word-RAM programs (`Code .standard`,
`Program .standard`) using Layout B (`tabBase = M`, unshifted caller `[0, M)`), within
`O_{C_w,δ}(2^((c+1)*Lc) + 2^(ε*Lf))` extra words and build instructions:

## Main definitions

* `Cslib.WordRAM.FourRussians.capMixed`: runtime cap wrapper turning uncapped `MixedOpFamily` code
  into `(some Lc, some Lf)` code with zero syntactic change, allowing one fixed standard code to
  serve all `(Lc, Lf)`.
* `Cslib.WordRAM.FourRussians.projMixed`, `Cslib.WordRAM.FourRussians.clipData`,
  `Cslib.WordRAM.FourRussians.MixedInv`: Layout-B projection, memory clipping above `M`, and
  address-bounded word-fit invariant.
* `Cslib.WordRAM.FourRussians.liftParamsReg`: embedding of `r + 4` parameter-setup registers into
  compiled Layout-B register files.

## Main results

* `Cslib.WordRAM.FourRussians.elimMixed_execBounded_of_lowering`,
  `Cslib.WordRAM.FourRussians.elimMixed_execBounded`,
  `Cslib.WordRAM.FourRussians.elimMixed_execRandBounded`,
  `Cslib.WordRAM.FourRussians.elimMixed_execCodeDist_of_lowering`,
  `Cslib.WordRAM.FourRussians.elimMixed_execCodeDist`: `n`-free deterministic, randomized, and
  distributional Layout-B reductions over `MixedOpFamily`.
* `Cslib.WordRAM.FourRussians.paramsPrefix_init_execBounded`,
  `Cslib.WordRAM.FourRussians.elimMixed_computesInTime`,
  `Cslib.WordRAM.FourRussians.elimMixed_uniformComputableInTime`,
  `Cslib.WordRAM.FourRussians.elimMixed_uniformDecidableInTime`,
  `Cslib.WordRAM.FourRussians.elimMixed_program_halts`,
  `Cslib.WordRAM.FourRussians.elimMixed_realizesBounded`: flat `Program`, decision, randomized
  halting, and `RealizesBounded` lowering endpoints.
-/

public section

namespace Cslib.WordRAM.FourRussians

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.WordRAM.Resizable
open Cslib.DataStructure Cslib.Probability
open scoped ENNReal

/-! ## §1. `capMixed`, Layout-B Embedding, & Mixed-Step Bridge -/

/-- Tag uncapped `MixedOpFamily` code with runtime capacity bounds `(some Lc, some Lf)`. -/
@[expose] def capMixed {F : MixedOpFamily} {B : Basis} {r : ℕ} (Lc Lf : ℕ) :
    Code (F.toBasis B none none) r → Code (F.toBasis B (some Lc) (some Lf)) r :=
  Cslib.Program.Code.map
    (Sum.map (fun
      | .const d v => .const d v
      | .copy d s => .copy d s
      | .alu (.inl f) d args => .alu (.inl f) d args
      | .alu (.inr i) d args => .alu (.inr i) d args
      | .load d a => .load d a
      | .store a s => .store a s) id) id

/-- Project lowered Layout-B data back to caller registers `0..r-1` and `[0, M)` memory. -/
@[expose] def projMixed {r rAux : ℕ} (M : ℕ) (z : Data (r + (4 + rAux))) : Data r where
  regs i := z.regs (Fin.castAdd (4 + rAux) i)
  mem a := if a < M then z.mem a else 0

/-- Zero caller memory at all addresses `M` and above. -/
@[expose] def clipData {r : ℕ} (M : ℕ) (x : Data r) : Data r where
  regs := x.regs
  mem a := if a < M then x.mem a else 0

private theorem clipData_mem_lt {r M : ℕ} (x : Data r) {a : ℕ} (ha : a < M) :
    (clipData M x).mem a = x.mem a := by
  dsimp only [clipData]
  split_ifs
  rfl

private theorem clipData_mem_ge {r M : ℕ} (x : Data r) {a : ℕ} (ha : M ≤ a) :
    (clipData M x).mem a = 0 := by
  dsimp only [clipData]
  split_ifs
  · omega
  · rfl

private theorem clipData_set {r M : ℕ} (x : Data r) (i : Fin r) (v : ℕ) :
    clipData M (x.set i v) = (clipData M x).set i v := rfl

private theorem clipData_cond {r M : ℕ} (t : Cond r) (x : Data r) :
    t.Holds (clipData M x) ↔ t.Holds x := by
  cases t <;> rfl

private theorem clipData_op_eval {B : Basis} {r w M : ℕ} {o : Op B r} {x y : Data r}
    (hb : o.BoundedAccess M x) (ho : o.eval w x = some y) :
    o.eval w (clipData M x) = some (clipData M y) := by
  cases o with
  | const d v =>
    simp only [Op.eval, Data.put, Option.ite_none_right_eq_some, Option.some.injEq] at ho ⊢
    exact ⟨ho.1, ho.2 ▸ (clipData_set x d v).symm⟩
  | copy d s =>
    obtain rfl := Option.some.inj ho
    exact congrArg some (clipData_set x d (x.regs s)).symm
  | alu f d args =>
    rcases Option.bind_eq_some_iff.mp ho with ⟨v, hv, hput⟩
    dsimp only [Data.put] at hput
    split_ifs at hput with hf
    obtain rfl := Option.some.inj hput
    dsimp only [Op.eval]
    rw [show (clipData M x).regs = x.regs from rfl, hv]
    simp only [Bind.bind, Option.bind, Data.put, hf, ↓reduceIte, clipData_set]
  | load d a =>
    have ha : x.regs a < M := hb
    obtain rfl := Option.some.inj ho
    simp only [Op.eval, clipData, ha, ↓reduceIte]
    rfl
  | store a s =>
    have ha : x.regs a < M := hb
    obtain rfl := Option.some.inj ho
    refine congrArg some (Data.ext rfl (funext fun b => ?_))
    by_cases hbM : b < M <;> by_cases hb_eq : b = x.regs a <;>
      simp only [clipData, Data.write, ha, hbM, hb_eq, ↓reduceIte, Function.update_apply]

private theorem clipData_evalBounded {B : Basis} {r w M : ℕ} {o : Op B r} {a b : Data r}
    (he : (boundedInstructionSet w M B r).eval (Sum.inl o) a = some b) :
    (boundedInstructionSet w M B r).eval (Sum.inl o) (clipData M a) = some (clipData M b) := by
  obtain ⟨hb, hy⟩ := boundedInstructionSet_eval_eq_some.mp he
  exact boundedInstructionSet_eval_eq_some.mpr ⟨by cases o <;> exact hb, clipData_op_eval hb hy⟩

private theorem execBoundedExact_clipMem {B : Basis} {r w M n : ℕ} {c : Code B r}
    {x y : Data r} (he : ExecBoundedExact w M c x y n) :
    ExecBoundedExact w M c (clipData M x) (clipData M y) n := by
  simpa only [Cslib.Program.Code.map_id] using
    Cslib.Program.Exec.map (I := boundedInstructionSet w M B r)
    (J := boundedInstructionSet w M B r) (op := id) (test := id) (state := clipData M)
    (fun o a b h => match o with
      | .inl _ => clipData_evalBounded h
      | .inr _ => by simp only [boundedInstructionSet, reduceCtorEq] at h)
    (fun _ _ => clipData_cond _ _) he

private theorem execBounded_clipMem {B : Basis} {r w M T : ℕ} {c : Code B r} {x y : Data r}
    (h : ExecBounded w M c x y T) :
    ExecBounded w M c (clipData M x) (clipData M y) T := by
  rcases h with ⟨n, hn, he⟩
  exact ⟨n, hn, execBoundedExact_clipMem he⟩

private theorem execRandBounded_clipMem {B : Basis} {r w M : ℕ} {c : Code B r} {x : Data r}
    {m : ProbComp (Data r × ℕ)} (h : ExecRandBounded w M c x m) :
    ExecRandBounded w M c (clipData M x)
      ((fun z : Data r × ℕ => (clipData M z.1, z.2)) <$> m) := by
  have ops (o : GenericOp B r) (a : Data r) (dist : ProbComp (Data r))
      (he : evalBoundedRandOp w M o a = some dist) :
      evalBoundedRandOp w M o (clipData M a) = some (clipData M <$> dist) := by
    rcases o with o | draw
    · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp he
      simp only [evalBoundedRandOp, map_pure]
      exact congrArg (Option.map pure) (clipData_evalBounded hy)
    · rcases draw with ⟨dst, src⟩
      dsimp only [evalBoundedRandOp, evalGenericOp] at he ⊢
      have hf : Fits w (a.regs src) := by
        split_ifs at he with hf
        exact hf
      simp only [clipData, hf, ↓reduceIte, Option.some.injEq] at he ⊢
      subst dist
      rfl
  simpa only [Cslib.Program.Code.map_id] using
    Cslib.Program.ExecRand.map (I := boundedInstructionSet w M B r)
    (J := boundedInstructionSet w M B r) (op := id) (test := id)
    (state := clipData M) ops clipData_cond h

private noncomputable def mixedBankSpec {F : MixedOpFamily} {S : StorageBackend} {ε : ℝ}
    (L : MixedLowering F S ε) : BankSpec L.qTab where
  cMax := L.cMax
  hc2 := L.two_le_cMax
  rSplit := L.rSplit
  w₀ := L.w₀
  hr1 := L.one_le_rSplit
  hrw := L.rSplit_lt_w₀
  isCompat := L.isCompat
  slack := L.slack
  hsl := L.slack_lt_w₀
  subOps := L.subOps
  nRegs := fun t => (L.subOps_compatible t).2.choose
  prog := fun t => (L.subOps_compatible t).2.choose_spec.choose
  hnw := fun t => (L.subOps_compatible t).2.choose_spec.choose_spec.1
  hrun := fun t k x => (L.subOps_compatible t).2.choose_spec.choose_spec.2 k x

private def mixedEnvReg {r qTab mScr : ℕ} (u : Fin (4 * qTab + 1)) :
    Fin (r + (4 + ((4 * qTab + 1) + mScr))) :=
  ⟨r + 4 + u.val, by omega⟩

private def mixedScrReg {r qTab mScr n : ℕ} (hn : n ≤ mScr) (j : Fin n) :
    Fin (r + (4 + ((4 * qTab + 1) + mScr))) :=
  ⟨r + 4 + (4 * qTab + 1) + j.val, by omega⟩

private theorem mixedEnvReg_inj {r qTab mScr : ℕ} :
    Function.Injective (mixedEnvReg (r := r) (qTab := qTab) (mScr := mScr)) :=
  fun _ _ h => Fin.ext (by
    have hv := congrArg Fin.val h
    dsimp [mixedEnvReg] at hv
    omega)

private theorem mixedScrReg_inj {r qTab mScr n : ℕ} (hn : n ≤ mScr) :
    Function.Injective (mixedScrReg (r := r) (qTab := qTab) hn) :=
  fun _ _ h => Fin.ext (by
    have hv := congrArg Fin.val h
    dsimp [mixedScrReg] at hv
    omega)

private abbrev mixedArg0 {F : MixedOpFamily} {capC? capF? : Option ℕ}
    (i : Fin (F.qCompat + F.qFriendly)) :
    Fin ((F.toBasis .standard capC? capF?).Arity (.inr i)) :=
  ⟨0, Nat.zero_lt_two⟩

private abbrev mixedArg1 {F : MixedOpFamily} {capC? capF? : Option ℕ}
    (i : Fin (F.qCompat + F.qFriendly)) :
    Fin ((F.toBasis .standard capC? capF?).Arity (.inr i)) :=
  ⟨1, Nat.one_lt_two⟩

private def compileMixedOp {F : MixedOpFamily} {qTab nScr r : ℕ}
    {capC? capF? : Option ℕ} (mScr : ℕ) (hm : nScr ≤ mScr)
    (emitOp : ∀ {r' : ℕ}, (Fin (4 * qTab + 1) → Fin r') → Fin (F.qCompat + F.qFriendly) →
      Fin r' → Fin r' → Fin r' → (Fin nScr → Fin r') → Code .standard r') :
    Op (F.toBasis .standard capC? capF?) r →
      Code .standard (r + (4 + ((4 * qTab + 1) + mScr)))
  | .const d v => .op (.const (Fin.castAdd _ d) v)
  | .copy d s => .op (.copy (Fin.castAdd _ d) (Fin.castAdd _ s))
  | .load d a => .op (.load (Fin.castAdd _ d) (Fin.castAdd _ a))
  | .store a s => .op (.store (Fin.castAdd _ a) (Fin.castAdd _ s))
  | .alu (.inl f) d args =>
    .op (.alu f (Fin.castAdd _ d) fun i => Fin.castAdd _ (args i))
  | .alu (.inr i) d args =>
    .seq (emitOp mixedEnvReg i (Fin.castAdd _ (args (mixedArg0 i)))
        (Fin.castAdd _ (args (mixedArg1 i))) (Fin.castAdd _ d) (mixedScrReg hm))
      (clearRangeCode (r + 4 + (4 * qTab + 1)) nScr (by omega))

private theorem expand_compileMixedOp_capMixed {F : MixedOpFamily} {qTab nScr r Lc Lf : ℕ}
    (mScr : ℕ) (hm : nScr ≤ mScr)
    (emitOp : ∀ {r' : ℕ}, (Fin (4 * qTab + 1) → Fin r') → Fin (F.qCompat + F.qFriendly) →
      Fin r' → Fin r' → Fin r' → (Fin nScr → Fin r') → Code .standard r')
    (c : Code (F.toBasis .standard none none) r) :
    expandCode (compileMixedOp (capC? := some Lc) (capF? := some Lf) mScr hm emitOp)
        (Fin.castAdd (4 + ((4 * qTab + 1) + mScr))) (capMixed Lc Lf c) =
      expandCode (compileMixedOp (capC? := none) (capF? := none) mScr hm emitOp)
        (Fin.castAdd (4 + ((4 * qTab + 1) + mScr))) c := by
  induction c with
  | skip => rfl
  | op o =>
    cases o with
    | const _ _ | copy _ _ | load _ _ | store _ _ => rfl
    | alu f d args =>
      cases f with
      | inl g => rfl
      | inr i => rfl
  | rand _ _ => rfl
  | seq _ _ ih1 ih2 => exact congrArg₂ Code.seq ih1 ih2
  | branch _ _ _ ih1 ih2 => exact congrArg₂ (Code.branch _) ih1 ih2
  | loop _ _ ih => exact congrArg (Code.loop _) ih
  | loopUntil _ _ ih => exact congrArg (Code.loopUntil _) ih

private theorem compileMixed_not_readsWidth {F : MixedOpFamily} {qTab nScr r : ℕ}
    (mScr : ℕ) (hm : nScr ≤ mScr)
    (emitOp : ∀ {r' : ℕ}, (Fin (4 * qTab + 1) → Fin r') → Fin (F.qCompat + F.qFriendly) →
      Fin r' → Fin r' → Fin r' → (Fin nScr → Fin r') → Code .standard r')
    (hnw_emit : ∀ {r'} env i rk rx dst scr,
      ¬(emitOp (r' := r') env i rk rx dst scr).ReadsWidth)
    {c : Code (F.toBasis .standard none none) r} (hc : ¬c.ReadsWidth) :
    ¬(expandCode (compileMixedOp (capC? := none) (capF? := none) mScr hm emitOp)
        (Fin.castAdd (4 + ((4 * qTab + 1) + mScr))) c).ReadsWidth := by
  induction c with
  | skip | rand _ _ => exact id
  | op o =>
    cases o with
    | const _ _ | copy _ _ | load _ _ | store _ _ => exact id
    | alu f d args =>
      cases f with
      | inl val =>
        intro h
        apply hc
        change val = StandardOp.width at h
        exact h
      | inr _ =>
        intro h
        rcases h with h | h
        · exact hnw_emit _ _ _ _ _ _ h
        · exact clearRangeCode_not_readsWidth _ _ _ h
  | seq _ _ ih1 ih2 | branch _ _ _ ih1 ih2 =>
    intro h
    rcases h with h | h
    · exact ih1 (fun h' => hc (Or.inl h')) h
    · exact ih2 (fun h' => hc (Or.inr h')) h
  | loop _ _ ih | loopUntil _ _ ih => exact ih hc

private def mixedEmb {qTab r : ℕ} (B : BankSpec qTab) (mScr M Lc Lf w : ℕ)
    (tabMem : ℕ → ℕ) (x : Data r) : Data (r + (4 + ((4 * qTab + 1) + mScr))) where
  regs reg :=
    if h1 : reg.val < r then x.regs ⟨reg.val, h1⟩
    else if reg.val = r then Lc
    else if reg.val = r + 1 then Lf
    else if reg.val = r + 2 then M
    else if reg.val = r + 3 then w
    else if h2 : reg.val < r + 4 + (4 * qTab + 1) then
      (B.bank M w Lc Lf).env ⟨reg.val - (r + 4), by omega⟩
    else 0
  mem := memInsert M (B.extraWords Lc Lf) tabMem x.mem

private theorem mixedEmb_injective {qTab r : ℕ} (B : BankSpec qTab) (mScr M Lc Lf w : ℕ)
    (tabMem : ℕ → ℕ) :
    Function.Injective (mixedEmb (r := r) B mScr M Lc Lf w tabMem) := by
  intro x₁ x₂ h
  refine Data.ext (funext fun i => ?_) (memInsert_injective M (B.extraWords Lc Lf) tabMem ?_)
  · have hr := congrArg (fun d => d.regs (Fin.castAdd (4 + ((4 * qTab + 1) + mScr)) i)) h
    simpa only [mixedEmb, Fin.val_castAdd, i.isLt, ↓reduceDIte] using hr
  · exact congrArg Data.mem h

private theorem mixedEmb_regs_caller {qTab r : ℕ} (B : BankSpec qTab) (mScr M Lc Lf w : ℕ)
    (tabMem : ℕ → ℕ) (x : Data r) (i : Fin r) :
    (mixedEmb B mScr M Lc Lf w tabMem x).regs (Fin.castAdd _ i) = x.regs i := by
  simp only [mixedEmb, Fin.val_castAdd, i.isLt, ↓reduceDIte]

private theorem mixedEmb_regs_env {qTab r : ℕ} (B : BankSpec qTab) (mScr M Lc Lf w : ℕ)
    (tabMem : ℕ → ℕ) (x : Data r) (u : Fin (4 * qTab + 1)) :
    (mixedEmb (r := r) B mScr M Lc Lf w tabMem x).regs (mixedEnvReg u) =
      (B.bank M w Lc Lf).env u := by
  have h1 : ¬r + 4 + u.val < r := by omega
  have h2 : r + 4 + u.val ≠ r := by omega
  have h3 : r + 4 + u.val ≠ r + 1 := by omega
  have h4 : r + 4 + u.val ≠ r + 2 := by omega
  have h5 : r + 4 + u.val ≠ r + 3 := by omega
  have h6 : r + 4 + u.val < r + 4 + (4 * qTab + 1) := by omega
  simp only [mixedEmb, mixedEnvReg, h1, h2, h3, h4, h5, h6, ↓reduceDIte, ↓reduceIte,
    Nat.add_sub_cancel_left, Fin.eta]

private theorem mixedEmb_set {qTab r : ℕ} (B : BankSpec qTab) (mScr M Lc Lf w : ℕ)
    (tabMem : ℕ → ℕ) (x : Data r) (i : Fin r) (v : ℕ) :
    mixedEmb B mScr M Lc Lf w tabMem (x.set i v) =
      (mixedEmb B mScr M Lc Lf w tabMem x).set (Fin.castAdd _ i) v := by
  refine Data.ext (funext fun reg => ?_) rfl
  by_cases hreg : reg = Fin.castAdd (4 + ((4 * qTab + 1) + mScr)) i
  · subst hreg
    simp only [mixedEmb_regs_caller, Data.set_regs, Function.update_self]
  · rw [Data.set_regs, Function.update_of_ne hreg]
    by_cases h1 : reg.val < r
    · have hne : (⟨reg.val, h1⟩ : Fin r) ≠ i :=
        fun h => hreg (Fin.ext (show reg.val = i.val from congrArg Fin.val h))
      simp only [mixedEmb, h1, ↓reduceDIte, Data.set_regs, Function.update_of_ne hne]
    · simp only [mixedEmb, h1, ↓reduceDIte]

private theorem mixedEmb_cond {qTab r : ℕ} (B : BankSpec qTab) (mScr M Lc Lf w : ℕ)
    (tabMem : ℕ → ℕ) (t : Cond r) (x : Data r) :
    (t.rename (Fin.castAdd _)).Holds (mixedEmb B mScr M Lc Lf w tabMem x) ↔ t.Holds x := by
  cases t <;> simp only [Cond.rename, Cond.Holds, mixedEmb_regs_caller]

private theorem projMixed_mixedEmb {qTab r : ℕ} (B : BankSpec qTab) (mScr M Lc Lf w : ℕ)
    (tabMem : ℕ → ℕ) (x : Data r) :
    projMixed M (mixedEmb B mScr M Lc Lf w tabMem x) = clipData M x := by
  refine Data.ext (funext fun i => mixedEmb_regs_caller B mScr M Lc Lf w tabMem x i) ?_
  ext a
  by_cases ha : a < M
  · simp only [projMixed, clipData, mixedEmb, memInsert, ha, ↓reduceIte]
  · simp only [projMixed, clipData, ha, ↓reduceIte]

/-- Machine data invariant: every register/memory cell fits in `w` bits and memory above `M`
is zeroed. -/
@[expose] def MixedInv {r : ℕ} (M w : ℕ) (x : Data r) : Prop :=
  x.Bounded w ∧ ∀ a, M ≤ a → x.mem a = 0

private theorem clipData_inv_of_d {r rAux w M : ℕ} {x : Data r} {d : Data (r + (4 + rAux))}
    (hd_bd : d.Bounded w) (hd_x : ∀ i : Fin r, d.regs (Fin.castAdd (4 + rAux) i) = x.regs i)
    (hd_mlt : ∀ a < M, d.mem a = x.mem a) : MixedInv M w (clipData M x) :=
  ⟨⟨fun i => hd_x i ▸ hd_bd.1 _, fun a => by
      dsimp only [clipData]
      split_ifs with ha
      · exact hd_mlt a ha ▸ hd_bd.2 a
      · exact fits_zero w⟩, fun _ => clipData_mem_ge x⟩

private theorem mixedInv_set {M w r : ℕ} {x : Data r} (dst src : Fin r) {v : ℕ}
    (hx : MixedInv M w x) (hv : v ≤ x.regs src) : MixedInv M w (x.set dst v) := by
  obtain ⟨⟨hreg, hmem⟩, hzero⟩ := hx
  exact ⟨⟨fun i => by
      by_cases hi : i = dst
      · subst hi
        simp only [Data.set_regs, Function.update_self]
        exact hv.trans_lt (hreg src)
      · simp only [Data.set_regs, Function.update_of_ne hi, hreg i],
    hmem⟩, hzero⟩

private theorem memInsert_tabMem_rep {qTab : ℕ} {B : BankSpec qTab} {M w Lc Lf : ℕ}
    {tabMem mem : ℕ → ℕ} (hrep : (B.bank M w Lc Lf).Rep tabMem) :
    (B.bank M w Lc Lf).Rep (memInsert M (B.extraWords Lc Lf) tabMem mem) := by
  intro t k x hx
  have h1 := hrep t k x hx
  have ha1 : M ≤ M + B.tableOffset Lc Lf t + prefixIndex k x.val := by omega
  have ha2 : M + B.tableOffset Lc Lf t + prefixIndex k x.val < M + B.extraWords Lc Lf := by
    dsimp only [BankSpec.bank] at hx
    have hlt := prefixIndex_lt hx x.isLt
    have hoff := B.tableOffset_add_le Lc Lf t
    have hext := Nat.le_add_right (B.tableWords Lc Lf) (B.scrWords Lc Lf)
    dsimp [BankSpec.extraWords]
    omega
  simpa only [BankSpec.bank, StorageBackend.wordAligned_read,
    memInsert_tab tabMem mem ha1 ha2] using h1

private theorem mixedEmb_bounded {qTab r : ℕ} {B : BankSpec qTab} {mScr M Lc Lf w : ℕ}
    {tabMem : ℕ → ℕ} (hok : (B.bank M w Lc Lf).Ok w)
    (htab : ∀ a, M ≤ a → a < M + B.extraWords Lc Lf → Fits w (tabMem a))
    (hflc : Fits w Lc) (hflf : Fits w Lf) (hfm : Fits w M) (hfw : Fits w w)
    {x : Data r} (hx : x.Bounded w) :
    (mixedEmb B mScr M Lc Lf w tabMem x).Bounded w := by
  refine ⟨fun reg => ?_, fun a => ?_⟩
  · dsimp [mixedEmb]
    split_ifs with h1 h2 h3 h4 h5 h6
    · exact hx.1 ⟨reg.val, h1⟩
    · exact hflc
    · exact hflf
    · exact hfm
    · exact hfw
    · exact (B.bank M w Lc Lf).env_bounded hok _
    · exact fits_zero w
  · dsimp [mixedEmb, memInsert]
    split_ifs with ha1 ha2
    · exact hx.2 a
    · exact htab a (by omega) ha2
    · exact hx.2 (a - B.extraWords Lc Lf)

private theorem mixedScrReg_ne_castAdd {r qTab mScr n : ℕ} (hn : n ≤ mScr)
    (j : Fin n) (k : Fin r) : mixedScrReg (qTab := qTab) hn j ≠ Fin.castAdd _ k :=
  ne_of_apply_ne Fin.val (by
    dsimp only [mixedScrReg, Fin.val_castAdd]
    omega)

private theorem mixedScrReg_ne_env {r qTab mScr n : ℕ} (hn : n ≤ mScr)
    (j : Fin n) (u : Fin (4 * qTab + 1)) :
    mixedScrReg (r := r) hn j ≠ mixedEnvReg u :=
  ne_of_apply_ne Fin.val (by
    dsimp only [mixedScrReg, mixedEnvReg]
    omega)

private theorem mixedStep_alu_inr {F : MixedOpFamily} {ε : ℝ} {r w Lc Lf M : ℕ}
    (L : MixedLowering F StorageBackend.wordAligned ε)
    (mScr : ℕ) (hm : L.nScr ≤ mScr)
    (haw : max (L.aMax * Lf) L.w₀ ≤ w)
    (hok : ((mixedBankSpec L).bank M w Lc Lf).Ok w) (hflc : Fits w Lc) (hflf : Fits w Lf)
    (hfm : Fits w M) (hfw : Fits w w) {tabMem : ℕ → ℕ}
    (hrep : ((mixedBankSpec L).bank M w Lc Lf).Rep tabMem)
    (htab : ∀ a, M ≤ a → a < M + (mixedBankSpec L).extraWords Lc Lf → Fits w (tabMem a))
    (i : Fin (F.qCompat + F.qFriendly)) (d : Fin r)
    (args : Fin ((F.toBasis .standard (some Lc) (some Lf)).Arity (.inr i)) → Fin r)
    {x y : Data r} (hinv : MixedInv M w x)
    (ho : (Op.alu (.inr i) d args :
      Op (F.toBasis .standard (some Lc) (some Lf)) r).eval w x = some y) :
    ExecBounded w (M + (mixedBankSpec L).extraWords Lc Lf)
        (compileMixedOp (capC? := some Lc) (capF? := some Lf) mScr hm L.emitOp
          (.alu (.inr i) d args))
        (mixedEmb (mixedBankSpec L) mScr M Lc Lf w tabMem x)
        (mixedEmb (mixedBankSpec L) mScr M Lc Lf w tabMem y)
        (max 1 (L.K + L.nScr)) ∧ MixedInv M w y := by
  let B := mixedBankSpec L
  let emb := mixedEmb (r := r) B mScr M Lc Lf w tabMem
  have hle_tb : (B.bank M w Lc Lf).tableEnd ≤ M + B.extraWords Lc Lf := by
    dsimp [TableBank.tableEnd, BankSpec.bank, BankSpec.extraWords]
    omega
  change ((F.toBasis .standard (some Lc) (some Lf)).interp w (.inr i)
    (x.regs ∘ args) >>= Data.put w x d) = some y at ho
  rcases Option.bind_eq_some_iff.mp ho with ⟨v, hfv, hput⟩
  dsimp only [Data.put] at hput
  split_ifs at hput with hf
  obtain rfl : x.set d v = y := Option.some.inj hput
  have harg : ![((emb x).regs (Fin.castAdd _ (args (mixedArg0 i)))),
      ((emb x).regs (Fin.castAdd _ (args (mixedArg1 i))))] = x.regs ∘ args := by
    ext j
    fin_cases j
    · exact mixedEmb_regs_caller _ _ _ _ _ _ _ _ (args (mixedArg0 i))
    · exact mixedEmb_regs_caller _ _ _ _ _ _ _ _ (args (mixedArg1 i))
  obtain ⟨y1, hy1, hy1m, hy1d, hy1r⟩ := L.execBounded (B.bank M w Lc Lf) mixedEnvReg i
    (Fin.castAdd _ (args (mixedArg0 i))) (Fin.castAdd _ (args (mixedArg1 i)))
    (Fin.castAdd _ d) (mixedScrReg hm) (emb x) v rfl (funext fun t => (L.subCap_eq Lc Lf t).symm)
    hok (memInsert_tabMem_rep hrep) haw (mixedScrReg_inj hm)
    (fun j => ⟨mixedScrReg_ne_castAdd hm j _, mixedScrReg_ne_castAdd hm j _,
      mixedScrReg_ne_castAdd hm j _, mixedScrReg_ne_env hm j⟩)
    (mixedEmb_bounded hok htab hflc hflf hfm hfw hinv.1)
    (funext fun u => mixedEmb_regs_env B mScr M Lc Lf w tabMem x u) (harg ▸ hfv)
  obtain ⟨y2, hy2, hy2m, hy2p, hy2z⟩ :=
    clearRangeCode_execBounded (B := .standard) (w := w) (L := M + B.extraWords Lc Lf)
      (r + 4 + (4 * L.qTab + 1)) L.nScr (by omega) y1
  have hy2_eq : y2 = emb (x.set d v) := by
    dsimp only [emb]
    rw [mixedEmb_set]
    refine Data.ext (funext fun reg => ?_) (hy2m.trans hy1m)
    by_cases hscr_r :
        r + 4 + (4 * L.qTab + 1) ≤ reg.val ∧ reg.val < r + 4 + (4 * L.qTab + 1) + L.nScr
    · have hne : reg ≠ Fin.castAdd _ d :=
        ne_of_apply_ne Fin.val (by
          dsimp only [Fin.val_castAdd]
          omega)
      rw [Data.set_regs, Function.update_of_ne hne, hy2z reg hscr_r.1 hscr_r.2]
      simp only [mixedEmb, show ¬reg.val < r by omega, show reg.val ≠ r by omega,
        show reg.val ≠ r + 1 by omega, show reg.val ≠ r + 2 by omega,
        show reg.val ≠ r + 3 by omega, show ¬reg.val < r + 4 + (4 * L.qTab + 1) by omega,
        ↓reduceDIte, ↓reduceIte]
    · rw [hy2p reg (by omega)]
      by_cases hd_r : reg = Fin.castAdd _ d
      · subst hd_r
        simp only [Data.set_regs, Function.update_self, hy1d]
      · rw [Data.set_regs, Function.update_of_ne hd_r]
        exact hy1r reg hd_r (fun j => ne_of_apply_ne Fin.val (by
          dsimp only [mixedScrReg]
          omega))
  have hres := ((hy1.mono_bound hle_tb).seq hy2).mono (le_max_right 1 (L.K + L.nScr))
  rw [hy2_eq] at hres
  obtain ⟨⟨hreg, hmem⟩, hzero⟩ := hinv
  refine ⟨hres, ⟨⟨fun j => ?_, hmem⟩, hzero⟩⟩
  by_cases hj : j = d <;> simp only [Data.set_regs, hj, Function.update_apply, ↓reduceIte, hf, hreg]

private theorem mixedStep_store {qTab r w M Lc Lf : ℕ} (B : BankSpec qTab) (mScr : ℕ)
    {tabMem : ℕ → ℕ} {x y : Data r} (a s : Fin r) (ha : x.regs a < M) (hinv : MixedInv M w x)
    (hy : y = x.write (x.regs a) (x.regs s)) :
    ExecBounded (B := .standard) w (M + B.extraWords Lc Lf)
        (.op (.store (Fin.castAdd _ a) (Fin.castAdd _ s)))
        (mixedEmb B mScr M Lc Lf w tabMem x) (mixedEmb B mScr M Lc Lf w tabMem y) 1 ∧
      MixedInv M w y := by
  subst hy
  let emb := mixedEmb (r := r) B mScr M Lc Lf w tabMem
  have haddr : (emb x).regs (Fin.castAdd _ a) = x.regs a :=
    mixedEmb_regs_caller _ _ _ _ _ _ _ _ a
  have hval : (emb x).regs (Fin.castAdd _ s) = x.regs s :=
    mixedEmb_regs_caller _ _ _ _ _ _ _ _ s
  have hstep1 : ExecBounded (B := .standard) w (M + B.extraWords Lc Lf)
      (.op (.store (Fin.castAdd _ a) (Fin.castAdd _ s))) (emb x)
      ((emb x).write ((emb x).regs (Fin.castAdd _ a)) ((emb x).regs (Fin.castAdd _ s))) 1 :=
    .store (by
      rw [haddr]
      exact ha.trans_le (Nat.le_add_right _ _))
  have hweq : (emb x).write ((emb x).regs (Fin.castAdd _ a)) ((emb x).regs (Fin.castAdd _ s)) =
      emb (x.write (x.regs a) (x.regs s)) := by
    refine Data.ext rfl ?_
    rw [haddr, hval]
    have hupd :=
      memInsert_update_shiftAddr M (B.extraWords Lc Lf) tabMem x.mem (x.regs a) (x.regs s)
    rw [shiftAddr_lt ha] at hupd
    exact hupd
  rw [hweq] at hstep1
  obtain ⟨⟨hreg, hmem⟩, hzero⟩ := hinv
  refine ⟨hstep1, ⟨⟨hreg, fun b => ?_⟩, fun b hbM => ?_⟩⟩
  · by_cases hba : b = x.regs a
    · simp only [Data.write, hba, Function.update_self, hreg s]
    · simp only [Data.write, Function.update_of_ne hba, hmem b]
  · simp only [Data.write]
    rw [Function.update_of_ne (by omega : b ≠ x.regs a)]
    exact hzero b hbM

private theorem mixedStep_execBounded {F : MixedOpFamily} {ε : ℝ} {r w Lc Lf M : ℕ}
    (L : MixedLowering F StorageBackend.wordAligned ε) (mScr : ℕ) (hm : L.nScr ≤ mScr)
    (haw : max (L.aMax * Lf) L.w₀ ≤ w)
    (hok : ((mixedBankSpec L).bank M w Lc Lf).Ok w) (hflc : Fits w Lc) (hflf : Fits w Lf)
    (hfm : Fits w M) (hfw : Fits w w) {tabMem : ℕ → ℕ}
    (hrep : ((mixedBankSpec L).bank M w Lc Lf).Rep tabMem)
    (htab : ∀ a, M ≤ a → a < M + (mixedBankSpec L).extraWords Lc Lf → Fits w (tabMem a))
    (o : Op (F.toBasis .standard (some Lc) (some Lf)) r) {x y : Data r}
    (hb : o.BoundedAccess M x) (hinv : MixedInv M w x) (ho : o.eval w x = some y) :
    ExecBounded w (M + (mixedBankSpec L).extraWords Lc Lf)
        (compileMixedOp (capC? := some Lc) (capF? := some Lf) mScr hm L.emitOp o)
        (mixedEmb (mixedBankSpec L) mScr M Lc Lf w tabMem x)
        (mixedEmb (mixedBankSpec L) mScr M Lc Lf w tabMem y)
        (max 1 (L.K + L.nScr)) ∧ MixedInv M w y := by
  let B := mixedBankSpec L
  let emb := mixedEmb (r := r) B mScr M Lc Lf w tabMem
  obtain ⟨⟨hreg, hmem⟩, hzero⟩ := hinv
  cases o with
  | const d v =>
    obtain ⟨hf, rfl⟩ : Fits w v ∧ x.set d v = y := by
      simpa only [Op.eval, Data.put, Option.ite_none_right_eq_some, Option.some.injEq] using ho
    have hstep1 : ExecBounded (B := .standard) w (M + B.extraWords Lc Lf)
        (.op (.const (Fin.castAdd _ d) v)) (emb x) ((emb x).set (Fin.castAdd _ d) v) 1 := .const hf
    rw [← mixedEmb_set] at hstep1
    refine ⟨hstep1.mono (le_max_left 1 (L.K + L.nScr)), ⟨⟨fun i => by
      by_cases hi : i = d <;> simp only [Data.set_regs, hi, Function.update_apply, ↓reduceIte,
        hf, hreg], hmem⟩, hzero⟩⟩
  | copy d s =>
    obtain rfl : x.set d (x.regs s) = y := Option.some.inj ho
    have hstep1 : ExecBounded (B := .standard) w (M + B.extraWords Lc Lf)
        (.op (.copy (Fin.castAdd _ d) (Fin.castAdd _ s))) (emb x)
        ((emb x).set (Fin.castAdd _ d) ((emb x).regs (Fin.castAdd _ s))) 1 := .copy
    rw [mixedEmb_regs_caller, ← mixedEmb_set] at hstep1
    exact ⟨hstep1.mono (by omega), mixedInv_set d s ⟨⟨hreg, hmem⟩, hzero⟩ le_rfl⟩
  | load d a =>
    obtain rfl : x.set d (x.mem (x.regs a)) = y := Option.some.inj ho
    have ha : x.regs a < M := hb
    have haddr : (emb x).regs (Fin.castAdd _ a) = x.regs a := mixedEmb_regs_caller _ _ _ _ _ _ _ _ a
    have hme : (emb x).mem (x.regs a) = x.mem (x.regs a) := by
      simp only [emb, mixedEmb, memInsert, ha, ↓reduceIte]
    have hstep1 : ExecBounded (B := .standard) w (M + B.extraWords Lc Lf)
        (.op (.load (Fin.castAdd _ d) (Fin.castAdd _ a))) (emb x)
        ((emb x).set (Fin.castAdd _ d) ((emb x).mem ((emb x).regs (Fin.castAdd _ a)))) 1 :=
      .load (haddr ▸ ha.trans_le (Nat.le_add_right _ _))
    rw [haddr, hme, ← mixedEmb_set] at hstep1
    exact ⟨hstep1.mono (by omega), ⟨⟨fun i => by
      by_cases hi : i = d <;> simp only [Data.set_regs, hi, Function.update_apply, ↓reduceIte,
        hmem, hreg], hmem⟩, hzero⟩⟩
  | store a s =>
    exact (mixedStep_store B mScr a s hb ⟨⟨hreg, hmem⟩, hzero⟩ (Option.some.inj ho).symm).imp
      (fun h => h.mono (by omega)) id
  | alu f d args =>
    cases f with
    | inl f =>
      change (Basis.standard.interp w f (x.regs ∘ args) >>= Data.put w x d) = some y at ho
      rcases Option.bind_eq_some_iff.mp ho with ⟨v, hfv, hput⟩
      dsimp only [Data.put] at hput
      split_ifs at hput with hf
      obtain rfl : x.set d v = y := Option.some.inj hput
      have hstep1 : ExecBounded (B := .standard) w (M + B.extraWords Lc Lf)
          (.op (.alu f (Fin.castAdd _ d) fun i => Fin.castAdd _ (args i))) (emb x)
          ((emb x).set (Fin.castAdd _ d) v) 1 :=
        .alu (v := v) (Eq.trans (congrArg (Basis.standard.interp w f)
          (funext fun i => mixedEmb_regs_caller _ _ _ _ _ _ _ _ (args i))) hfv) hf
      rw [← mixedEmb_set] at hstep1
      exact ⟨hstep1.mono (by omega), ⟨⟨fun i => by
        by_cases hi : i = d <;> simp only [Data.set_regs, hi, Function.update_apply, ↓reduceIte,
          hf, hreg], hmem⟩, hzero⟩⟩
    | inr i =>
      exact mixedStep_alu_inr L mScr hm haw hok hflc hflf hfm hfw hrep htab i d args
        ⟨⟨hreg, hmem⟩, hzero⟩ ho

private theorem mixedPrefix_eq_emb_regs {qTab r : ℕ} (B : BankSpec qTab) (mScr : ℕ)
    (hm : B.buildScr ≤ mScr) {w M Lc Lf : ℕ} {x : Data r}
    {d y1 y2 : Data (r + (4 + ((4 * qTab + 1) + mScr)))}
    (hd_x : ∀ i : Fin r, d.regs (Fin.castAdd _ i) = x.regs i)
    (henv1 : y1.regs ∘ mixedEnvReg = (B.bank M w Lc Lf).env)
    (hm1 : y1.regs ⟨r + 2, by omega⟩ = M) (hlc1 : y1.regs ⟨r, by omega⟩ = Lc)
    (hlf1 : y1.regs ⟨r + 1, by omega⟩ = Lf) (hw1 : y1.regs ⟨r + 3, by omega⟩ = w)
    (hpres1 : ∀ reg, (∀ u, mixedEnvReg u ≠ reg) → (∀ j, mixedScrReg hm j ≠ reg) →
      y1.regs reg = d.regs reg)
    (hy2p : ∀ i, i.val < r + 4 + (4 * qTab + 1) ∨ r + 4 + (4 * qTab + 1) + mScr ≤ i.val →
      y2.regs i = y1.regs i)
    (hy2z : ∀ j, r + 4 + (4 * qTab + 1) ≤ j.val → j.val < r + 4 + (4 * qTab + 1) + mScr →
      y2.regs j = 0) :
    y2.regs = (mixedEmb B mScr M Lc Lf w y2.mem x).regs := by
  refine funext fun reg => ?_
  by_cases hscr : r + 4 + (4 * qTab + 1) ≤ reg.val ∧ reg.val < r + 4 + (4 * qTab + 1) + mScr
  · rw [hy2z reg hscr.1 hscr.2]
    simp only [mixedEmb, show ¬reg.val < r by omega, show reg.val ≠ r by omega,
      show reg.val ≠ r + 1 by omega, show reg.val ≠ r + 2 by omega,
      show reg.val ≠ r + 3 by omega, show ¬reg.val < r + 4 + (4 * qTab + 1) by omega,
      ↓reduceDIte, ↓reduceIte]
  · rw [hy2p reg (by omega)]
    by_cases h1 : reg.val < r
    · have heq := hpres1 reg
        (fun u => ne_of_apply_ne Fin.val (by
          dsimp only [mixedEnvReg]
          omega))
        (fun j => ne_of_apply_ne Fin.val (by
          dsimp only [mixedScrReg]
          omega))
      have hreg_x : d.regs reg = x.regs ⟨reg.val, h1⟩ :=
        (congrArg d.regs (Fin.ext rfl)).trans (hd_x ⟨reg.val, h1⟩)
      dsimp only [mixedEmb]
      split_ifs
      rw [heq, hreg_x]
    · by_cases hr0 : reg.val = r
      · rw [show reg = ⟨r, by omega⟩ from Fin.ext hr0, hlc1]
        dsimp only [mixedEmb]
        split_ifs <;> omega
      · by_cases hr1' : reg.val = r + 1
        · rw [show reg = ⟨r + 1, by omega⟩ from Fin.ext hr1', hlf1]
          dsimp only [mixedEmb]
          split_ifs <;> omega
        · by_cases hr2 : reg.val = r + 2
          · rw [show reg = ⟨r + 2, by omega⟩ from Fin.ext hr2, hm1]
            dsimp only [mixedEmb]
            split_ifs <;> omega
          · by_cases hr3 : reg.val = r + 3
            · rw [show reg = ⟨r + 3, by omega⟩ from Fin.ext hr3, hw1]
              dsimp only [mixedEmb]
              split_ifs <;> omega
            · have hlt : reg.val < r + 4 + (4 * qTab + 1) := by omega
              let u : Fin (4 * qTab + 1) := ⟨reg.val - (r + 4), by omega⟩
              have hu : reg = mixedEnvReg u := Fin.ext (by
                dsimp only [mixedEnvReg, u]
                omega)
              rw [hu]
              dsimp only [mixedEmb, mixedEnvReg]
              split_ifs <;> first
                | omega
                | simpa only [mixedEnvReg, Function.comp_apply, Nat.add_sub_cancel_left,
                    Fin.eta] using congrFun henv1 u

private theorem mixedPrefix_eq_emb_mem {qTab r : ℕ} (B : BankSpec qTab) (mScr : ℕ)
    {w M Lc Lf : ℕ} {x : Data r}
    {d y1 y2 : Data (r + (4 + ((4 * qTab + 1) + mScr)))}
    (hd_mlt : ∀ a < M, d.mem a = x.mem a) (hd_mge : ∀ a, M ≤ a → d.mem a = 0)
    (hx_mge : ∀ a, M ≤ a → x.mem a = 0)
    (hout1 : ∀ a, a < M ∨ M + B.extraWords Lc Lf ≤ a → y1.mem a = d.mem a)
    (hy2m : y2.mem = y1.mem) :
    y2.mem = (mixedEmb B mScr M Lc Lf w y2.mem x).mem := by
  ext a
  rw [hy2m]
  by_cases ha1 : a < M
  · simp only [mixedEmb, memInsert, ha1, ↓reduceIte, hout1 a (Or.inl ha1), hd_mlt a ha1]
  · by_cases ha2 : a < M + B.extraWords Lc Lf
    · simp only [mixedEmb, memInsert, ha1, ha2, ↓reduceIte]
    · have hle : M ≤ a := Nat.not_lt.mp ha1
      have hle2 : M + B.extraWords Lc Lf ≤ a := Nat.not_lt.mp ha2
      simp only [mixedEmb, memInsert, ha1, ha2, ↓reduceIte, hout1 a (Or.inr hle2), hd_mge a hle,
        hx_mge (a - B.extraWords Lc Lf) (by omega)]

private theorem mixedPrefix_execBounded {qTab r : ℕ} (B : BankSpec qTab) (mScr : ℕ)
    (hm : B.buildScr ≤ mScr) {w M Lc Lf : ℕ} (hw0 : B.w₀ ≤ w)
    (hfit : Fits w (M + B.extraWords Lc Lf))
    (hprog : ∀ t, (B.prog t).length ≤ 2 ^ w) {x : Data r}
    {d : Data (r + (4 + ((4 * qTab + 1) + mScr)))}
    (hd_bd : d.Bounded w) (hd_x : ∀ i : Fin r, d.regs (Fin.castAdd _ i) = x.regs i)
    (hd_lc : d.regs ⟨r, by omega⟩ = Lc) (hd_lf : d.regs ⟨r + 1, by omega⟩ = Lf)
    (hd_m : d.regs ⟨r + 2, by omega⟩ = M) (hd_w : d.regs ⟨r + 3, by omega⟩ = w)
    (hd_mlt : ∀ a < M, d.mem a = x.mem a) (hd_mge : ∀ a, M ≤ a → d.mem a = 0)
    (hx_mge : ∀ a, M ≤ a → x.mem a = 0) :
    ∃ y, ExecBounded w (M + B.extraWords Lc Lf)
        (.seq (buildBankCode B mixedEnvReg ⟨r + 2, by omega⟩ ⟨r, by omega⟩ ⟨r + 1, by omega⟩
            ⟨r + 3, by omega⟩ (mixedScrReg hm))
          (clearRangeCode (r + 4 + (4 * qTab + 1)) mScr (by omega)))
        d y (B.buildTime Lc Lf + mScr) ∧
      y = mixedEmb B mScr M Lc Lf w y.mem x ∧
      (B.bank M w Lc Lf).Rep y.mem ∧
      ∀ a, M ≤ a → a < M + B.extraWords Lc Lf → Fits w (y.mem a) := by
  obtain ⟨y1, hy1, henv1, hrep1, _, hout1, hm1, hlc1, hlf1, hw1, hpres1⟩ :=
    buildBankCode_execBounded B mixedEnvReg ⟨r + 2, by omega⟩ ⟨r, by omega⟩ ⟨r + 1, by omega⟩
      ⟨r + 3, by omega⟩ (mixedScrReg hm) hw0 hfit hprog mixedEnvReg_inj
      (mixedScrReg_inj hm)
      (fun u j => (mixedScrReg_ne_env hm j u).symm)
      (fun u =>
        ⟨ne_of_apply_ne Fin.val (by
            dsimp only [mixedEnvReg]
            omega),
        ne_of_apply_ne Fin.val (by
            dsimp only [mixedEnvReg]
            omega),
        ne_of_apply_ne Fin.val (by
            dsimp only [mixedEnvReg]
            omega),
        ne_of_apply_ne Fin.val (by
            dsimp only [mixedEnvReg]
            omega)⟩)
      (fun j =>
        ⟨ne_of_apply_ne Fin.val (by
            dsimp only [mixedScrReg]
            omega),
        ne_of_apply_ne Fin.val (by
            dsimp only [mixedScrReg]
            omega),
        ne_of_apply_ne Fin.val (by
            dsimp only [mixedScrReg]
            omega),
        ne_of_apply_ne Fin.val (by
            dsimp only [mixedScrReg]
            omega)⟩)
      hd_m hd_lc hd_lf hd_w (fun a ha1 _ => hd_mge a ((Nat.le_add_right _ _).trans ha1))
  obtain ⟨y2, hy2, hy2m, hy2p, hy2z⟩ :=
    clearRangeCode_execBounded (B := .standard) (w := w) (L := M + B.extraWords Lc Lf)
      (r + 4 + (4 * qTab + 1)) mScr (by omega) y1
  have hy1_bd : y1.Bounded w := hy1.bounded hd_bd
  refine ⟨y2, hy1.seq hy2, Data.ext (mixedPrefix_eq_emb_regs B mScr hm hd_x henv1 hm1 hlc1 hlf1
      hw1 hpres1 hy2p hy2z) (mixedPrefix_eq_emb_mem B mScr hd_mlt hd_mge hx_mge hout1 hy2m),
    hy2m ▸ hrep1, fun a _ _ => hy2m ▸ hy1_bd.2 a⟩


/-! ## §2. Core `n`-Free Reductions -/

private theorem sum_pow_sum_le {F : MixedOpFamily} {ε : ℝ}
    (L : MixedLowering F StorageBackend.wordAligned ε) {C : ℕ}
    (hsum : ∀ Lc Lf, ((∑ t : Fin L.qTab,
        2 ^ (L.subCap Lc Lf t + 1) * 2 ^ (L.cMax * (L.subCap Lc Lf t + 1)) : ℕ) : ℝ) ≤
      (C : ℝ) * ((2 : ℝ) ^ ((L.cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf))) (Lc Lf : ℕ) :
    let B := mixedBankSpec L
    let Ssum := ∑ t : Fin L.qTab, 2 ^ (B.cap Lc Lf t + 1) * 2 ^ (L.cMax * (B.cap Lc Lf t + 1))
    B.extraWords Lc Lf ≤ 2 * Ssum ∧
      (1 : ℝ) ≤ (2 : ℝ) ^ ((L.cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf) ∧
      (Ssum : ℝ) ≤ (C : ℝ) * ((2 : ℝ) ^ ((L.cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf)) := by
  intro B Ssum
  have htab : B.tableWords Lc Lf ≤ Ssum :=
    Finset.sum_le_sum fun t _ => Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have hscr : B.scrWords Lc Lf ≤ Ssum :=
    Finset.sup_le fun t _ => by
      have hle : 2 ^ (B.cMax * (B.cap Lc Lf t + 1)) ≤
          2 ^ (B.cap Lc Lf t + 1) * 2 ^ (L.cMax * (B.cap Lc Lf t + 1)) :=
        Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
      exact hle.trans (Finset.single_le_sum (f := fun s : Fin L.qTab =>
        2 ^ (B.cap Lc Lf s + 1) * 2 ^ (L.cMax * (B.cap Lc Lf s + 1))) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ t))
  have hext : B.extraWords Lc Lf ≤ 2 * Ssum := by
    dsimp [BankSpec.extraWords]
    omega
  have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ ((L.cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf) := by
    have ha : (1 : ℝ) ≤ (2 : ℝ) ^ ((L.cMax + 1) * Lc) := one_le_pow₀ (by norm_num)
    have hb : (0 : ℝ) ≤ (2 : ℝ) ^ (ε * Lf) := by positivity
    linarith
  have hS : (Ssum : ℝ) ≤ (C : ℝ) * ((2 : ℝ) ^ ((L.cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf)) := by
    have hcap_eq : (fun t => B.cap Lc Lf t) = L.subCap Lc Lf :=
      funext fun t => (L.subCap_eq Lc Lf t).symm
    simpa only [Ssum, hcap_eq] using hsum Lc Lf
  exact ⟨hext, h1le, hS⟩

private theorem sum_pow_bound_extra_build {F : MixedOpFamily} {ε : ℝ}
    (L : MixedLowering F StorageBackend.wordAligned ε) {C : ℕ}
    (hsum : ∀ Lc Lf, ((∑ t : Fin L.qTab,
        2 ^ (L.subCap Lc Lf t + 1) * 2 ^ (L.cMax * (L.subCap Lc Lf t + 1)) : ℕ) : ℝ) ≤
      (C : ℝ) * ((2 : ℝ) ^ ((L.cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf)))
    (mScr : ℕ) :
    let B := mixedBankSpec L
    let Ctot := 2 * C + B.buildCostConst * (C + 1) + mScr
    ∀ Lc Lf,
      ((B.extraWords Lc Lf : ℕ) : ℝ) ≤
        (Ctot : ℝ) * ((2 : ℝ) ^ ((L.cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf)) ∧
      ((B.buildTime Lc Lf + mScr : ℕ) : ℝ) ≤
        (Ctot : ℝ) * ((2 : ℝ) ^ ((L.cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf)) := by
  intro B Ctot Lc Lf
  obtain ⟨hext, h1le, hS⟩ := sum_pow_sum_le L hsum Lc Lf
  let Ssum := ∑ t : Fin L.qTab, 2 ^ (B.cap Lc Lf t + 1) * 2 ^ (L.cMax * (B.cap Lc Lf t + 1))
  constructor
  · calc ((B.extraWords Lc Lf : ℕ) : ℝ) ≤ 2 * (Ssum : ℝ) := by exact_mod_cast hext
      _ ≤ 2 * ((C : ℝ) * ((2 : ℝ) ^ ((L.cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf))) :=
          mul_le_mul_of_nonneg_left hS (by norm_num)
      _ ≤ (Ctot : ℝ) * ((2 : ℝ) ^ ((L.cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf)) := by
          rw [← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (by linarith [h1le])
          exact_mod_cast (by
            dsimp [Ctot]
            omega : 2 * C ≤ Ctot)
  · have hbt : B.buildTime Lc Lf + mScr = B.buildCostConst * Ssum + (B.buildCostConst + mScr) := by
      dsimp [BankSpec.buildTime, B, mixedBankSpec]
      exact Nat.add_assoc _ _ _
    calc ((B.buildTime Lc Lf + mScr : ℕ) : ℝ) =
          (B.buildCostConst : ℝ) * (Ssum : ℝ) + ((B.buildCostConst + mScr : ℕ) : ℝ) := by
          rw [hbt]
          push_cast
          ring
      _ ≤ (B.buildCostConst : ℝ) *
            ((C : ℝ) * ((2 : ℝ) ^ ((L.cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf))) +
            ((B.buildCostConst + mScr : ℕ) : ℝ) *
              ((2 : ℝ) ^ ((L.cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf)) := by
          gcongr
          simpa only [Nat.cast_add, mul_one] using mul_le_mul_of_nonneg_left h1le
            (by positivity : (0 : ℝ) ≤ B.buildCostConst + mScr)
      _ = ((B.buildCostConst * C + (B.buildCostConst + mScr) : ℕ) : ℝ) *
            ((2 : ℝ) ^ ((L.cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf)) := by
          push_cast
          ring
      _ ≤ (Ctot : ℝ) * ((2 : ℝ) ^ ((L.cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hdist : B.buildCostConst * (C + 1) = B.buildCostConst * C + B.buildCostConst := by
            ring
          exact_mod_cast (by
            dsimp [Ctot]
            omega : B.buildCostConst * C + (B.buildCostConst + mScr) ≤ Ctot)

private noncomputable def mixedWMin {F : MixedOpFamily} {S : StorageBackend} {ε : ℝ}
    (L : MixedLowering F S ε) : ℕ :=
  max (max (mixedBankSpec L).w₀ (L.cMax + 1))
    ((Finset.univ.sup fun t : Fin L.qTab => ((mixedBankSpec L).prog t).length) + 1)

private theorem elimMixed_prefix_bounds' {F : MixedOpFamily} {ε : ℝ}
    (L : MixedLowering F StorageBackend.wordAligned ε) {w Lc Lf M : ℕ}
    (haw : max (L.aMax * Lf) (mixedWMin L) ≤ w)
    (hfit : Fits w (M + (mixedBankSpec L).extraWords Lc Lf)) :
    (mixedBankSpec L).w₀ ≤ w ∧
      (∀ t, ((mixedBankSpec L).prog t).length ≤ 2 ^ w) ∧
      ((mixedBankSpec L).bank M w Lc Lf).Ok w ∧ Fits w w := by
  let B := mixedBankSpec L
  have hw0 : B.w₀ ≤ w :=
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans haw))
  have hcap_all : ∀ t, B.cMax * (B.cap Lc Lf t + 1) ≤ w := fun t => by
    have hpow : 2 ^ (B.cMax * (B.cap Lc Lf t + 1)) < 2 ^ w :=
      lt_of_le_of_lt ((Finset.le_sup (f := fun s => 2 ^ (B.cMax * (B.cap Lc Lf s + 1)))
        (Finset.mem_univ t)).trans (Nat.le_add_left _ _))
        (lt_of_le_of_lt (Nat.le_add_left _ _) hfit)
    exact ((Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp hpow).le
  have hprog_all : ∀ t, (B.prog t).length ≤ 2 ^ w := fun t => by
    have hlt : (B.prog t).length < w :=
      (Finset.le_sup (f := fun s : Fin L.qTab => (B.prog s).length) (Finset.mem_univ t)).trans_lt
        ((by omega : _ < (Finset.univ.sup fun s : Fin L.qTab => (B.prog s).length) + 1).trans_le
          ((le_max_right _ _).trans ((le_max_right _ _).trans haw)))
    exact (hlt.trans Nat.lt_two_pow_self).le
  have hfit_tb : Fits w (M + B.tableWords Lc Lf) :=
    (Nat.add_le_add_left (Nat.le_add_right _ _) M).trans_lt hfit
  exact ⟨hw0, hprog_all, B.bank_ok M w Lc Lf hfit_tb hcap_all, Nat.lt_two_pow_self⟩

private noncomputable def mixedCompiled {F : MixedOpFamily} {qTab nScr r : ℕ}
    (B : BankSpec qTab) (mScr : ℕ) (hmB : B.buildScr ≤ mScr) (hmS : nScr ≤ mScr)
    (emitOp : ∀ {r' : ℕ}, (Fin (4 * qTab + 1) → Fin r') → Fin (F.qCompat + F.qFriendly) →
      Fin r' → Fin r' → Fin r' → (Fin nScr → Fin r') → Code .standard r')
    (c : Code (F.toBasis .standard none none) r) :
    Code .standard (r + (4 + ((4 * qTab + 1) + mScr))) :=
  .seq (.seq (buildBankCode B mixedEnvReg ⟨r + 2, by omega⟩ ⟨r, by omega⟩ ⟨r + 1, by omega⟩
        ⟨r + 3, by omega⟩ (mixedScrReg hmB))
      (clearRangeCode (r + 4 + (4 * qTab + 1)) mScr (by omega)))
    (expandCode (compileMixedOp (capC? := none) (capF? := none) mScr hmS emitOp)
      (Fin.castAdd _) c)

private theorem mixedCompiled_not_readsWidth {F : MixedOpFamily} {qTab nScr r : ℕ}
    (B : BankSpec qTab) (mScr : ℕ) (hmB : B.buildScr ≤ mScr) (hmS : nScr ≤ mScr)
    (emitOp : ∀ {r' : ℕ}, (Fin (4 * qTab + 1) → Fin r') → Fin (F.qCompat + F.qFriendly) →
      Fin r' → Fin r' → Fin r' → (Fin nScr → Fin r') → Code .standard r')
    (hnw : ∀ {r'} env i rk rx dst scr,
      ¬(emitOp (r' := r') env i rk rx dst scr).ReadsWidth)
    {c : Code (F.toBasis .standard none none) r} (hc : ¬c.ReadsWidth) :
    ¬(mixedCompiled B mScr hmB hmS emitOp c).ReadsWidth := by
  intro h
  rcases h with (h | h) | h
  · exact buildBankCode_not_readsWidth B _ _ _ _ _ _ h
  · exact clearRangeCode_not_readsWidth _ _ _ h
  · exact compileMixed_not_readsWidth mScr hmS emitOp hnw hc h

private theorem elimMixed_run_core {F : MixedOpFamily} {ε : ℝ} {r : ℕ}
    (L : MixedLowering F StorageBackend.wordAligned ε)
    (mScr : ℕ) (hmB : (mixedBankSpec L).buildScr ≤ mScr) (hmS : L.nScr ≤ mScr)
    {w Lc Lf M T : ℕ} {c : Code (F.toBasis .standard none none) r} {x y : Data r}
    {d : Data (r + (4 + ((4 * L.qTab + 1) + mScr)))}
    (hw0 : (mixedBankSpec L).w₀ ≤ w) (haw_step : max (L.aMax * Lf) L.w₀ ≤ w)
    (hprog_all : ∀ t, ((mixedBankSpec L).prog t).length ≤ 2 ^ w)
    (hok : ((mixedBankSpec L).bank M w Lc Lf).Ok w) (hfw : Fits w w)
    (hfit : Fits w (M + (mixedBankSpec L).extraWords Lc Lf))
    (hd_bd : d.Bounded w)
    (hd_x : ∀ i : Fin r, d.regs (Fin.castAdd (4 + ((4 * L.qTab + 1) + mScr)) i) = x.regs i)
    (hd_lc : d.regs ⟨r, by omega⟩ = Lc) (hd_lf : d.regs ⟨r + 1, by omega⟩ = Lf)
    (hd_m : d.regs ⟨r + 2, by omega⟩ = M) (hd_w : d.regs ⟨r + 3, by omega⟩ = w)
    (hd_mlt : ∀ a < M, d.mem a = x.mem a) (hd_mge : ∀ a, M ≤ a → d.mem a = 0)
    (hex : ExecBounded w M (capMixed Lc Lf c) x y T) :
    ∃ y', ExecBounded w (M + (mixedBankSpec L).extraWords Lc Lf)
        (mixedCompiled (mixedBankSpec L) mScr hmB hmS L.emitOp c) d y'
        (max 1 (L.K + L.nScr) * T + ((mixedBankSpec L).buildTime Lc Lf + mScr)) ∧
      (∀ i : Fin r, y'.regs (Fin.castAdd (4 + ((4 * L.qTab + 1) + mScr)) i) = y.regs i) ∧
      (∀ a < M, y'.mem a = y.mem a) := by
  let B := mixedBankSpec L
  let x0 := clipData M x
  obtain ⟨y0, hy0, hy0_eq, hrep, htab⟩ :=
    mixedPrefix_execBounded B mScr hmB hw0 hfit hprog_all (x := x0) hd_bd hd_x
      hd_lc hd_lf hd_m hd_w (fun a ha => (hd_mlt a ha).trans (clipData_mem_lt x ha).symm)
      hd_mge (fun _ => clipData_mem_ge x)
  have hinv0 : MixedInv M w x0 := clipData_inv_of_d hd_bd hd_x hd_mlt
  obtain ⟨hy', _⟩ := expandCode_execBounded_inv (mixedEmb B mScr M Lc Lf w y0.mem)
    (MixedInv M w) (fun _ => True) (by omega) (mixedEmb_cond B mScr M Lc Lf w y0.mem)
    (fun o u v _ hb hi ho => mixedStep_execBounded L mScr hmS haw_step hok
      (hd_lc ▸ hd_bd.1 _) (hd_lf ▸ hd_bd.1 _) (hd_m ▸ hd_bd.1 _) hfw hrep htab o hb hi ho)
    (c := capMixed Lc Lf c) (Code.allOps_true _) hinv0 (execBounded_clipMem hex)
  rw [← hy0_eq, expand_compileMixedOp_capMixed] at hy'
  refine ⟨_, (hy0.seq hy').mono (by rw [Nat.add_comm]), fun i => ?_, fun a ha => ?_⟩
  · exact mixedEmb_regs_caller _ _ _ _ _ _ _ _ i
  · simp only [mixedEmb, memInsert, ha, ↓reduceIte, clipData]

/-- Deterministic `n`-free Four-Russians elimination parameterized by a `MixedLowering` witness,
shared by `elimMixed_execBounded` and width-1 corollaries. -/
theorem elimMixed_execBounded_of_lowering (F : MixedOpFamily) {r : ℕ}
    (c : Code (F.toBasis .standard none none) r) {ε : ℝ}
    (L : MixedLowering F StorageBackend.wordAligned ε) :
    ∃ (rAux wMin K' C : ℕ) (extra build : ℕ → ℕ → ℕ)
      (compiled : Code .standard (r + (4 + rAux))),
      (¬c.ReadsWidth → ¬compiled.ReadsWidth) ∧ L.cMax + 1 ≤ wMin ∧
      (∀ Lc Lf,
        ((extra Lc Lf : ℕ) : ℝ) ≤
          (C : ℝ) * ((2 : ℝ) ^ ((L.cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf)) ∧
        ((build Lc Lf : ℕ) : ℝ) ≤
          (C : ℝ) * ((2 : ℝ) ^ ((L.cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf))) ∧
      ∀ {w Lc Lf M T : ℕ} {x y : Data r} {d : Data (r + (4 + rAux))},
        max (L.aMax * Lf) wMin ≤ w → Fits w (M + extra Lc Lf) → d.Bounded w →
        (∀ i : Fin r, d.regs (Fin.castAdd (4 + rAux) i) = x.regs i) →
        d.regs ⟨r, by omega⟩ = Lc → d.regs ⟨r + 1, by omega⟩ = Lf →
        d.regs ⟨r + 2, by omega⟩ = M → d.regs ⟨r + 3, by omega⟩ = w →
        (∀ a < M, d.mem a = x.mem a) → (∀ a, M ≤ a → d.mem a = 0) →
        ExecBounded w M (capMixed Lc Lf c) x y T →
        ∃ y', ExecBounded w (M + extra Lc Lf) compiled d y' (K' * T + build Lc Lf) ∧
          (∀ i : Fin r, y'.regs (Fin.castAdd (4 + rAux) i) = y.regs i) ∧
          (∀ a < M, y'.mem a = y.mem a) := by
  let B := mixedBankSpec L
  let mScr := max B.buildScr L.nScr
  obtain ⟨C0, hsum⟩ := L.size_bound
  refine ⟨(4 * L.qTab + 1) + mScr, mixedWMin L, max 1 (L.K + L.nScr),
    2 * C0 + B.buildCostConst * (C0 + 1) + mScr, B.extraWords,
    fun Lc Lf => B.buildTime Lc Lf + mScr,
    mixedCompiled B mScr (le_max_left _ _) (le_max_right _ _) L.emitOp c,
    fun hc => mixedCompiled_not_readsWidth B mScr _ _ L.emitOp L.not_readsWidth hc,
    (le_max_right _ _).trans (le_max_left _ _),
    sum_pow_bound_extra_build L hsum mScr, ?_⟩
  intro w Lc Lf M T x y d haw hfit hd_bd hd_x hd_lc hd_lf hd_m hd_w hd_mlt hd_mge hex
  obtain ⟨hw0, hprog_all, hok, hfw⟩ := elimMixed_prefix_bounds' L haw hfit
  exact elimMixed_run_core L mScr (le_max_left _ _) (le_max_right _ _)
    hw0 (max_le ((le_max_left _ _).trans haw) hw0) hprog_all hok hfw
    hfit hd_bd hd_x hd_lc hd_lf hd_m hd_w hd_mlt hd_mge hex

/-- Core deterministic `n`-free Four-Russians elimination theorem in Layout B (`tabBase = M`). -/
theorem elimMixed_execBounded (F : MixedOpFamily) {r : ℕ}
    (c : Code (F.toBasis .standard none none) r) {ε : ℝ} (hε : 0 < ε) :
    ∃ (rAux aMax cMax wMin K C : ℕ) (extra build : ℕ → ℕ → ℕ)
      (compiled : Code .standard (r + (4 + rAux))),
      (¬c.ReadsWidth → ¬compiled.ReadsWidth) ∧ cMax + 1 ≤ wMin ∧
      (∀ Lc Lf,
        ((extra Lc Lf : ℕ) : ℝ) ≤ (C : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf)) ∧
        ((build Lc Lf : ℕ) : ℝ) ≤ (C : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf))) ∧
      ∀ {w Lc Lf M T : ℕ} {x y : Data r} {d : Data (r + (4 + rAux))},
        max (aMax * Lf) wMin ≤ w → Fits w (M + extra Lc Lf) → d.Bounded w →
        (∀ i : Fin r, d.regs (Fin.castAdd (4 + rAux) i) = x.regs i) →
        d.regs ⟨r, by omega⟩ = Lc → d.regs ⟨r + 1, by omega⟩ = Lf →
        d.regs ⟨r + 2, by omega⟩ = M → d.regs ⟨r + 3, by omega⟩ = w →
        (∀ a < M, d.mem a = x.mem a) → (∀ a, M ≤ a → d.mem a = 0) →
        ExecBounded w M (capMixed Lc Lf c) x y T →
        ∃ y', ExecBounded w (M + extra Lc Lf) compiled d y' (K * T + build Lc Lf) ∧
          (∀ i : Fin r, y'.regs (Fin.castAdd (4 + rAux) i) = y.regs i) ∧
          (∀ a < M, y'.mem a = y.mem a) := by
  obtain ⟨L⟩ := F.exists_lowering StorageBackend.wordAligned hε
  obtain ⟨rAux, wMin, K', C, extra, build, compiled, hnw', hwMin, hbd, hrun⟩ :=
    elimMixed_execBounded_of_lowering F c L
  exact ⟨rAux, L.aMax, L.cMax, wMin, K', C, extra, build, compiled, hnw', hwMin, hbd, hrun⟩

private theorem pmf_map_projMixed_eq_self {qTab r : ℕ} (B : BankSpec qTab)
    (mScr M Lc Lf w : ℕ) (tabMem : ℕ → ℕ) {μ : PMF (Data r)}
    (hzero : ∀ y ∈ μ.support, MixedInv M w y) :
    (μ.map (mixedEmb B mScr M Lc Lf w tabMem)).map (projMixed M) = μ := by
  classical
  rw [PMF.map_comp]
  ext a
  simp only [PMF.map_apply]
  have hproj_self : ∀ z ∈ μ.support, projMixed M (mixedEmb B mScr M Lc Lf w tabMem z) = z := by
    intro z hz
    refine Data.ext (funext fun i => mixedEmb_regs_caller B mScr M Lc Lf w tabMem z i) ?_
    ext b
    by_cases hb : b < M
    · simp only [projMixed, mixedEmb, memInsert, hb, ↓reduceIte]
    · simp only [projMixed, hb, ↓reduceIte, (hzero z hz).2 b (Nat.not_lt.mp hb)]
  refine (tsum_eq_single a fun z hz => ?_).trans ?_
  · by_cases hsz : z ∈ μ.support
    · simp only [Function.comp_apply, hproj_self z hsz, hz.symm, ↓reduceIte]
    · simp only [(PMF.apply_eq_zero_iff μ z).mpr hsz, ite_self]
  · by_cases hsa : a ∈ μ.support
    · simp only [Function.comp_apply, hproj_self a hsa, ↓reduceIte]
    · simp only [(PMF.apply_eq_zero_iff μ a).mpr hsa, ite_self]

private theorem elimMixed_rand_core {F : MixedOpFamily} {ε : ℝ} {r : ℕ}
    (L : MixedLowering F StorageBackend.wordAligned ε)
    (mScr : ℕ) (hmB : (mixedBankSpec L).buildScr ≤ mScr) (hmS : L.nScr ≤ mScr)
    {w Lc Lf M : ℕ} {c : Code (F.toBasis .standard none none) r} {x : Data r}
    {d : Data (r + (4 + ((4 * L.qTab + 1) + mScr)))} {m : ProbComp (Data r × ℕ)}
    (hw0 : (mixedBankSpec L).w₀ ≤ w) (haw_step : max (L.aMax * Lf) L.w₀ ≤ w)
    (hprog_all : ∀ t, ((mixedBankSpec L).prog t).length ≤ 2 ^ w)
    (hok : ((mixedBankSpec L).bank M w Lc Lf).Ok w) (hfw : Fits w w)
    (hfit : Fits w (M + (mixedBankSpec L).extraWords Lc Lf))
    (hd_bd : d.Bounded w)
    (hd_x : ∀ i : Fin r, d.regs (Fin.castAdd (4 + ((4 * L.qTab + 1) + mScr)) i) = x.regs i)
    (hd_lc : d.regs ⟨r, by omega⟩ = Lc) (hd_lf : d.regs ⟨r + 1, by omega⟩ = Lf)
    (hd_m : d.regs ⟨r + 2, by omega⟩ = M) (hd_w : d.regs ⟨r + 3, by omega⟩ = w)
    (hd_mlt : ∀ a < M, d.mem a = x.mem a) (hd_mge : ∀ a, M ≤ a → d.mem a = 0)
    (hm_run : ExecRandBounded w M (capMixed Lc Lf c) x m) :
    ∃ m', ExecRandBounded w (M + (mixedBankSpec L).extraWords Lc Lf)
        (mixedCompiled (mixedBankSpec L) mScr hmB hmS L.emitOp c) d m' ∧
      (m'.eval.map (fun z => projMixed M z.1)) = (m.eval.map fun z => clipData M z.1) ∧
      ProbComp.expect m' (fun z => (z.2 : ℝ≥0∞)) ≤
        ((max 1 (L.K + L.nScr) : ℕ) : ℝ≥0∞) * ProbComp.expect m (fun z => (z.2 : ℝ≥0∞)) +
          (((mixedBankSpec L).buildTime Lc Lf + mScr : ℕ) : ℝ≥0∞) := by
  let B := mixedBankSpec L
  obtain ⟨y0, ⟨n0, hn0, he0⟩, hy0_eq, hrep, htab⟩ :=
    mixedPrefix_execBounded B mScr hmB hw0 hfit hprog_all (x := clipData M x)
      hd_bd hd_x hd_lc hd_lf
      hd_m hd_w (fun a ha => (hd_mlt a ha).trans (clipData_mem_lt x ha).symm)
      hd_mge (fun _ => clipData_mem_ge x)
  have hinv0 : MixedInv M w (clipData M x) := clipData_inv_of_d hd_bd hd_x hd_mlt
  obtain ⟨m2, hm2, hev2, hexp2, _⟩ := expandCode_execRandBounded_inv
    (mixedEmb B mScr M Lc Lf w y0.mem) (MixedInv M w) (fun _ => True) (by omega)
    (mixedEmb_set B mScr M Lc Lf w y0.mem) (fun _ dst src _ hi hv => mixedInv_set dst src hi hv)
    (fun o u v _ hb hi ho => mixedStep_execBounded L mScr hmS haw_step hok
      (hd_lc ▸ hd_bd.1 _) (hd_lf ▸ hd_bd.1 _) (hd_m ▸ hd_bd.1 _) hfw hrep htab o hb hi ho)
    (c := capMixed Lc Lf c) (Code.allOps_true _) hinv0 (execRandBounded_clipMem hm_run)
  rw [← hy0_eq, expand_compileMixedOp_capMixed] at hm2
  let m' : ProbComp (Data (r + (4 + ((4 * L.qTab + 1) + mScr))) × ℕ) :=
    (fun v => (v.1, n0 + v.2)) <$> m2
  have hm' : ExecRandBounded w (M + B.extraWords Lc Lf)
      (mixedCompiled B mScr hmB hmS L.emitOp c) d m' := by
    simpa only [m', mixedCompiled, pure_bind, ← bind_pure_comp] using
      ExecRandBounded.seq (ExecRandBounded.of_execBoundedExact he0) (m₂ := fun _ => m2)
        fun z hz => by
          rw [← ProbComp.support_eval, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz
          subst hz
          exact hm2
  refine ⟨m', hm', ?_, ?_⟩
  · have hpmf : (m'.eval.map (fun z => projMixed M z.1)) =
        ((Prod.fst <$> m2).eval.map (projMixed M)) := by
      simp only [m', ProbComp.eval_map, PMF.map_comp, Function.comp_def]
    rw [hpmf, hev2]
    simp only [ProbComp.eval_map, PMF.map_comp, Function.comp_def, projMixed_mixedEmb]
    refine congrArg (PMF.map · m.eval) (funext fun z => Data.ext rfl (funext fun a => ?_))
    dsimp only [clipData]
    split_ifs <;> rfl
  · simp only [m', ProbComp.expect_map, Nat.cast_add, ProbComp.expect_add, ProbComp.expect_const]
    have hexp_clip : ProbComp.expect ((fun z : Data r × ℕ => (clipData M z.1, z.2)) <$> m)
        (fun z => (z.2 : ℝ≥0∞)) = ProbComp.expect m (fun z => (z.2 : ℝ≥0∞)) := by
      simp only [ProbComp.expect_map]
    rw [hexp_clip] at hexp2
    rw [add_comm]
    exact by simpa only [Nat.cast_add] using add_le_add hexp2 (Nat.cast_le.mpr hn0)

/-- Randomized `n`-free Four-Russians elimination theorem in Layout B (`tabBase = M`). -/
theorem elimMixed_execRandBounded (F : MixedOpFamily) {r : ℕ}
    (c : Code (F.toBasis .standard none none) r) {ε : ℝ} (hε : 0 < ε) :
    ∃ (rAux aMax cMax wMin K C : ℕ) (extra build : ℕ → ℕ → ℕ)
      (compiled : Code .standard (r + (4 + rAux))),
      (¬c.ReadsWidth → ¬compiled.ReadsWidth) ∧ cMax + 1 ≤ wMin ∧
      (∀ Lc Lf,
        ((extra Lc Lf : ℕ) : ℝ) ≤ (C : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf)) ∧
        ((build Lc Lf : ℕ) : ℝ) ≤ (C : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf))) ∧
      ∀ {w Lc Lf M : ℕ} {x : Data r} {d : Data (r + (4 + rAux))} {m : ProbComp (Data r × ℕ)},
        max (aMax * Lf) wMin ≤ w → Fits w (M + extra Lc Lf) → d.Bounded w →
        (∀ i : Fin r, d.regs (Fin.castAdd (4 + rAux) i) = x.regs i) →
        d.regs ⟨r, by omega⟩ = Lc → d.regs ⟨r + 1, by omega⟩ = Lf →
        d.regs ⟨r + 2, by omega⟩ = M → d.regs ⟨r + 3, by omega⟩ = w →
        (∀ a < M, d.mem a = x.mem a) → (∀ a, M ≤ a → d.mem a = 0) →
        ExecRandBounded w M (capMixed Lc Lf c) x m →
        ∃ m', ExecRandBounded w (M + extra Lc Lf) compiled d m' ∧
          (m'.eval.map (fun z => projMixed M z.1)) = (m.eval.map fun z => clipData M z.1) ∧
          ProbComp.expect m' (fun z => (z.2 : ℝ≥0∞)) ≤
            (K : ℝ≥0∞) * ProbComp.expect m (fun z => (z.2 : ℝ≥0∞)) + (build Lc Lf : ℝ≥0∞) := by
  obtain ⟨L⟩ := F.exists_lowering StorageBackend.wordAligned hε
  let B := mixedBankSpec L
  let mScr := max B.buildScr L.nScr
  obtain ⟨C0, hsum⟩ := L.size_bound
  refine ⟨(4 * L.qTab + 1) + mScr, L.aMax, L.cMax, mixedWMin L, max 1 (L.K + L.nScr),
    2 * C0 + B.buildCostConst * (C0 + 1) + mScr, B.extraWords,
    fun Lc Lf => B.buildTime Lc Lf + mScr,
    mixedCompiled B mScr (le_max_left _ _) (le_max_right _ _) L.emitOp c,
    fun hc => mixedCompiled_not_readsWidth B mScr _ _ L.emitOp L.not_readsWidth hc,
    (le_max_right _ _).trans (le_max_left _ _),
    sum_pow_bound_extra_build L hsum mScr, ?_⟩
  intro w Lc Lf M x d m haw hfit hd_bd hd_x hd_lc hd_lf hd_m hd_w hd_mlt hd_mge hm_run
  obtain ⟨hw0, hprog_all, hok, hfw⟩ := elimMixed_prefix_bounds' L haw hfit
  exact elimMixed_rand_core L mScr (le_max_left _ _) (le_max_right _ _)
    hw0 (max_le ((le_max_left _ _).trans haw) hw0) hprog_all hok hfw
    hfit hd_bd hd_x hd_lc hd_lf hd_m hd_w hd_mlt hd_mge hm_run

/-- Distributional `n`-free Four-Russians elimination parameterized by a `MixedLowering` witness,
shared by `elimMixed_execCodeDist` and width-1 distributional corollaries. -/
theorem elimMixed_execCodeDist_of_lowering (F : MixedOpFamily) {r : ℕ}
    (c : Code (F.toBasis .standard none none) r) {ε : ℝ}
    (L : MixedLowering F StorageBackend.wordAligned ε) :
    ∃ (rAux wMin K' C : ℕ) (extra build : ℕ → ℕ → ℕ)
      (compiled : Code .standard (r + (4 + rAux))),
      (¬c.ReadsWidth → ¬compiled.ReadsWidth) ∧ L.cMax + 1 ≤ wMin ∧
      (∀ Lc Lf,
        ((extra Lc Lf : ℕ) : ℝ) ≤
          (C : ℝ) * ((2 : ℝ) ^ ((L.cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf)) ∧
        ((build Lc Lf : ℕ) : ℝ) ≤
          (C : ℝ) * ((2 : ℝ) ^ ((L.cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf))) ∧
      ∀ (Inv : Data r → Prop) {w Lc Lf M : ℕ} {x : Data r} {d : Data (r + (4 + rAux))}
        {μ : PMF (Data r)} {T : ℝ≥0∞},
        max (L.aMax * Lf) wMin ≤ w → Fits w (M + extra Lc Lf) → d.Bounded w →
        (∀ i : Fin r, d.regs (Fin.castAdd (4 + rAux) i) = x.regs i) →
        d.regs ⟨r, by omega⟩ = Lc → d.regs ⟨r + 1, by omega⟩ = Lf →
        d.regs ⟨r + 2, by omega⟩ = M → d.regs ⟨r + 3, by omega⟩ = w →
        (∀ a < M, d.mem a = x.mem a) → (∀ a, M ≤ a → d.mem a = 0) →
        (∀ a, M ≤ a → x.mem a = 0) →
        Inv x →
        (∀ z dst src v, Inv z → v ≤ z.regs src → Inv (z.set dst v)) →
        (∀ o : Op (F.toBasis .standard (some Lc) (some Lf)) r,
          ∀ z y, Inv z → o.eval w z = some y → o.BoundedAccess M z ∧ Inv y) →
        ExecCodeDist w (capMixed Lc Lf c) x μ T →
        ∃ μ', ExecCodeDist w compiled d μ' ((K' : ℝ≥0∞) * T + (build Lc Lf : ℝ≥0∞)) ∧
          (μ'.map (projMixed M)) = μ ∧ ∀ y ∈ μ.support, MixedInv M w y := by
  let B := mixedBankSpec L
  let mScr := max B.buildScr L.nScr
  obtain ⟨C0, hsum⟩ := L.size_bound
  refine ⟨(4 * L.qTab + 1) + mScr, mixedWMin L, max 1 (L.K + L.nScr),
    2 * C0 + B.buildCostConst * (C0 + 1) + mScr, B.extraWords,
    fun Lc Lf => B.buildTime Lc Lf + mScr,
    mixedCompiled B mScr (le_max_left _ _) (le_max_right _ _) L.emitOp c,
    fun hc => mixedCompiled_not_readsWidth B mScr _ _ L.emitOp L.not_readsWidth hc,
    (le_max_right _ _).trans (le_max_left _ _),
    sum_pow_bound_extra_build L hsum mScr, ?_⟩
  intro Inv w Lc Lf M x d μ T haw hfit hd_bd hd_x hd_lc hd_lf hd_m hd_w
    hd_mlt hd_mge hx_mge hInv_x hInv_set hInv_op hdist
  obtain ⟨hw0, hprog_all, hok, hfw⟩ := elimMixed_prefix_bounds' L haw hfit
  have hclip : clipData M x = x := Data.ext rfl (funext fun a => by
    dsimp only [clipData]
    split_ifs with ha
    · rfl
    · exact (hx_mge a (Nat.not_lt.mp ha)).symm)
  obtain ⟨y0, ⟨n0, hn0, he0⟩, hy0_eq, hrep, htab⟩ :=
    mixedPrefix_execBounded B mScr (le_max_left _ _) hw0 hfit hprog_all
      hd_bd hd_x hd_lc hd_lf hd_m hd_w hd_mlt hd_mge hx_mge
  obtain ⟨hcd, hsup⟩ := expandCode_execCodeDist_inv
    (K := max 1 (L.K + L.nScr))
    (compileOp := compileMixedOp (capC? := some Lc) (capF? := some Lf)
      mScr (le_max_right _ _) L.emitOp)
    (mixedEmb B mScr M Lc Lf w y0.mem)
    (mixedEmb_injective B mScr M Lc Lf w y0.mem) (fun z => Inv z ∧ MixedInv M w z)
    (fun _ => True) (le_max_left 1 (L.K + L.nScr))
    (mixedEmb_set B mScr M Lc Lf w y0.mem)
    (fun z dst src _ hz hv => ⟨hInv_set z dst src _ hz.1 hv, mixedInv_set dst src hz.2 hv⟩)
    (fun o u v _ hu ho => by
      obtain ⟨hb, hi'⟩ := hInv_op o u v hu.1 ho
      obtain ⟨hy', hm'⟩ := mixedStep_execBounded L mScr (le_max_right _ _)
        (max_le ((le_max_left _ _).trans haw) hw0) hok (hd_lc ▸ hd_bd.1 _)
        (hd_lf ▸ hd_bd.1 _) (hd_m ▸ hd_bd.1 _) hfw hrep htab o hb hu.2 ho
      exact ⟨hy'.toExecWithin, hi', hm'⟩)
    (c := capMixed Lc Lf c) (Code.allOps_true _)
    ⟨hInv_x, hclip ▸ clipData_inv_of_d hd_bd hd_x hd_mlt⟩ hdist
  rw [← hy0_eq, expand_compileMixedOp_capMixed] at hcd
  have hpre : ExecCodeDist w _ d (PMF.pure y0) (B.buildTime Lc Lf + mScr : ℕ) :=
    (ExecCodeDist.of_execWithin (ExecBounded.toExecWithin ⟨n0, hn0, he0⟩)).mono
      (Nat.cast_le.mpr le_rfl)
  have hseq : ExecCodeDist w
      (mixedCompiled B mScr (le_max_left _ _) (le_max_right _ _) L.emitOp c) d
      (μ.map (mixedEmb B mScr M Lc Lf w y0.mem))
      (((max 1 (L.K + L.nScr) : ℕ) : ℝ≥0∞) * T + ((B.buildTime Lc Lf + mScr : ℕ) : ℝ≥0∞)) := by
    dsimp only [mixedCompiled]
    exact (hpre.seq
      (μ₂ := fun _ => μ.map (mixedEmb B mScr M Lc Lf w y0.mem))
      (T₂ := fun _ => ((max 1 (L.K + L.nScr) : ℕ) : ℝ≥0∞) * T)
      fun z hz => by
        rw [PMF.mem_support_pure_iff] at hz
        rcases hz with rfl
        exact hcd).congr_dist (PMF.pure_bind y0 _)
          (by simp only [PMF.pure_apply, ite_mul, one_mul, zero_mul, tsum_ite_eq, add_comm, le_rfl])
  exact ⟨μ.map (mixedEmb B mScr M Lc Lf w y0.mem), hseq,
    pmf_map_projMixed_eq_self B mScr M Lc Lf w y0.mem fun y hy => (hsup y hy).2,
    fun y hy => (hsup y hy).2⟩

/-- Distributional `n`-free Four-Russians elimination theorem (handles `loop_geometric`) in
Layout B (`tabBase = M`), under an invariant `Inv` guaranteeing `o.BoundedAccess M`. -/
theorem elimMixed_execCodeDist (F : MixedOpFamily) {r : ℕ}
    (c : Code (F.toBasis .standard none none) r) {ε : ℝ} (hε : 0 < ε) :
    ∃ (rAux aMax cMax wMin K C : ℕ) (extra build : ℕ → ℕ → ℕ)
      (compiled : Code .standard (r + (4 + rAux))),
      (¬c.ReadsWidth → ¬compiled.ReadsWidth) ∧ cMax + 1 ≤ wMin ∧
      (∀ Lc Lf,
        ((extra Lc Lf : ℕ) : ℝ) ≤ (C : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf)) ∧
        ((build Lc Lf : ℕ) : ℝ) ≤ (C : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf))) ∧
      ∀ (Inv : Data r → Prop) {w Lc Lf M : ℕ} {x : Data r} {d : Data (r + (4 + rAux))}
        {μ : PMF (Data r)} {T : ℝ≥0∞},
        max (aMax * Lf) wMin ≤ w → Fits w (M + extra Lc Lf) → d.Bounded w →
        (∀ i : Fin r, d.regs (Fin.castAdd (4 + rAux) i) = x.regs i) →
        d.regs ⟨r, by omega⟩ = Lc → d.regs ⟨r + 1, by omega⟩ = Lf →
        d.regs ⟨r + 2, by omega⟩ = M → d.regs ⟨r + 3, by omega⟩ = w →
        (∀ a < M, d.mem a = x.mem a) → (∀ a, M ≤ a → d.mem a = 0) →
        (∀ a, M ≤ a → x.mem a = 0) →
        Inv x →
        (∀ z dst src v, Inv z → v ≤ z.regs src → Inv (z.set dst v)) →
        (∀ o : Op (F.toBasis .standard (some Lc) (some Lf)) r,
          ∀ z y, Inv z → o.eval w z = some y → o.BoundedAccess M z ∧ Inv y) →
        ExecCodeDist w (capMixed Lc Lf c) x μ T →
        ∃ μ', ExecCodeDist w compiled d μ' ((K : ℝ≥0∞) * T + (build Lc Lf : ℝ≥0∞)) ∧
          (μ'.map (projMixed M)) = μ ∧ ∀ y ∈ μ.support, MixedInv M w y := by
  obtain ⟨L⟩ := F.exists_lowering StorageBackend.wordAligned hε
  obtain ⟨rAux, wMin, K', C, extra, build, compiled, hnw', hwMin, hbd, hrun⟩ :=
    elimMixed_execCodeDist_of_lowering F c L
  exact ⟨rAux, L.aMax, L.cMax, wMin, K', C, extra, build, compiled, hnw', hwMin, hbd, hrun⟩


/-! ## §3. Flat `Program`, Decision, Randomized-Flat, & `RealizesBounded` Endpoints -/

/-- Register embedding lifting `r + 4` parameter-setup registers into `r + (4 + rAux)`. -/
def liftParamsReg (r rAux : ℕ) (i : Fin (r + 4)) : Fin (r + (4 + rAux)) :=
  ⟨i.val, by omega⟩

private theorem liftParamsReg_inj (r rAux : ℕ) :
    Function.Injective (liftParamsReg r rAux) :=
  fun _ _ h => Fin.ext (congrArg (fun x : Fin (r + (4 + rAux)) => x.val) h)

private theorem paramsPrefix_execBounded {r rAux : ℕ}
    (paramsCode : Code .standard (r + 4)) {w : ℕ} {input : List ℕ}
    {y0 : Data (r + 4)} {Tp Lc Lf M : ℕ}
    (hfit : InputFits w input)
    (hp : ExecWithin w paramsCode (.init input) y0 Tp)
    (hp_mem : y0.mem = (Data.init input : Data (r + 4)).mem)
    (hp_regs : ∀ i : Fin r, y0.regs (Fin.castAdd 4 i) = 0)
    (hp_lc : y0.regs ⟨r, by omega⟩ = Lc) (hp_lf : y0.regs ⟨r + 1, by omega⟩ = Lf)
    (hp_m : y0.regs ⟨r + 2, by omega⟩ = M) :
    ∃ d : Data (r + (4 + rAux)),
      ExecWithin w (.seq (paramsCode.rename (liftParamsReg r rAux))
          (.op (.alu .width ⟨r + 3, by omega⟩ Fin.elim0)))
        (.init input) d (Tp + 1) ∧
      d.Bounded w ∧
      (∀ i : Fin r, d.regs (Fin.castAdd (4 + rAux) i) = 0) ∧
      d.regs ⟨r, by omega⟩ = Lc ∧ d.regs ⟨r + 1, by omega⟩ = Lf ∧
      d.regs ⟨r + 2, by omega⟩ = M ∧ d.regs ⟨r + 3, by omega⟩ = w ∧
      d.mem = (Data.init input : Data r).mem := by
  have hinj : Function.Injective (liftParamsReg r rAux) := liftParamsReg_inj r rAux
  have hcom : ((Data.init input : Data (r + (4 + rAux))).comap (liftParamsReg r rAux)) =
      (.init input : Data (r + 4)) := by
    refine Data.ext (funext fun _ => rfl) rfl
  have hp' : ExecWithin w (paramsCode.rename (liftParamsReg r rAux)) (.init input)
      (y0.extend (liftParamsReg r rAux) (.init input)) Tp := by
    simpa only [hcom] using hp.rename (f := liftParamsReg r rAux) hinj
  let d1 := y0.extend (liftParamsReg r rAux) (.init input)
  have hbd0 : (Data.init input : Data (r + (4 + rAux))).Bounded w := Data.Bounded.init hfit
  have hbd1 : d1.Bounded w := hp'.bounded hbd0
  have hw_step : ExecWithin (B := .standard) w (.op (.alu .width ⟨r + 3, by omega⟩ Fin.elim0))
      d1 (d1.set ⟨r + 3, by omega⟩ w) 1 := by
    refine ⟨1, le_rfl, .op ?_⟩
    simp only [Op.eval, StandardOp.eval, Bind.bind, Option.bind, Data.put, fits_iff,
      Nat.lt_two_pow_self, ↓reduceIte]
  let d := d1.set ⟨r + 3, by omega⟩ w
  have hex_lt : ∀ i : Fin (r + 4), i.val ≠ r + 3 →
      d.regs (liftParamsReg r rAux i) = y0.regs i := fun i hne => by
    have hne' : liftParamsReg r rAux i ≠ ⟨r + 3, by omega⟩ :=
      ne_of_apply_ne Fin.val (by
        dsimp only [liftParamsReg]
        omega)
    rw [Data.set_regs, Function.update_of_ne hne']
    exact hinj.extend_apply y0.regs (Data.init input : Data (r + (4 + rAux))).regs i
  refine ⟨d, hp'.seq hw_step, ⟨fun reg => by
      by_cases hr : reg = ⟨r + 3, by omega⟩
      · subst hr
        simp only [d, Data.set_regs, Function.update_self, fits_iff, Nat.lt_two_pow_self]
      · simp only [d, Data.set_regs, Function.update_of_ne hr, hbd1.1 reg], hbd1.2⟩,
    fun i => (hex_lt (Fin.castAdd 4 i) (by
      dsimp only [Fin.val_castAdd]
      omega)).trans (hp_regs i),
    (hex_lt ⟨r, by omega⟩ (show r ≠ r + 3 by omega)).trans hp_lc,
    (hex_lt ⟨r + 1, by omega⟩ (show r + 1 ≠ r + 3 by omega)).trans hp_lf,
    (hex_lt ⟨r + 2, by omega⟩ (show r + 2 ≠ r + 3 by omega)).trans hp_m,
    by simp only [d, Data.set_regs, Function.update_self], hp_mem⟩

/-- Variant of `paramsPrefix_execBounded` supplying memory agreement below `M` and zeroing above
`M` when `input.length + 1 ≤ M`. -/
theorem paramsPrefix_init_execBounded {r rAux : ℕ}
    (paramsCode : Code .standard (r + 4)) {w M Tp Lc Lf : ℕ} {input : List ℕ}
    {y0 : Data (r + 4)} (hfit : InputFits w input) (hlen : input.length + 1 ≤ M)
    (hp : ExecWithin w paramsCode (.init input) y0 Tp)
    (hp_mem : y0.mem = (Data.init input : Data (r + 4)).mem)
    (hp_regs : ∀ i : Fin r, y0.regs (Fin.castAdd 4 i) = 0)
    (hp_lc : y0.regs ⟨r, by omega⟩ = Lc) (hp_lf : y0.regs ⟨r + 1, by omega⟩ = Lf)
    (hp_m : y0.regs ⟨r + 2, by omega⟩ = M) :
    ∃ d : Data (r + (4 + rAux)),
      ExecWithin w (.seq (paramsCode.rename (liftParamsReg r rAux))
          (.op (.alu .width ⟨r + 3, by omega⟩ Fin.elim0)))
        (.init input) d (Tp + 1) ∧
      d.Bounded w ∧
      (∀ i : Fin r, d.regs (Fin.castAdd (4 + rAux) i) = 0) ∧
      d.regs ⟨r, by omega⟩ = Lc ∧ d.regs ⟨r + 1, by omega⟩ = Lf ∧
      d.regs ⟨r + 2, by omega⟩ = M ∧ d.regs ⟨r + 3, by omega⟩ = w ∧
      (∀ addr < M, d.mem addr = (Data.init input : Data r).mem addr) ∧
      (∀ addr, M ≤ addr → d.mem addr = 0) ∧
      (∀ addr, M ≤ addr → (Data.init input : Data r).mem addr = 0) := by
  obtain ⟨d, hd, hdbd, hdr, hdlc, hdlf, hdm, hdw, hdmem⟩ :=
    paramsPrefix_execBounded (rAux := rAux) paramsCode hfit hp hp_mem hp_regs hp_lc hp_lf hp_m
  have hge_init : ∀ addr, M ≤ addr → (Data.init input : Data r).mem addr = 0 := fun addr haddr => by
    rcases addr with _ | k
    · omega
    · have hnone : input[k]? = none := List.getElem?_eq_none (by omega)
      simp only [Data.init_mem_succ, List.getD_eq_getElem?_getD, hnone, Option.getD_none]
  exact ⟨d, hd, hdbd, hdr, hdlc, hdlf, hdm, hdw, fun addr _ => by rw [hdmem],
    fun addr ha => hdmem ▸ hge_init addr ha, hge_init⟩

/-- Compile a `MixedOpFamily` code paired with a parameter-setup gadget `paramsCode` (computing
`(Lc, Lf, M)` in registers `r, r + 1, r + 2` while preserving `Data.init`) into one fixed
`Program .standard`. -/
theorem elimMixed_computesInTime {α : Type*} (F : MixedOpFamily) {r : ℕ}
    (c : Code (F.toBasis .standard none none) r) (out : Fin r)
    (paramsCode : Code .standard (r + 4))
    {encode : ℕ → α → List ℕ} {allowed : α → ℕ → Prop} {f : α → ℕ}
    {Lc Lf M time Tp : α → ℕ → ℕ} {ε : ℝ} (hε : 0 < ε)
    (hspec : ∀ a w, allowed a w → InputFits w (encode w a) →
      (∃ y0, ExecWithin w paramsCode (.init (encode w a)) y0 (Tp a w) ∧
        y0.mem = (Data.init (encode w a) : Data (r + 4)).mem ∧
        (∀ i : Fin r, y0.regs (Fin.castAdd 4 i) = 0) ∧
        y0.regs ⟨r, by omega⟩ = Lc a w ∧ y0.regs ⟨r + 1, by omega⟩ = Lf a w ∧
        y0.regs ⟨r + 2, by omega⟩ = M a w) ∧
      ∃ y, ExecBounded w (M a w) (capMixed (Lc a w) (Lf a w) c)
          (.init (encode w a)) y (time a w) ∧ y.regs out = f a) :
    ∃ (rTot aMax cMax wMin K C : ℕ) (extra build : ℕ → ℕ → ℕ)
      (p : Program .standard rTot),
      cMax + 1 ≤ wMin ∧
      (∀ lc lf,
        ((extra lc lf : ℕ) : ℝ) ≤ (C : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * lc) + (2 : ℝ) ^ (ε * lf)) ∧
        ((build lc lf : ℕ) : ℝ) ≤ (C : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * lc) + (2 : ℝ) ^ (ε * lf))) ∧
      p.ComputesInTime encode (fun a w => Tp a w + K * time a w + build (Lc a w) (Lf a w) + 2)
        (fun a w => allowed a w ∧ max (aMax * Lf a w) wMin ≤ w ∧
          (encode w a).length + 1 ≤ M a w ∧ Fits w (M a w + extra (Lc a w) (Lf a w))) f := by
  obtain ⟨rAux, aMax, cMax, wMin, K, C, extra, build, compiled, _, hwMin, hbd, hrun⟩ :=
    elimMixed_execBounded F c hε
  let fullCode : Code .standard (r + (4 + rAux)) :=
    .seq (.seq (paramsCode.rename (liftParamsReg r rAux))
        (.op (.alu .width ⟨r + 3, by omega⟩ Fin.elim0)))
      compiled
  refine ⟨r + (4 + rAux), aMax, cMax, wMin, K, C, extra, build,
    fullCode.program (Fin.castAdd (4 + rAux) out), hwMin, hbd, ?_⟩
  refine Code.computesInTime_program fullCode (Fin.castAdd (4 + rAux) out)
    fun a w ⟨ha, haw, hlen, hfit⟩ hi => ?_
  obtain ⟨⟨y0, hp, hpm, hpr, hplc, hplf, hpmv⟩, ⟨y, hy, hyo⟩⟩ := hspec a w ha hi
  obtain ⟨d, hd, hdbd, hdr, hdlc, hdlf, hdm, hdw, hd_lt, hd_ge, _⟩ :=
    paramsPrefix_init_execBounded (rAux := rAux) paramsCode hi hlen hp hpm hpr hplc hplf hpmv
  obtain ⟨y', hy', hy'r, _⟩ := hrun haw hfit hdbd hdr hdlc hdlf hdm hdw hd_lt hd_ge hy
  refine ⟨y', (hd.seq hy'.toExecWithin).mono (by omega), ?_⟩
  rw [hy'r, hyo]

/-- Uniform fixed-program computability over `Basis.standard` via `elimMixed_computesInTime`. -/
theorem elimMixed_uniformComputableInTime {α : Type*} (F : MixedOpFamily) {r : ℕ}
    (c : Code (F.toBasis .standard none none) r) (out : Fin r)
    (paramsCode : Code .standard (r + 4))
    {encode : ℕ → α → List ℕ} {allowed : α → ℕ → Prop} {f : α → ℕ}
    {Lc Lf M time Tp : α → ℕ → ℕ} {ε : ℝ} (hε : 0 < ε)
    (hspec : ∀ a w, allowed a w → InputFits w (encode w a) →
      (∃ y0, ExecWithin w paramsCode (.init (encode w a)) y0 (Tp a w) ∧
        y0.mem = (Data.init (encode w a) : Data (r + 4)).mem ∧
        (∀ i : Fin r, y0.regs (Fin.castAdd 4 i) = 0) ∧
        y0.regs ⟨r, by omega⟩ = Lc a w ∧ y0.regs ⟨r + 1, by omega⟩ = Lf a w ∧
        y0.regs ⟨r + 2, by omega⟩ = M a w) ∧
      ∃ y, ExecBounded w (M a w) (capMixed (Lc a w) (Lf a w) c)
          (.init (encode w a)) y (time a w) ∧ y.regs out = f a) :
    ∃ (aMax cMax wMin K C : ℕ) (extra build : ℕ → ℕ → ℕ),
      cMax + 1 ≤ wMin ∧
      (∀ lc lf,
        ((extra lc lf : ℕ) : ℝ) ≤ (C : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * lc) + (2 : ℝ) ^ (ε * lf)) ∧
        ((build lc lf : ℕ) : ℝ) ≤ (C : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * lc) + (2 : ℝ) ^ (ε * lf))) ∧
      (InputAdmissible encode (fun a w => allowed a w ∧ max (aMax * Lf a w) wMin ≤ w ∧
          (encode w a).length + 1 ≤ M a w ∧ Fits w (M a w + extra (Lc a w) (Lf a w))) →
        UniformComputableInTime .standard f encode
          (fun a w => Tp a w + K * time a w + build (Lc a w) (Lf a w) + 2)
          (fun a w => allowed a w ∧ max (aMax * Lf a w) wMin ≤ w ∧
            (encode w a).length + 1 ≤ M a w ∧ Fits w (M a w + extra (Lc a w) (Lf a w)))) := by
  obtain ⟨rTot, aMax, cMax, wMin, K, C, extra, build, p, hwMin, hbd, hp⟩ :=
    elimMixed_computesInTime F c out paramsCode hε hspec
  exact ⟨aMax, cMax, wMin, K, C, extra, build, hwMin, hbd,
    fun hadmit => ⟨rTot, p, hp, hadmit⟩⟩

/-- Uniform decision procedure lowering onto `Basis.standard`. -/
theorem elimMixed_uniformDecidableInTime {α : Type*} (F : MixedOpFamily) {r : ℕ}
    (c : Code (F.toBasis .standard none none) r) (out : Fin r)
    (paramsCode : Code .standard (r + 4))
    {encode : ℕ → α → List ℕ} {A : Set α} {allowed : α → ℕ → Prop}
    {Lc Lf M time Tp : α → ℕ → ℕ} {ε : ℝ} (hε : 0 < ε)
    (hspec : ∀ a w, allowed a w → InputFits w (encode w a) →
      (∃ y0, ExecWithin w paramsCode (.init (encode w a)) y0 (Tp a w) ∧
        y0.mem = (Data.init (encode w a) : Data (r + 4)).mem ∧
        (∀ i : Fin r, y0.regs (Fin.castAdd 4 i) = 0) ∧
        y0.regs ⟨r, by omega⟩ = Lc a w ∧ y0.regs ⟨r + 1, by omega⟩ = Lf a w ∧
        y0.regs ⟨r + 2, by omega⟩ = M a w) ∧
      ∃ y, ExecBounded w (M a w) (capMixed (Lc a w) (Lf a w) c)
          (.init (encode w a)) y (time a w) ∧ y.regs out ≤ 1 ∧ (y.regs out = 1 ↔ a ∈ A)) :
    ∃ (aMax cMax wMin K C : ℕ) (extra build : ℕ → ℕ → ℕ),
      cMax + 1 ≤ wMin ∧
      (∀ lc lf,
        ((extra lc lf : ℕ) : ℝ) ≤ (C : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * lc) + (2 : ℝ) ^ (ε * lf)) ∧
        ((build lc lf : ℕ) : ℝ) ≤ (C : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * lc) + (2 : ℝ) ^ (ε * lf))) ∧
      (InputAdmissible encode (fun a w => allowed a w ∧ max (aMax * Lf a w) wMin ≤ w ∧
          (encode w a).length + 1 ≤ M a w ∧ Fits w (M a w + extra (Lc a w) (Lf a w))) →
        UniformDecidableInTime .standard A encode
          (fun a w => Tp a w + K * time a w + build (Lc a w) (Lf a w) + 2)
          (fun a w => allowed a w ∧ max (aMax * Lf a w) wMin ≤ w ∧
            (encode w a).length + 1 ≤ M a w ∧ Fits w (M a w + extra (Lc a w) (Lf a w)))) := by
  obtain ⟨rAux, aMax, cMax, wMin, K, C, extra, build, compiled, _, hwMin, hbd, hrun⟩ :=
    elimMixed_execBounded F c hε
  let fullCode : Code .standard (r + (4 + rAux)) :=
    .seq (.seq (paramsCode.rename (liftParamsReg r rAux))
        (.op (.alu .width ⟨r + 3, by omega⟩ Fin.elim0)))
      compiled
  refine ⟨aMax, cMax, wMin, K, C, extra, build, hwMin, hbd, fun hadmit => ?_⟩
  refine UniformDecidableInTime.of_code fullCode (Fin.castAdd (4 + rAux) out) hadmit ?_
  rintro a w ⟨ha, haw, hlen, hfit⟩ hi
  obtain ⟨⟨y0, hp, hpm, hpr, hplc, hplf, hpmv⟩, ⟨y, hy, hy1, hyiff⟩⟩ := hspec a w ha hi
  obtain ⟨d, hd, hdbd, hdr, hdlc, hdlf, hdm, hdw, hd_lt, hd_ge, _⟩ :=
    paramsPrefix_init_execBounded (rAux := rAux) paramsCode hi hlen hp hpm hpr hplc hplf hpmv
  obtain ⟨y', hy', hy'r, _⟩ := hrun haw hfit hdbd hdr hdlc hdlf hdm hdw hd_lt hd_ge hy
  exact ⟨y', (hd.seq hy'.toExecWithin).mono (by omega), hy'r out ▸ hy1, by
    rw [hy'r]
    exact hyiff⟩

/-- Randomized flat-program lowering via `ExecCodeDist.program_halts`, preserving expected time,
fault-freedom, almost-sure halting, and output probabilities. -/
theorem elimMixed_program_halts (F : MixedOpFamily) {r : ℕ}
    (c : Code (F.toBasis .standard none none) r) (out : Fin r)
    (paramsCode : Code .standard (r + 4)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (rAux aMax cMax wMin K C : ℕ) (extra build : ℕ → ℕ → ℕ)
      (prog : Program .standard (r + (4 + rAux))),
      cMax + 1 ≤ wMin ∧
      (∀ lc lf,
        ((extra lc lf : ℕ) : ℝ) ≤ (C : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * lc) + (2 : ℝ) ^ (ε * lf)) ∧
        ((build lc lf : ℕ) : ℝ) ≤ (C : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * lc) + (2 : ℝ) ^ (ε * lf))) ∧
      ∀ (Inv : Data r → Prop) {w Lc Lf M Tp : ℕ} {input : List ℕ} {y0 : Data (r + 4)}
        {μ : PMF (Data r)} {T : ℝ≥0∞},
        max (aMax * Lf) wMin ≤ w →
        input.length + 1 ≤ M → Fits w (M + extra Lc Lf) → InputFits w input →
        ExecWithin w paramsCode (.init input) y0 Tp →
        y0.mem = (Data.init input : Data (r + 4)).mem →
        (∀ i : Fin r, y0.regs (Fin.castAdd 4 i) = 0) →
        y0.regs ⟨r, by omega⟩ = Lc → y0.regs ⟨r + 1, by omega⟩ = Lf →
        y0.regs ⟨r + 2, by omega⟩ = M →
        Inv (.init input) →
        (∀ z dst src v, Inv z → v ≤ z.regs src → Inv (z.set dst v)) →
        (∀ o : Op (F.toBasis .standard (some Lc) (some Lf)) r,
          ∀ z y, Inv z → o.eval w z = some y → o.BoundedAccess M z ∧ Inv y) →
        ExecCodeDist w (capMixed Lc Lf c) (.init input) μ T →
        ∃ μ' : PMF (Data (r + (4 + rAux))),
          (μ'.map (projMixed M)) = μ ∧
          expectedTime w prog ⟨0, .init input⟩ ≤
            (Tp + 1 : ℝ≥0∞) + (K : ℝ≥0∞) * T + (build Lc Lf : ℝ≥0∞) + 1 ∧
          RandFaultFree w prog ⟨0, .init input⟩ ∧
          (T ≠ ⊤ → AlmostSurelyHalts w prog ⟨0, .init input⟩) ∧
          ∀ y, μ' y ≤ ⨆ T_hor : ℕ,
            evalRand w prog T_hor ⟨0, .init input⟩
              (.halted (y.regs (Fin.castAdd (4 + rAux) out)) y) := by
  obtain ⟨rAux, aMax, cMax, wMin, K, C, extra, build, compiled, _, hwMin, hbd, hdist⟩ :=
    elimMixed_execCodeDist F c hε
  let fullCode : Code .standard (r + (4 + rAux)) :=
    .seq (.seq (paramsCode.rename (liftParamsReg r rAux))
        (.op (.alu .width ⟨r + 3, by omega⟩ Fin.elim0)))
      compiled
  refine ⟨rAux, aMax, cMax, wMin, K, C, extra, build,
    fullCode.program (Fin.castAdd (4 + rAux) out), hwMin, hbd, ?_⟩
  intro Inv w Lc Lf M Tp input y0 μ T haw hlen hfit hif hp hpm hpr hplc hplf hpmv
    hInv0 hInv_s hInv_o hcd
  obtain ⟨d, hd, hdbd, hdr, hdlc, hdlf, hdm, hdw, hd_lt, hd_ge, hge_init⟩ :=
    paramsPrefix_init_execBounded (rAux := rAux) paramsCode hif hlen hp hpm hpr hplc hplf hpmv
  obtain ⟨μ', hμ', hpmf, _⟩ := hdist Inv haw hfit hdbd hdr hdlc hdlf
    hdm hdw hd_lt hd_ge hge_init hInv0 hInv_s hInv_o hcd
  have hfull : ExecCodeDist w fullCode (.init input) μ'
      ((Tp + 1 : ℕ) + ((K : ℝ≥0∞) * T + (build Lc Lf : ℝ≥0∞))) :=
    ((ExecCodeDist.of_execWithin hd).seq
      (μ₂ := fun _ => μ') (T₂ := fun _ => (K : ℝ≥0∞) * T + (build Lc Lf : ℝ≥0∞))
      fun z hz => by
        simp only [PMF.support_pure, Set.mem_singleton_iff] at hz
        subst hz
        exact hμ').congr_dist (PMF.pure_bind d _)
          (by simp only [PMF.pure_apply, ite_mul, one_mul, zero_mul, tsum_ite_eq, le_rfl])
  obtain ⟨htime, hff, hash, heval⟩ := hfull.program_halts (Fin.castAdd (4 + rAux) out)
  refine ⟨μ', hpmf, ?_, hff, fun hT => hash ?_, heval⟩
  · simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using htime
  · exact ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top _,
      ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hT,
        ENNReal.natCast_ne_top _⟩⟩

/-- Lower `RealizesBounded (F.toBasis .standard none none)` emitter certificates to
`Basis.standard` `ExecBounded w (M + extra Lc Lf)` preserving `memoryState`, `output`, and frame. -/
theorem elimMixed_realizesBounded {k l : ℕ} {δ α : Type}
    (F : MixedOpFamily) {p : δ → Memory.Prog α}
    {input : δ ↪ (Fin k → ℕ)} {output : α ↪ (Fin l → ℕ)}
    {safe : ℕ → δ → Memory.State → Prop} {work : δ → Memory.State → ℕ}
    (h : RealizesBounded (F.toBasis .standard none none) p input output safe work)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (n C rAux aMax cMax wMin K Cext : ℕ) (extra build : ℕ → ℕ → ℕ)
      (emit : ∀ {r : ℕ}, Fin r → (Fin k → Fin r) → (Fin (l + n + 1) → Fin r) →
        Code (F.toBasis .standard none none) r)
      (emit' : ∀ {r : ℕ}, Fin r → (Fin k → Fin r) → (Fin (l + n + 1) → Fin r) →
        Code .standard (r + (4 + rAux))),
      Realizes.SpecBounded (F.toBasis .standard none none) p input output safe work n C emit ∧
      cMax + 1 ≤ wMin ∧
      (∀ lc lf,
        ((extra lc lf : ℕ) : ℝ) ≤ (Cext : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * lc) + (2 : ℝ) ^ (ε * lf)) ∧
        ((build lc lf : ℕ) : ℝ) ≤ (Cext : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * lc) + (2 : ℝ) ^ (ε * lf))) ∧
      ∀ {r : ℕ} (frontier : Fin r) (src : Fin k → Fin r) (tmp : Fin (l + n + 1) → Fin r),
        Function.Injective tmp → (∀ i j, src i ≠ tmp j) →
        (∀ j, tmp j ≠ frontier) → (∀ i, src i ≠ frontier) →
        ¬(emit' frontier src tmp).ReadsWidth ∧
        ∀ {w Lc Lf M : ℕ} {a : δ} {x y : Data r} {d : Data (r + (4 + rAux))},
          max (aMax * Lf) wMin ≤ w → Fits w (M + extra Lc Lf) → d.Bounded w →
          (∀ i : Fin r, d.regs (Fin.castAdd (4 + rAux) i) = x.regs i) →
          d.regs ⟨r, by omega⟩ = Lc → d.regs ⟨r + 1, by omega⟩ = Lf →
          d.regs ⟨r + 2, by omega⟩ = M → d.regs ⟨r + 3, by omega⟩ = w →
          (∀ addr < M, d.mem addr = x.mem addr) → (∀ addr, M ≤ addr → d.mem addr = 0) →
          ExecBounded w M (capMixed Lc Lf (emit frontier src tmp)) x y
            (C * (memoryCost (p a) (memoryState frontier x) +
              work a (memoryState frontier x) + 1)) →
          (∀ i : Fin l, y.regs (tmp (Fin.castAdd (n + 1) i)) =
            output ((Memory.spec w).clientResult (memoryState frontier x) (p a)) i) →
          (∀ i, i ≠ frontier → (∀ j, tmp j ≠ i) → y.regs i = x.regs i) →
          ∃ y', ExecBounded w (M + extra Lc Lf) (emit' frontier src tmp) d y'
              (K * (C * (memoryCost (p a) (memoryState frontier x) +
                work a (memoryState frontier x) + 1)) + build Lc Lf) ∧
            (∀ addr < M, y'.mem addr = y.mem addr) ∧
            (∀ i : Fin l, y'.regs (Fin.castAdd (4 + rAux) (tmp (Fin.castAdd (n + 1) i))) =
              output ((Memory.spec w).clientResult (memoryState frontier x) (p a)) i) ∧
            (∀ i : Fin r, i ≠ frontier → (∀ j, tmp j ≠ i) →
              y'.regs (Fin.castAdd (4 + rAux) i) = x.regs i) ∧
            y'.regs (Fin.castAdd (4 + rAux) frontier) = y.regs frontier := by
  obtain ⟨n, C, emit, hspec⟩ := h
  obtain ⟨L⟩ := F.exists_lowering StorageBackend.wordAligned hε
  let B := mixedBankSpec L
  let mScr := max B.buildScr L.nScr
  let emit' : ∀ {r : ℕ}, Fin r → (Fin k → Fin r) → (Fin (l + n + 1) → Fin r) →
      Code .standard (r + (4 + ((4 * L.qTab + 1) + mScr))) :=
    fun {r} frontier src tmp =>
      mixedCompiled B mScr (le_max_left _ _) (le_max_right _ _) L.emitOp (emit frontier src tmp)
  obtain ⟨C0, hsum⟩ := L.size_bound
  refine ⟨n, C, (4 * L.qTab + 1) + mScr, L.aMax, L.cMax, mixedWMin L, max 1 (L.K + L.nScr),
    2 * C0 + B.buildCostConst * (C0 + 1) + mScr, B.extraWords,
    fun Lc Lf => B.buildTime Lc Lf + mScr, emit, emit', hspec,
    (le_max_right _ _).trans (le_max_left _ _),
    sum_pow_bound_extra_build L hsum mScr, ?_⟩
  intro r frontier src tmp hi hd hf hs
  have hnw_c : ¬(emit frontier src tmp).ReadsWidth := (hspec frontier src tmp hi hd hf hs).1
  refine ⟨fun h => mixedCompiled_not_readsWidth B mScr _ _ L.emitOp L.not_readsWidth hnw_c h, ?_⟩
  intro w Lc Lf M a x y d haw hfit hd_bd hdr hdlc hdlf hdm hdw hd_lt hd_ge
    hy_cap hy_out hy_fr
  obtain ⟨hw0, hprog_all, hok, hfw⟩ := elimMixed_prefix_bounds' L haw hfit
  obtain ⟨y', hy', hy'_r, hy'_m⟩ := elimMixed_run_core L mScr (le_max_left _ _) (le_max_right _ _)
    hw0 (max_le ((le_max_left _ _).trans haw) hw0) hprog_all hok hfw
    hfit hd_bd hdr hdlc hdlf hdm hdw hd_lt hd_ge hy_cap
  exact ⟨y', hy', hy'_m, fun i => (hy'_r _).trans (hy_out i),
    fun i hif hjf => (hy'_r i).trans (hy_fr i hif hjf), hy'_r frontier⟩


end Cslib.WordRAM.FourRussians
