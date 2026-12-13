/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.FourRussians.Defs
public import CslibFrontier.Computability.WordRAM.FourRussians.Table
public import CslibFrontier.Computability.WordRAM.FourRussians.Expand
public import CslibFrontier.Computability.WordRAM.FourRussians.Compile.Emitter
import Cslib.Foundations.Data.Fin.Tuple

/-!
# Unshifted Four-Russians Lowering (`compileCode`)

Lowers `extendBitOps`-extended Word RAM programs to `.standard` programs without memory
relocation, preserving write disjointness from the table region.

## Main definitions

* `Cslib.WordRAM.FourRussians.compileCode`: unshifted lowering compiler for `extendBitOps`.

## Main results

* `Cslib.WordRAM.FourRussians.lift_stdAlu_eval`: generic ALU lifting across register-preserving
  data embeddings.
* `Cslib.WordRAM.FourRussians.compileCode_traceExec`: write-disjoint unshifted compilation.
-/

public section

namespace Cslib.WordRAM.FourRussians

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure

/-! ## §3. Unshifted Lowering (`compileCode`) -/

/-- Single-instruction unshifted compilation for `extendBitOps`. -/
private def compileCustomOp {S : StorageBackend} (E : LookupEmitter S) (q : ℕ) {r : ℕ}
    {ops : Fin q → BitOp} {caps? : Fin q → Option ℕ} :
    Op (extendBitOps .standard ops caps?) r → Code .standard (r + (4 * q + 1 + E.nScr))
  | .const d v => .op (.const (Fin.castAdd _ d) v)
  | .copy d s => .op (.copy (Fin.castAdd _ d) (Fin.castAdd _ s))
  | .load d a => .op (.load (Fin.castAdd _ d) (Fin.castAdd _ a))
  | .store a s => .op (.store (Fin.castAdd _ a) (Fin.castAdd _ s))
  | .alu (Sum.inl f) d args => .op (.alu f (Fin.castAdd _ d) (Fin.castAdd _ ∘ args))
  | .alu (Sum.inr i) d args =>
    let lift := Fin.castAdd (4 * q + 1 + E.nScr)
    let lay (u : Fin 4) : Fin (r + (4 * q + 1 + E.nScr)) :=
      Fin.natAdd r (Fin.castAdd E.nScr (Fin.castAdd 1 ⟨4 * i.val + u.val, by
        have hi : i.val < q := i.isLt
        have hu : u.val < 4 := u.isLt
        omega⟩))
    let fr : Fin (r + (4 * q + 1 + E.nScr)) :=
      Fin.natAdd r (Fin.castAdd E.nScr (Fin.natAdd (4 * q) 0))
    let scr (j : Fin E.nScr) : Fin (r + (4 * q + 1 + E.nScr)) :=
      Fin.natAdd r (Fin.natAdd (4 * q + 1) j)
    let a0 := args ⟨0, by simp [extendBitOps]⟩
    let a1 := args ⟨1, by simp [extendBitOps]⟩
    .seq (E.emit lay fr (lift a0) (lift a1) (lift d) scr)
      (clearScratchCode r (4 * q + 1) E.nScr)

/-- Compile an `extendBitOps`-extended `Code` into `Code .standard` using an unshifted
`TableBank` (requires memory accesses / probes to avoid `bank.region`). -/
def compileCode {S : StorageBackend} (E : LookupEmitter S) (q : ℕ) {r : ℕ}
    {ops : Fin q → BitOp} {caps? : Fin q → Option ℕ}
    (c : Code (extendBitOps .standard ops caps?) r) :
    Code .standard (r + (4 * q + 1 + E.nScr)) :=
  expandCode (compileCustomOp E q) (Fin.castAdd (4 * q + 1 + E.nScr)) c

private theorem compileCustomOp_not_readsWidth {S : StorageBackend} (E : LookupEmitter S)
    (q : ℕ) {r : ℕ} {ops : Fin q → BitOp} {caps? : Fin q → Option ℕ}
    (o : Op (extendBitOps .standard ops caps?) r) (ho : ¬o.ReadsWidth) :
    ¬(compileCustomOp E q o).ReadsWidth := by
  cases o with
  | const | copy | load | store => exact id
  | alu f _ _ =>
    cases f with
    | inl g =>
      dsimp only [compileCustomOp, Code.ReadsWidth, Op.ReadsWidth, extendBitOps,
        Basis.ReadsWidth] at ho ⊢
      exact ho
    | inr i =>
      exact not_or.mpr ⟨E.not_readsWidth _ _ _ _ _ _, clearScratchCode_not_readsWidth _ _ _⟩

theorem compileCode_not_readsWidth {S : StorageBackend} (E : LookupEmitter S) (q : ℕ) {r : ℕ}
    {ops : Fin q → BitOp} {caps? : Fin q → Option ℕ}
    (c : Code (extendBitOps .standard ops caps?) r) (hc : ¬c.ReadsWidth) :
    ¬(compileCode E q c).ReadsWidth :=
  expandCode_not_readsWidth (compileCustomOp_not_readsWidth E q) hc

/-- Generic ALU evaluation lifts through a register-update-commuting data embedding
(used here and by downstream `Lowering`). -/
theorem lift_stdAlu_eval {B : Basis} {r r' w : ℕ} (lift : Fin r → Fin r') (emb : Data r → Data r')
    {g : B.Op} {d : Fin r} {args : Fin (B.Arity g) → Fin r} {x y : Data r}
    (hset : ∀ (i : Fin r) v, (emb x).set (lift i) v = emb (x.set i v))
    (ho : (Op.alu g d args : Op B r).eval w x = some y) :
    (Op.alu g (lift d) (lift ∘ args) : Op B r').eval w (emb x) = some (emb y) := by
  rcases Option.bind_eq_some_iff.mp ho with ⟨val, hv, hp⟩
  dsimp only [Data.put] at hp
  split_ifs at hp with hfit
  obtain rfl := Option.some.inj hp
  have hval : (emb x).regs ∘ (lift ∘ args) = x.regs ∘ args := funext fun a => by
    have h := congrArg (fun z => z.regs (lift (args a))) (hset (args a) (x.regs (args a))).symm
    have hself : x.set (args a) (x.regs (args a)) = x :=
      Data.ext (Function.update_eq_self (args a) x.regs) rfl
    simpa [hself] using h
  dsimp only [Op.eval, Bind.bind, Option.bind, Data.put]
  rw [hval, hv]
  simpa [hfit] using congrArg some (hset d val)

private theorem compileAluLookup_post_eq {r nPre nExtra nScr : ℕ}
    (env : Fin nPre → ℕ) (scr : Fin nScr → Fin (r + (nPre + nExtra)))
    (hscr_ge : ∀ j, r + nPre ≤ (scr j).val)
    {d : Fin r} {val : ℕ} {x : Data r} {tabMem : ℕ → ℕ} {z : Data (r + (nPre + nExtra))}
    (hzm : z.mem = tabMem)
    (hzd : z.regs (Fin.castAdd (nPre + nExtra) d) = val)
    (hzpres : ∀ reg, reg ≠ Fin.castAdd (nPre + nExtra) d → (∀ j, scr j ≠ reg) →
      z.regs reg = ({ embedData (Fin.append env (fun _ : Fin nExtra => 0)) x with
        mem := tabMem } : Data (r + (nPre + nExtra))).regs reg) :
    let scr' : Fin nExtra → ℕ := fun k => z.regs (Fin.natAdd r (Fin.natAdd nPre k))
    z = { embedData (Fin.append env scr') (x.set d val) with mem := tabMem } := by
  let lift : Fin r → Fin (r + (nPre + nExtra)) := Fin.castAdd (nPre + nExtra)
  have hscr_lt : ∀ j a, scr j ≠ lift a := fun j a h => by
    have := hscr_ge j
    have ha := a.isLt
    have hv := congrArg Fin.val h
    simp [lift] at hv
    omega
  have hscr_pre : ∀ j u, scr j ≠ Fin.natAdd r (Fin.castAdd nExtra u) := fun j u h => by
    have := hscr_ge j
    have hu := u.isLt
    have hv := congrArg Fin.val h
    simp at hv
    omega
  refine Data.ext (funext fun u => ?_) hzm
  refine Fin.addCases (fun a => ?_) (Fin.addCases (fun u => ?_) (fun k => ?_)) u
  · by_cases had : a = d
    · subst had
      simpa [embedData, Data.set, lift] using hzd
    · have hne1 : lift a ≠ lift d := (Fin.castAdd_injective _ _).ne had
      simpa [embedData, Data.set, had, lift] using hzpres (lift a) hne1 (fun j => hscr_lt j a)
  · have hne1 : Fin.natAdd r (Fin.castAdd nExtra u) ≠ lift d := (Fin.castAdd_ne_natAdd d _).symm
    simpa [embedData, Fin.append_right, Fin.append_left] using hzpres _ hne1 (fun j => hscr_pre j u)
  · dsimp only [embedData]
    rw [Fin.append_right, Fin.append_right]

/-- Bounded unshifted execution of a single custom `extendBitOps` ALU lookup with `bank`. -/
theorem compileAluLookup_execBounded {S : StorageBackend} (E : LookupEmitter S)
    {q r w nExtra nPre : ℕ} (bank : TableBank S q)
    {ops : Fin q → BitOp} {caps? : Fin q → Option ℕ}
    (hops : bank.ops = ops) (hcaps : ∀ i, ∃ cap, caps? i = some cap ∧ cap ≤ bank.caps i)
    (hok : bank.Ok w) (env : Fin nPre → ℕ) (henv_bd : ∀ u, Fits w (env u))
    (hpre : 4 * q + 1 ≤ nPre)
    (henv_lay : ∀ (i : Fin q) (j : Fin 4),
      env ⟨4 * i.val + j.val, by linarith [i.isLt, j.isLt]⟩ = tableLayoutWords (bank.layouts i) j)
    (henv_fr : env ⟨4 * q, by omega⟩ = bank.tableEnd)
    (hscr_le : E.nScr ≤ nExtra)
    {i : Fin q} {d : Fin r}
    {args : Fin ((extendBitOps .standard ops caps?).Arity (Sum.inr i)) → Fin r}
    {x y : Data r} {tabMem : ℕ → ℕ}
    (hrep : bank.Rep tabMem) (htab_bd : ∀ a, Fits w (tabMem a)) (hx : x.Bounded w)
    (he : Op.eval w (Op.alu (.inr i) d args :
      Op (extendBitOps .standard ops caps?) r) x = some y) :
    let lift : Fin r → Fin (r + (nPre + nExtra)) := Fin.castAdd (nPre + nExtra)
    let lay (u : Fin 4) : Fin (r + (nPre + nExtra)) :=
      Fin.natAdd r (Fin.castAdd nExtra ⟨4 * i.val + u.val, by linarith [i.isLt, u.isLt]⟩)
    let fr : Fin (r + (nPre + nExtra)) := Fin.natAdd r (Fin.castAdd nExtra ⟨4 * q, by omega⟩)
    let scr (j : Fin E.nScr) : Fin (r + (nPre + nExtra)) :=
      Fin.natAdd r (Fin.natAdd nPre ⟨j.val, lt_of_lt_of_le j.isLt hscr_le⟩)
    let a0 := args ⟨0, by simp [extendBitOps]⟩
    let a1 := args ⟨1, by simp [extendBitOps]⟩
    let x' : Data (r + (nPre + nExtra)) :=
      { embedData (Fin.append env (fun _ : Fin nExtra => 0)) x with mem := tabMem }
    let y' : Data (r + (nPre + nExtra)) :=
      { embedData (Fin.append env (fun _ : Fin nExtra => 0)) y with mem := tabMem }
    ExecBounded w bank.tableEnd (.seq (E.emit lay fr (lift a0) (lift a1) (lift d) scr)
      (clearScratchCode r nPre nExtra)) x' y' (E.cost + nExtra) := by
  intro lift lay fr scr a0 a1 x' y'
  dsimp only [Op.eval, extendBitOps, Basis.interp, Bind.bind, Option.bind] at he
  split_ifs at he with hcond
  dsimp only [Data.put] at he
  split_ifs at he
  obtain rfl := Option.some.inj he
  obtain ⟨cap, hcap_eq, hcap_le⟩ := hcaps i
  have hk_le : x.regs a0 ≤ bank.caps i := by
    have ha := hcond.1
    rw [hcap_eq] at ha
    exact (decide_eq_true_eq.mp ha).trans hcap_le
  have hdis : ∀ j, scr j ≠ fr ∧ scr j ≠ lift a0 ∧ scr j ≠ lift a1 ∧
      scr j ≠ lift d ∧ ∀ u, scr j ≠ lay u := fun j =>
    ⟨((Fin.natAdd_injective _ _).ne (Fin.castAdd_ne_natAdd _ _)).symm,
     (Fin.castAdd_ne_natAdd _ _).symm, (Fin.castAdd_ne_natAdd _ _).symm,
     (Fin.castAdd_ne_natAdd _ _).symm,
     fun _ => ((Fin.natAdd_injective _ _).ne (Fin.castAdd_ne_natAdd _ _)).symm⟩
  have hscr_inj : Function.Injective scr := fun a b h =>
    Fin.ext (by
      have hv := congrArg Fin.val h
      simp only [scr, Fin.val_natAdd] at hv
      omega)
  have hfr_eq : x'.regs fr = bank.tableEnd := by
    dsimp only [x', embedData, fr]
    rw [Fin.append_right, Fin.append_left]
    exact henv_fr
  have hextra_bd : ∀ j : Fin (nPre + nExtra), Fits w (Fin.append env (fun _ => 0) j) :=
    Fin.addCases (fun u => by simpa [Fin.append_left] using henv_bd u)
      (fun _ => by simp [Fin.append_right])
  have hx'_bd : x'.Bounded w := ⟨(embedData_bounded hextra_bd hx).1, htab_bd⟩
  obtain ⟨hw, hlok, hnum, hcapw⟩ := hok.2 i
  obtain ⟨z, hz, hzm, hzd, hzpres⟩ := E.execBounded lay fr (lift a0) (lift a1) (lift d)
    scr (bank.layouts i) (bank.caps i) (x.regs a0) ⟨x.regs a1, hcond.2⟩ x' hscr_inj
    hdis hx'_bd
    (funext fun u => by
      dsimp only [Function.comp_def, x', embedData, lay]
      rw [Fin.append_right, Fin.append_left]
      exact henv_lay i u)
    hw (hfr_eq ▸ hlok) hnum hcapw hk_le
      (by simp [x', lift])
      (by simp [x', lift])
  let val := ops i (x.regs a0) ⟨x.regs a1, hcond.2⟩
  have hval_eq : z.regs (lift d) = val := by
    rw [hzd]
    simpa [hops, x'] using hrep i (x.regs a0) ⟨x.regs a1, hcond.2⟩ hk_le
  have hz_eq := compileAluLookup_post_eq env scr
    (fun j => by
      simp only [scr, Fin.val_natAdd]
      omega)
    hzm hval_eq hzpres
  have hclr' : ExecBounded (B := .standard) w bank.tableEnd
      (clearScratchCode r nPre nExtra) z y' nExtra := by
    let scr' : Fin nExtra → ℕ := fun k => z.regs (Fin.natAdd r (Fin.natAdd nPre k))
    have hw_clr := clearScratchCode_execWithin (B := .standard) (w := w)
      { x.set d val with mem := tabMem } env scr'
    rw [hz_eq]
    exact ExecBounded.of_execWithin_regOnly (B := .standard) (L := bank.tableEnd)
      (clearScratchCode_isRegOnly (B := .standard) r nPre nExtra) hw_clr
  rw [hfr_eq] at hz
  exact hz.seq hclr'

/-- Evaluating a custom `extendBitOps` ALU instruction leaves word-RAM memory unchanged. -/
theorem customOp_eval_mem_eq {q r w : ℕ} {ops : Fin q → BitOp}
    {caps? : Fin q → Option ℕ} {i : Fin q} {d : Fin r}
    {args : Fin ((extendBitOps .standard ops caps?).Arity (.inr i)) → Fin r} {x y : Data r}
    (ho : (Op.alu (.inr i) d args : Op (extendBitOps .standard ops caps?) r).eval w x = some y) :
    y.mem = x.mem := by
  dsimp only [Op.eval, extendBitOps, Basis.interp, Bind.bind, Option.bind] at ho
  split_ifs at ho
  dsimp only [Data.put] at ho
  split_ifs at ho
  exact (congrArg Data.mem (Option.some.inj ho)).symm

private theorem compileCustomOp_execBounded {S : StorageBackend} (E : LookupEmitter S)
    {q r w : ℕ} (bank : TableBank S q) {ops : Fin q → BitOp} {caps? : Fin q → Option ℕ}
    (hops : bank.ops = ops) (hcaps : ∀ i, ∃ cap, caps? i = some cap ∧ cap ≤ bank.caps i)
    (hok : bank.Ok w) {o : Op (extendBitOps .standard ops caps?) r} {x y : Data r}
    (hrep : bank.Rep x.mem) (hx : x.Bounded w) (hro : IsRegOnlyOp o)
    (ho : o.eval w x = some y) :
    ∃ y', ExecBounded w bank.tableEnd (compileCustomOp E q o)
      (embedData (Fin.append bank.env (fun _ => 0)) x) y' (max 1 (E.cost + E.nScr)) ∧
      y' = embedData (Fin.append bank.env (fun _ => 0)) y := by
  let extra : Fin (4 * q + 1 + E.nScr) → ℕ := Fin.append bank.env (fun _ => 0)
  cases o with
  | const d v =>
    simp only [Op.eval_const, Data.put] at ho
    split_ifs at ho with hv
    obtain rfl := Option.some.inj ho
    exact ⟨_, (ExecBounded.const hv).mono (Nat.le_max_left 1 _), by simp [embedData_set]⟩
  | copy d s =>
    obtain rfl := Option.some.inj (by simpa [Op.eval] using ho)
    exact ⟨_, ExecBounded.copy.mono (Nat.le_max_left 1 _), by simp⟩
  | load _ _ | store _ _ => exact hro.elim
  | alu f d args =>
    cases f with
    | inl g =>
      have ho' := lift_stdAlu_eval (B := .standard) (Fin.castAdd (4 * q + 1 + E.nScr))
        (embedData extra) (fun i v => (embedData_set extra x i v).symm)
        (show (Op.alu g d args : Op .standard r).eval w x = some y from ho)
      exact ⟨_, (ExecBounded.op (L := bank.tableEnd)
        (Op.BoundedAccess.of_isRegOnly (by simp [IsRegOnlyOp])) ho').mono
        (Nat.le_max_left 1 _), rfl⟩
    | inr i =>
      have hym := customOp_eval_mem_eq ho
      have halu := compileAluLookup_execBounded E bank hops hcaps hok bank.env
        (bank.env_bounded hok) (le_refl _) (fun i' j => bank.env_layout i' j) bank.env_end
        (le_refl _) hrep hx.2 hx ho
      exact ⟨_, halu.mono (Nat.le_max_right 1 _), Data.ext rfl hym.symm⟩

theorem compileCode_traceExec {S : StorageBackend} (E : LookupEmitter S) {q r w : ℕ}
    (bank : TableBank S q) {ops : Fin q → BitOp} {caps? : Fin q → Option ℕ}
    (hops : bank.ops = ops) (hcaps : ∀ i, ∃ cap, caps? i = some cap ∧ cap ≤ bank.caps i)
    (hok : bank.Ok w) {c : Code (extendBitOps .standard ops caps?) r}
    {x y : Data r} {n : ℕ} {ts : List Probe}
    (hrep : bank.Rep x.mem) (hx : x.Bounded w) (ht : TraceExec w c x y n ts)
    (hdisj : ∀ a ∈ Probe.writes ts, a ∉ bank.region) :
    ExecWithin w (compileCode E q c) (embedData (Fin.append bank.env (fun _ => 0)) x)
      (embedData (Fin.append bank.env (fun _ => 0)) y) (max 1 (E.cost + E.nScr) * n) := by
  let Inv : List Probe → Data r → Prop :=
    fun us d => bank.Rep d.mem ∧ d.Bounded w ∧ ∀ a ∈ Probe.writes us, a ∉ bank.region
  refine expandCode_traceExec (embedData (Fin.append bank.env (fun _ => 0))) Inv
    (Nat.le_max_left 1 _) (fun t d => by rw [Cond.holds_rename, comap_embedData])
    (fun o x₀ y₀ us ho ⟨hrep₀, hx₀, hnw⟩ => ?_) ht ⟨hrep, hx, hdisj⟩
  have hdisj_o : ∀ a ∈ Probe.writes (o.probes x₀), a ∉ bank.region := fun a ha =>
    hnw a (by
      rw [Probe.writes_append]
      exact Finset.mem_union_left _ ha)
  have hrep₁ : bank.Rep y₀.mem := fun i k arg hk => by
    have hm := Op.eval_modifies ho
    rw [S.read_congr (hok.2 i).2.1.1 ((prefixIndex_lt hk arg.isLt).trans_eq (hok.2 i).2.2.1.symm)
      fun a ha => hm a fun hm' => hdisj_o a hm' (Set.mem_iUnion.mpr ⟨i, ha⟩)]
    exact hrep₀ i k arg hk
  have hnw₁ : ∀ a ∈ Probe.writes us, a ∉ bank.region := fun a ha =>
    hnw a (by
      rw [Probe.writes_append]
      exact Finset.mem_union_right _ ha)
  have hx₁ : y₀.Bounded w := (Exec.op ho).bounded hx₀
  cases o with
  | store a s =>
    obtain rfl := Option.some.inj (by simpa [Op.eval] using ho)
    exact ⟨ExecWithin.mono (by
        simpa [compileCustomOp, embedData, Data.write] using
          ExecWithin.store (B := .standard) (w := w)
            (x := embedData (Fin.append bank.env fun _ : Fin E.nScr => 0) x₀)
            (a := Fin.castAdd _ a) (s := Fin.castAdd _ s))
        (Nat.le_max_left 1 _),
      hrep₁, hx₁, hnw₁⟩
  | load d a =>
    obtain rfl := Option.some.inj (by simpa [Op.eval] using ho)
    let x' := embedData (Fin.append bank.env fun _ : Fin E.nScr => 0) x₀
    have hld : ExecWithin (B := .standard) w
        (Code.op (.load (Fin.castAdd _ d) (Fin.castAdd _ a)))
        x' (x'.set (Fin.castAdd _ d) (x₀.mem (x₀.regs a))) 1 := by
      simpa [x', show x'.mem = x₀.mem from rfl] using
        ExecWithin.load (B := .standard) (w := w) (x := x')
          (d := Fin.castAdd (4 * q + 1 + E.nScr) d)
          (a := Fin.castAdd (4 * q + 1 + E.nScr) a)
    exact ⟨(embedData_set _ x₀ d (x₀.mem (x₀.regs a))).symm ▸ hld.mono (Nat.le_max_left 1 _),
      hrep₁, hx₁, hnw₁⟩
  | const d v | copy d s | alu _ _ _ =>
    have hbo := compileCustomOp_execBounded E bank hops hcaps hok hrep₀ hx₀ (by simp [IsRegOnlyOp])
      ho
    obtain ⟨_, hy', rfl⟩ := hbo
    exact ⟨hy'.toExecWithin, hrep₁, hx₁, hnw₁⟩

end Cslib.WordRAM.FourRussians
