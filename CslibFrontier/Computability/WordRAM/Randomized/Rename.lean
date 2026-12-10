/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Randomized.Expected
public import CslibFrontier.Computability.WordRAM.Resizable.Randomized
import CslibFrontier.Computability.Program.Map
import CslibFrontier.Computability.WordRAM.Randomized.ExpectedCalls
import CslibFrontier.Tactic.SuppCases

/-!
# Register renaming and memory-tail helpers for randomized Word-RAM programs

Generic low-fan-out lemmas lifting structured and flat randomized Word-RAM execution along
injective register embeddings `f : Fin m → Fin n`, together with memory-tail preservation for
`Cslib.WordRAM.Resizable.ExecRandBounded`.

## Main results

* `Cslib.WordRAM.Code.rename_comp`: functoriality of `Code.rename` under function composition.
* `Cslib.WordRAM.runRand_program_le_renamed`: transports step-bounded halted expectations of
  `c.program out` into any flat program containing `(c.rename f).assemble pc`.
* `Cslib.WordRAM.execWithin_rename_evalRand_le`: threads a renamed deterministic `ExecWithin`
  segment into a lower bound on flat `evalRand` halted-event probability.
* `Cslib.WordRAM.evalRand_of_step`: single deterministic-step equality for `evalRand`.
* `Cslib.WordRAM.execRandBounded_mem_tail`: `ExecRandBounded w S` preserves memory at addresses
  `≥ S` throughout the support.
-/

public section

open scoped ENNReal

namespace Cslib.WordRAM

open Cslib.WordRAM.Resizable

/-- Composing two register renamings agrees with renaming by their composition. -/
theorem Code.rename_comp {B : Basis} {k₁ k₂ k₃ : ℕ} (g₁ : Fin k₁ → Fin k₂) (g₂ : Fin k₂ → Fin k₃)
    (c : Code B k₁) : (c.rename g₁).rename g₂ = c.rename (g₂ ∘ g₁) := by
  have hcd (cd : Cond k₁) : (cd.rename g₁).rename g₂ = cd.rename (g₂ ∘ g₁) := by
    cases cd <;> rfl
  induction c with
  | skip | rand _ _ => rfl
  | op o => cases o <;> rfl
  | seq _ _ ih₁ ih₂ => exact congrArg₂ Code.seq ih₁ ih₂
  | branch cd _ _ ih₁ ih₂ => exact congr (congrArg₂ Code.branch (hcd cd) ih₁) ih₂
  | loop cd _ ih => exact congrArg₂ Code.loop (hcd cd) ih
  | loopUntil cd _ ih => exact congrArg₂ Code.loopUntil (hcd cd) ih

private theorem Code.rename_id {B : Basis} {m : ℕ} (c : Code B m) : c.rename id = c := by
  have hop : GenericOp.rename (B := B) (id : Fin m → Fin m) = id := by
    funext go
    rcases go with o | ⟨d, s⟩
    · cases o <;> rfl
    · rfl
  have hcd : Cond.rename (id : Fin m → Fin m) = id := by
    funext cd
    cases cd <;> rfl
  rw [Code.rename, hop, hcd, Cslib.Program.Code.map_id]

private def shiftRenameInstr {B : Basis} {m n : ℕ} (pc : ℕ) (f : Fin m → Fin n) :
    Instr B m → Instr B n
  | .op o => .op (o.rename f)
  | .jump t => .jump (pc + t)
  | .branch c t => .branch (c.rename f) (pc + t)
  | .halt i => .halt (f i)
  | .rand d s => .rand (f d) (f s)

private def instrTargetsLe {B : Basis} {m : ℕ} (hi : ℕ) : Instr B m → Prop
  | .op _ | .rand _ _ => True
  | .jump t | .branch _ t => t ≤ hi
  | .halt _ => False

private theorem shiftRenameInstr_comp {B : Basis} {m n : ℕ} (pc off : ℕ) (f : Fin m → Fin n)
    (ins : Instr B m) :
    shiftRenameInstr pc f (shiftRenameInstr off id ins) = shiftRenameInstr (pc + off) f ins := by
  cases ins with
  | op o => cases o <;> rfl
  | jump t => simp [shiftRenameInstr, Nat.add_assoc]
  | branch c t => cases c <;> simp [shiftRenameInstr, Cond.rename, Nat.add_assoc]
  | halt i => rfl
  | rand d s => rfl

private theorem instrTargetsLe_shift {B : Basis} {m : ℕ} {off hi₁ hi₂ : ℕ}
    (h : off + hi₁ ≤ hi₂) {ins : Instr B m} (ht : instrTargetsLe hi₁ ins) :
    instrTargetsLe hi₂ (shiftRenameInstr off id ins) := by
  cases ins <;> simp only [shiftRenameInstr, instrTargetsLe] at ht ⊢ <;> omega

private theorem assemble_rename_relocate {B : Basis} {m : ℕ} (c : Code B m) :
    ∀ {n : ℕ} (f : Fin m → Fin n) (pc : ℕ),
      (c.rename f).assemble pc = (c.assemble 0).map (shiftRenameInstr pc f) ∧
        ∀ ins ∈ c.assemble 0, instrTargetsLe c.size ins := by
  have ha_seq : ∀ {k} (a b : Code B k) (p : ℕ),
      (a.seq b).assemble p = a.assemble p ++ b.assemble (p + a.size) := fun _ _ _ => rfl
  have ha_br : ∀ {k} (cd : Cond k) (a b : Code B k) (p : ℕ),
      (Code.branch cd a b).assemble p = Instr.branch cd (p + b.size + 2) ::
        (b.assemble (p + 1) ++ Instr.jump (p + b.size + a.size + 2) ::
          a.assemble (p + b.size + 2)) := fun _ _ _ _ => rfl
  have ha_lp : ∀ {k} (cd : Cond k) (b : Code B k) (p : ℕ),
      (Code.loop cd b).assemble p = Instr.branch cd (p + 2) :: Instr.jump (p + b.size + 3) ::
        (b.assemble (p + 2) ++ [Instr.jump p]) := fun _ _ _ => rfl
  have ha_lu : ∀ {k} (cd : Cond k) (b : Code B k) (p : ℕ),
      (Code.loopUntil cd b).assemble p = Instr.branch cd (p + b.size + 2) ::
        (b.assemble (p + 1) ++ [Instr.jump p]) := fun _ _ _ => rfl
  have hmc {k} (g : Fin m → Fin k) (p q : ℕ) (l : List (Instr B m)) :
      (l.map (shiftRenameInstr q id)).map (shiftRenameInstr p g) =
        l.map (shiftRenameInstr (p + q) g) := by
    rw [List.map_map]
    exact List.map_congr_left fun i _ => shiftRenameInstr_comp p q g i
  have hrel0 {d : Code B m} {q : ℕ}
      (h : (d.rename id).assemble q = (d.assemble 0).map (shiftRenameInstr q id)) :
      d.assemble q = (d.assemble 0).map (shiftRenameInstr q id) := by
    simpa [Code.rename_id] using h
  induction c with
  | skip =>
    intro n f pc
    simp [Code.rename, Code.assemble, Program.Code.assemble, Program.Code.map]
  | op _ | rand _ _ =>
    intro n f pc
    simp [Code.rename, Code.assemble, Program.Code.assemble, Program.Code.map,
      flatMachine, shiftRenameInstr, instrTargetsLe, GenericOp.rename]
  | seq c₁ c₂ ih₁ ih₂ =>
    intro n f pc
    have h20 := hrel0 (ih₂ id c₁.size).1
    refine ⟨?_, fun ins hins => ?_⟩
    · rw [show (c₁.seq c₂).rename f = (c₁.rename f).seq (c₂.rename f) from rfl, ha_seq, ha_seq,
        Nat.zero_add, Code.size_rename, (ih₁ f pc).1, (ih₂ f _).1, h20, List.map_append, hmc]
    · simp only [ha_seq, Nat.zero_add, h20, List.mem_append, List.mem_map] at hins
      rcases hins with h1 | ⟨_, h2, rfl⟩
      · have h := (ih₁ f 0).2 _ h1
        have hsz : c₁.size ≤ (c₁.seq c₂).size := by simp [Code.size]
        cases ins <;> simp only [instrTargetsLe] at h ⊢ <;> omega
      · exact instrTargetsLe_shift (by simp [Code.size]) ((ih₂ f 0).2 _ h2)
  | branch cd pos neg ihp ihn =>
    intro n f pc
    have hn0 := hrel0 (ihn id 1).1
    have hp0 := hrel0 (ihp id (neg.size + 2)).1
    refine ⟨?_, fun ins hins => ?_⟩
    · rw [show (Code.branch cd pos neg).rename f =
        Code.branch (cd.rename f) (pos.rename f) (neg.rename f) from rfl, ha_br, ha_br,
        Nat.zero_add, Code.size_rename, Code.size_rename, (ihn f _).1, (ihp f _).1, hn0, hp0,
        List.map_cons, List.map_append, List.map_cons, hmc, hmc]
      simp [shiftRenameInstr, Nat.add_assoc]
    · simp only [ha_br, Nat.zero_add, hn0, hp0, List.mem_cons, List.mem_append,
        List.mem_map] at hins
      rcases hins with rfl | ⟨_, h, rfl⟩ | rfl | ⟨_, h, rfl⟩ <;>
        first
        | exact instrTargetsLe_shift (by simp [Code.size]; omega) ((ihn f 0).2 _ h)
        | exact instrTargetsLe_shift (by simp [Code.size]; omega) ((ihp f 0).2 _ h)
        | simp [instrTargetsLe, Code.size]
  | loop cd body ih =>
    intro n f pc
    have hb0 := hrel0 (ih id 2).1
    refine ⟨?_, fun ins hins => ?_⟩
    · rw [show (Code.loop cd body).rename f = Code.loop (cd.rename f) (body.rename f) from rfl,
        ha_lp, ha_lp, Code.size_rename, (ih f _).1, hb0]
      simp [shiftRenameInstr, hmc, Nat.add_assoc]
    · simp only [ha_lp, hb0, Nat.zero_add, List.mem_cons, List.mem_append, List.mem_map,
        List.not_mem_nil, or_false] at hins
      rcases hins with rfl | rfl | ⟨_, h, rfl⟩ | rfl <;>
        first
        | exact instrTargetsLe_shift (by simp [Code.size]; omega) ((ih f 0).2 _ h)
        | simp [instrTargetsLe, Code.size]
  | loopUntil cd body ih =>
    intro n f pc
    have hb0 := hrel0 (ih id 1).1
    refine ⟨?_, fun ins hins => ?_⟩
    · rw [show (Code.loopUntil cd body).rename f =
        Code.loopUntil (cd.rename f) (body.rename f) from rfl, ha_lu, ha_lu,
        Code.size_rename, (ih f _).1, hb0]
      simp [shiftRenameInstr, hmc, Nat.add_assoc]
    · simp only [ha_lu, hb0, Nat.zero_add, List.mem_cons, List.mem_append, List.mem_map,
        List.not_mem_nil, or_false] at hins
      rcases hins with rfl | ⟨_, h, rfl⟩ | rfl <;>
        first
        | exact instrTargetsLe_shift (by simp [Code.size]; omega) ((ih f 0).2 _ h)
        | simp [instrTargetsLe, Code.size]

/-- Transport `(k + 1)`-step halted expectations of the standalone flat program `c.program out`
into any host program `p` containing `(c.rename f).assemble pc` for injective `f`. -/
theorem runRand_program_le_renamed {B : Basis} {m n w pc t_rem : ℕ} {f : Fin m → Fin n}
    (hf : f.Injective) {c : Code B m} (out : Fin m) {p : Program B n}
    (hp : p.Contains pc ((c.rename f).assemble pc)) (x : Data n)
    {E : Set (RandCfg n)} (hE : E ⊆ RandCfg.haltedSet n) :
    let hcfg : RandCfg m → ℝ≥0∞
      | .halted _ u => (evalRand w p t_rem ⟨pc + c.size, u.extend f x⟩).toOuterMeasure E
      | _ => 0
    ∀ k i u, i ≤ c.size →
      ProbComp.expect (runRand w (c.program out) (k + 1) (.running ⟨i, u⟩)) hcfg ≤
        (evalRand w p (k + t_rem) ⟨pc + i, u.extend f x⟩).toOuterMeasure E := by
  intro hcfg
  obtain ⟨hreloc, htgt⟩ := assemble_rename_relocate c f pc
  have hqhalt : (c.program out)[c.size]? = some (.halt out) := by simp [Code.program]
  let rec go : ∀ k i u, i ≤ c.size →
      ProbComp.expect (runRand w (c.program out) (k + 1) (.running ⟨i, u⟩)) hcfg ≤
        (evalRand w p (k + t_rem) ⟨pc + i, u.extend f x⟩).toOuterMeasure E
    | k, i, u, hi => by
      rcases eq_or_lt_of_le hi with rfl | hlt
      · rw [runRand_succ, stepRand_halt (p := c.program out) (s := ⟨c.size, u⟩) hqhalt, pure_bind,
          runRand_halted, ProbComp.expect_pure]
        exact evalRand_toOuterMeasure_mono w p _ hE (by omega)
      · have hqi : (c.program out)[i]? = (c.assemble 0)[i]? := by
          simp [Code.program, List.getElem?_append_left, hlt]
        obtain ⟨ins, hins⟩ : ∃ ins, (c.assemble 0)[i]? = some ins :=
          Option.ne_none_iff_exists'.mp (by simp [hlt])
        have ht := htgt ins (List.mem_of_getElem? hins)
        cases k with
        | zero =>
          rw [runRand_succ]
          cases ins with
          | halt _ => exact ht.elim
          | op o =>
            cases ho : o.eval w u <;>
              simp [stepRand_op_fault, stepRand_op, hqi.trans hins, ho, hcfg]
          | jump _ => simp [stepRand_jump (s := ⟨i, u⟩) (hqi.trans hins), hcfg]
          | branch _ _ => simp [stepRand_branch (s := ⟨i, u⟩) (hqi.trans hins), hcfg]
          | rand _ s =>
            by_cases hfit : Fits w (u.regs s)
            · rw [stepRand_rand_of_fits (s := ⟨i, u⟩) (hqi.trans hins) hfit, bind_assoc,
                ProbComp.expect_bind]
              simp [runRand_zero, hcfg]
            · simp [stepRand_rand_of_not_fits (s := ⟨i, u⟩) (hqi.trans hins) hfit, hcfg]
        | succ k =>
          have hpi : p[pc + i]? = some (shiftRenameInstr pc f ins) := by
            have hlen : i < ((c.rename f).assemble pc).length := by simp [hlt]
            simpa [hreloc, hins] using hp.getElem? hlen
          rw [runRand_succ, evalRand, show k + 1 + t_rem = (k + t_rem) + 1 from by omega,
            runRand_succ]
          cases ins with
          | halt _ => exact ht.elim
          | op o =>
            have ho' : (o.rename f).eval w (u.extend f x) =
                (o.eval w u).map (fun v => v.extend f x) := by
              rw [Op.eval_rename hf, Data.comap_extend hf]
              simp [Data.extend_extend hf]
            cases ho : o.eval w u with
            | none => simp [stepRand_op_fault (s := ⟨i, u⟩) (hqi.trans hins) ho, hcfg]
            | some v =>
              rw [stepRand_op (s := ⟨i, u⟩) (hqi.trans hins) ho, pure_bind,
                stepRand_op (s := ⟨pc + i, u.extend f x⟩) hpi (by rw [ho', ho]; rfl), pure_bind]
              simpa only [evalRand, Nat.add_assoc] using go k (i + 1) v hlt
          | jump t =>
            rw [stepRand_jump (s := ⟨i, u⟩) (hqi.trans hins), pure_bind,
              stepRand_jump (s := ⟨pc + i, u.extend f x⟩) hpi, pure_bind]
            exact go k t u ht
          | branch cd t =>
            have hiff : (cd.rename f).Holds (u.extend f x) ↔ cd.Holds u := by
              rw [Cond.holds_rename, Data.comap_extend hf]
            rw [stepRand_branch (s := ⟨i, u⟩) (hqi.trans hins), pure_bind,
              stepRand_branch (s := ⟨pc + i, u.extend f x⟩) hpi, pure_bind]
            by_cases hc : cd.Holds u
            · simp only [hc, hiff.mpr hc, ↓reduceIte]
              exact go k t u ht
            · simp only [hc, mt hiff.mp hc, ↓reduceIte]
              simpa only [evalRand, Nat.add_assoc] using go k (i + 1) u hlt
          | rand d s =>
            have hrs : (u.extend f x).regs (f s) = u.regs s := hf.extend_apply _ _ s
            by_cases hfit : Fits w (u.regs s)
            · rw [stepRand_rand_of_fits (s := ⟨i, u⟩) (hqi.trans hins) hfit,
                stepRand_rand_of_fits (s := ⟨pc + i, u.extend f x⟩) hpi (hrs ▸ hfit), hrs,
                bind_assoc, bind_assoc, ProbComp.expect_bind, ProbComp.eval_bind,
                PMF.toOuterMeasure_bind_apply]
              simp only [pure_bind]
              refine tsum_le_tsum fun j : Fin (u.regs s + 1) => ?_
              have hj := go k (i + 1) (u.set d j.val) hlt
              rw [Data.extend_set hf] at hj
              simpa only [evalRand, ProbComp.expect, Nat.add_assoc] using mul_le_mul_right hj _
            · simp [stepRand_rand_of_not_fits (s := ⟨i, u⟩) (hqi.trans hins) hfit, hcfg]
  exact go

/-- Prepend a renamed deterministic `ExecWithin` segment before `t_rem` steps of flat `evalRand`
for any absorbing halted event `E`. -/
theorem execWithin_rename_evalRand_le {B : Basis} {m n w T pc t_rem : ℕ}
    {f : Fin m → Fin n} (hf : f.Injective) {c : Code B m} {x y : Data m} {z : Data n}
    (h : ExecWithin w c x y T) (hxz : z.comap f = x) {p : Program B n}
    (hp : p.Contains pc ((c.rename f).assemble pc)) {E : Set (RandCfg n)}
    (hE : E ⊆ RandCfg.haltedSet n) :
    (evalRand w p t_rem ⟨pc + c.size, y.extend f z⟩).toOuterMeasure E ≤
      (evalRand w p (T + t_rem) ⟨pc, z⟩).toOuterMeasure E := by
  obtain ⟨k, hk, he⟩ := h
  have hr := ((hxz ▸ he).rename hf).execRand.runRand_assemble hp
    (T := k + t_rem) (fun u hu => by supp_cases hu; omega)
  refine le_trans ?_ (evalRand_toOuterMeasure_mono w p ⟨pc, z⟩ hE (Nat.add_le_add_right hk t_rem))
  change _ ≤ (runRand w p (k + t_rem) (.running ⟨pc, z⟩)).eval.toOuterMeasure E
  rw [hr]
  simp [evalRand, Code.size_rename]

/-- A single deterministic `stepRand` transition advances `evalRand` by one step. -/
theorem evalRand_of_step {B : Basis} {n w t : ℕ} {p : Program B n} {s s' : State n}
    (hs : stepRand w p (.running s) = pure (.running s')) :
    evalRand w p (t + 1) s = evalRand w p t s' := by
  simp [evalRand, runRand_succ, hs]

/-- `ExecRandBounded w S` never writes to memory addresses `a ≥ S`. -/
theorem execRandBounded_mem_tail {B : Basis} {r w S : ℕ} {c : Code B r} {src : Data r}
    {m : ProbComp (Data r × ℕ)} (h : ExecRandBounded w S c src m) :
    ∀ z ∈ m.support, ∀ a, S ≤ a → z.1.mem a = src.mem a := by
  induction h with
  | skip | loop_exit _ | loopUntil_exit _ =>
    intro z hz a _
    supp_cases hz
    rfl
  | @op o x₀ y₀ hb ho =>
    intro z hz a ha
    supp_cases hz
    exact (ExecBoundedExact.op hb ho).mem_eq_of_ge ha
  | rand _ =>
    intro z hz a _
    supp_cases hz
    rfl
  | seq _ _ ih₁ ih₂ | loop_iter _ _ _ ih₁ ih₂ | loopUntil_iter _ _ _ ih₁ ih₂ =>
    intro z hz a ha
    supp_cases hz with ⟨z₁, hz₁, z₂, hz₂, rfl⟩
    exact (ih₂ z₁ hz₁ z₂ hz₂ a ha).trans (ih₁ z₁ hz₁ a ha)
  | branch_pos _ _ ih | branch_neg _ _ ih =>
    intro z hz a ha
    supp_cases hz with ⟨z₀, hz₀, rfl⟩
    exact ih z₀ hz₀ a ha

end Cslib.WordRAM
