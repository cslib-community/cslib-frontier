/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Realization.Program.Standard
public import CslibFrontier.Computability.WordRAM.Realization.Random
import CslibFrontier.Computability.WordRAM.Randomized.Expected

/-!
# Standard-basis flat programs with private coins

The randomized analogue of `Realizes.exists_standard_basis_init_program_state_from_words`. A
`RealizesRand .exact` certificate yields one width-blind flat program over the standard basis
(`Program .standard r`, `¬prog.ReadsWidth`), with its register layout chosen once before every
width and argument. From an input list whose first `k` words encode the argument, it halts on
every path within `C * (time + 1) + 1` steps, makes at most `calls` `rand` calls, and its halting
output word and memory have the law of the client's run read at the chosen coordinate.

The translation is `Basis.Simulates.exactStandard`; structured randomized executions transfer
instruction for instruction (`ExecRand.mapSimulates`), so the law, the time and the `rand` budget
are unchanged (`ExecRandLaw.mapSimulates`).

## Main results

* `ExecRandLaw.mapSimulates`: exact laws transfer along a basis simulation.
* `RealizesRand.exists_standard_init_program`: the fixed standard-basis flat program.

This is original infrastructure over `RealizesRand`, `ExecRandLaw` and the existing translation.
-/

@[expose] public section

namespace Cslib.WordRAM

variable {B B' : Basis} {r : ℕ} {α : Type}

/-- Exact laws, budgets and postconditions transfer along a basis simulation. -/
theorem ExecRandLaw.mapSimulates (ψ : B.Simulates B') {w : ℕ} {c : Code B r} {x : Data r}
    {P : Data r → Prop} {T R : ℕ} {f : Data r → α} {μ : PMF α}
    (h : ExecRandLaw w c x P T R f μ) : ExecRandLaw w (c.mapSimulates ψ) x P T R f μ :=
  let ⟨m, hm, hq, hs, hl⟩ := h
  ⟨m, hm.mapSimulates ψ, hq, hs, hl⟩

end Cslib.WordRAM

namespace Cslib.WordRAM.Realization.RealizesRand

open Cslib.DataStructure

variable {k l : ℕ} {δ α : Type} {p : δ → ProbOracleComp Memory.Op.Result α}
  {input : δ ↪ (Fin k → ℕ)} {output : α ↪ (Fin l → ℕ)}
  {safe : ℕ → δ → Memory.State → Prop} {time calls : δ → Memory.State → ℕ}

/-- **Standard-basis flat programs.** One width-blind standard-basis program, with a fixed
register layout, for each static result coordinate. On an input list whose first `k` words
encode the argument, it halts on every path within its bound, makes at most the budgeted `rand`
calls, and its halting output word and memory have the law of the client's run from the whole
input memory, read at that coordinate. Input installation and the final halt are charged. -/
theorem exists_standard_init_program (h : RealizesRand .exact p input output safe time calls)
    (i : Fin l) :
    ∃ r C : ℕ, ∃ prog : Program .standard r, ¬prog.ReadsWidth ∧ ∃ frontier : Fin r,
      ∀ w d (xs : List ℕ), (∀ j : Fin k, xs.getD j.val 0 = input d j) →
        k ≤ xs.length → Fits w (xs.length + 1) → InputFits w xs →
        safe w d (Memory.State.init xs) →
        (Memory.spec w).toRandomized.withCoins.toSpec.DemonicValid (Memory.State.init xs) (p d) →
        ∀ F : RandCfg r → ℕ × Memory.State,
        (∀ v y, F (.halted v y) = (v, memoryState frontier y)) →
        RandHaltsWithin w prog (State.init xs) (C * (time d (Memory.State.init xs) + 1) + 1) ∧
        RandCallsBounded w prog (State.init xs) (C * (time d (Memory.State.init xs) + 1) + 1)
          (calls d (Memory.State.init xs)) ∧
        (evalRand w prog (C * (time d (Memory.State.init xs) + 1) + 1) (State.init xs)).map F =
          ((Memory.spec w).toRandomized.withCoins.run (p d) (Memory.State.init xs)).map
            fun (a, s) => (output a i, s) := by
  obtain ⟨n, C, emit, he⟩ := h
  obtain ⟨r, frontier, src, tmp, hd, hf, hs⟩ := exists_standardPlacement k l n
  let code := Code.seq (inputPrefix frontier (tmp (Fin.last (l + n))) src)
    (emit frontier src tmp)
  let prog := (code.mapSimulates .exactStandard).program (tmp (Fin.castAdd (n + 1) i))
  have hnw : ¬code.ReadsWidth := by
    simp only [code, Code.ReadsWidth, not_or]
    exact ⟨Realizes.inputPrefix_not_readsWidth _ _ _,
      (he frontier src tmp tmp.injective hd hf hs).1⟩
  refine ⟨r, C + (2 * k + 5), prog, Code.not_readsWidth_program
    (fun h => hnw (Code.readsWidth_of_mapSimulates .exactStandard h)) _, frontier,
    fun w d xs hlayout hk hw hin hsafe hv F hF => ?_⟩
  obtain ⟨x, ex, hx, hm, hwords, -⟩ := inputPrefix_exec frontier (tmp (Fin.last (l + n))) src xs
    src.injective (hf _) (fun j => hd j _) hs hk hw hin
  have h₁ := (he frontier src tmp tmp.injective hd hf hs).2 w d x hx
    (funext fun j => (hwords j).trans (hlayout j)) (hm.symm ▸ hsafe) (hm.symm ▸ hv)
  rw [hm] at h₁
  have hT : 2 * k + 5 + C * (time d (Memory.State.init xs) + 1) + 1 ≤
      (C + (2 * k + 5)) * (time d (Memory.State.init xs) + 1) + 1 := by
    have := Nat.mul_le_mul_left (2 * k + 5) (Nat.le_add_left 1 (time d (Memory.State.init xs)))
    rw [Nat.add_mul]; omega
  obtain ⟨hhalt, hcalls, -, hlaw⟩ :=
    ((ExecRandLaw.seq_det ex (h₁.map fun (v, s) => (v i, s))).mapSimulates .exactStandard).program
      (tmp (Fin.castAdd (n + 1) i)) hT F fun y _ => hF _ y
  exact ⟨hhalt, hcalls, hlaw.trans (by rw [PMF.map_comp]; rfl)⟩

end Cslib.WordRAM.Realization.RealizesRand
