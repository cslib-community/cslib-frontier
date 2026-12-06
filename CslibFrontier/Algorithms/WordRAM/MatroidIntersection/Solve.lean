/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MatroidIntersection.Phase
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.RegisterCopy
import CslibFrontier.Tactic.FinIndex

/-!
# Native matroid intersection from two independence routines

The machine clears its output bitmap and repeatedly executes the verified search and
augmentation phase. A saved bank supplies each invocation's register arguments. At termination
the bitmap represents a maximum common independent set, and the distance workspace contains a
partition witnessing the matching rank upper bound.
-/

public section

namespace Cslib.Algorithms.WordRAM.MatroidIntersection

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.Algorithms.Lean.Matroid
open Cslib.Algorithms.WordRAM.EdmondsKarp

/-- Saved arguments in a solver with two copies of its phase register bank. -/
abbrev savedReg {k : ℕ} (i : Fin k) : Fin (4 + (k + k)) := Fin.natAdd 4 (i.castAdd k)

private abbrev workReg {k : ℕ} (i : Fin k) : Fin (4 + (k + k)) := Fin.natAdd 4 (Fin.natAdd k i)

private def represented (b : Block) (m : ℕ → ℕ) : Finset (Fin b.length) :=
  Finset.univ.filter fun i => b.read m i = 1

private theorem represented_eq {b : Block} {m : ℕ → ℕ} {I : Finset (Fin b.length)}
    (h : b.Realizes m (membership I)) : represented b m = I := by
  ext i
  simp [represented, h i, membership]

/-- A complete solver with standard Word-RAM code for both independence oracles. The only
input data are their environment and fixed address, size and unit registers. The bitmap, graph
arrays and BFS workspace may all contain arbitrary bounded words. Each phase charges both
callback budgets for at most `n (1+n)` candidates each, quadratic host work and the register
restoration. The machine executes at most `n+1` phases, including its final rank certificate. -/
theorem exists_solver_code :
    ∃ (s C : ℕ) (fr : Fin s) (args : Fin 5 ↪ Fin s), 0 < C ∧ (∀ i, args i ≠ fr) ∧
      ∀ {r : ℕ} (g : Fin 9 ↪ Fin r) (ask₁ ask₂ : Code .standard r),
      let k := 13 + searchRegisters s r
      ∃ code : Code .standard (4 + (k + k)),
      ∀ {w limit Q₁ Q₂ : ℕ} (b : Block) {M₁ M₂ : Matroid (Fin b.length)}
        (indep₁ indep₂ : Finset (Fin b.length) → Bool)
        (mb sb : ℕ) (d : Data (4 + (k + k))),
        let n := b.length
        let c : Ctx := ⟨2 + n, mb, sb, 1⟩
        (∀ S, indep₁ S = true ↔ M₁.Indep (S : Set (Fin n))) →
        (∀ S, indep₂ S = true ↔ M₂.Indep (S : Set (Fin n))) →
        d.Bounded w → PhaseRegisters fr args g b mb sb (d.comap savedReg) →
        (∀ i : Fin 4, d.regs (i.castAdd (k + k)) = ![b.base, b.base + n, 0, 1] i) →
        IndepRoutine g w limit Q₁ b indep₁ ask₁ → IndepRoutine g w limit Q₂ b indep₂ ask₂ →
        Fits w limit → CtxFits w c → b.base + n ≤ mb →
        sb + ekScratch (2 + n) + 2 * n + 4 * n ^ 2 ≤ limit →
        ∃ (z : Data (4 + (k + k))) (I : Finset (Fin n)),
          ExecWithin w code d z (4 * n + 5 +
            (n + 1) * ((Q₁ + Q₂) * n * (1 + n) + C * (n + 3) ^ 2 + k + 3)) ∧
          b.Realizes z.mem (membership I) ∧ CertifiedOutput M₁ M₂ I mb sb z.mem := by
  obtain ⟨s, C, fr, args, hC, dis, phases⟩ := exists_phase_code
  refine ⟨s, C, fr, args, hC, dis, ?_⟩
  intro r g ask₁ ask₂ k
  obtain ⟨phase, hr⟩ := phases g ask₁ ask₂
  let L := @savedReg k
  let R := @workReg k
  let Z (i : Fin 4) := i.castAdd (k + k)
  let flag := R (finishReg 4)
  let one := L (finishReg 3)
  let cond := Cond.eq flag one
  let body := Code.seq (copyBank L R flag) (phase.rename R)
  have hi : Function.Injective R := by fin_index [R, workReg]
  have hd (i j : Fin k) : L i ≠ R j := by fin_index [L, R, savedReg, workReg]
  refine ⟨.seq (zeroFill (Z 0) (Z 1) (Z 2) (Z 3))
    (.seq (.op (.copy flag one)) (.loop cond body)), ?_⟩
  intro w limit Q₁ Q₂ b M₁ M₂ indep₁ indep₂ mb sb d n c h₁ h₂ hb p setup hr₁ hr₂ hw hc hlo hlim
  let budget := (Q₁ + Q₂) * n * (1 + n) + C * (n + 3) ^ 2 + k + 1
  let μ (x : Data (4 + (k + k))) :=
    if x.regs flag = 1 then n + 1 - (represented b x.mem).card else 0
  let Inv (x : Data (4 + (k + k))) := x.Bounded w ∧ PhaseRegisters fr args g b mb sb (x.comap L) ∧
    b.Realizes x.mem (membership (represented b x.mem)) ∧
    ((x.regs flag = 1 ∧ IsCommonIndep M₁ M₂ (represented b x.mem)) ∨
      (x.regs flag = 0 ∧ CertifiedOutput M₁ M₂ (represented b x.mem) mb sb x.mem))
  have step (x : Data (4 + (k + k))) (inv : Inv x) (active : cond.Holds x) :
      ∃ y, ExecWithin w body x y budget ∧ Inv y ∧ μ y < μ x := by
    obtain ⟨bx, px, mx, state⟩ := inv
    have xone : x.regs one = 1 := px.finish 3
    have xf : x.regs flag = 1 := active.trans xone
    have common : IsCommonIndep M₁ M₂ (represented b x.mem) := state.resolve_right (by
      rintro ⟨zero, _⟩; omega) |>.2
    obtain ⟨a, init, am, copied, kept⟩ := copyBank_exec (B := .standard) L R flag hi hd w x
    have pa := px.of_regs (z := a.comap R) (funext copied)
    obtain ⟨y, run, result, frame⟩ := ExecWithin.rename_post (f := R) (x := a) hi
      (hr b indep₁ indep₂ (represented b x.mem) mb sb (a.comap R) h₁ h₂ common
        ((init.bounded bx).comap R) (am ▸ mx) pa hr₁ hr₂ hw hc hlo hlim)
    have card : (represented b x.mem).card ≤ n := by
      simpa using (represented b x.mem).card_le_univ
    have bounded := Nat.mul_le_mul
      (Nat.mul_le_mul_left (Q₁ + Q₂) (Nat.sub_le n (represented b x.mem).card))
      (Nat.add_le_add_left card 1)
    have eb : ExecWithin w body x y budget :=
      (init.seq run).mono (by dsimp only [budget, n] at bounded ⊢; omega)
    have py := px.of_regs (z := y.comap L) (funext fun i =>
      (frame (L i) (fun j => (hd i j).symm)).trans (kept (L i) (fun j => (hd i j).symm)))
    unfold PhaseResult at result
    rcases result with ⟨flag₁, J, bits, ind, grow⟩ | ⟨flag₀, bits, cert⟩
    · change y.regs flag = 1 at flag₁
      change b.Realizes y.mem (membership J) at bits
      have jy := represented_eq bits
      have small : J.card ≤ n := by simpa using J.card_le_univ
      refine ⟨y, eb, ⟨eb.bounded bx, py, jy ▸ bits, .inl ⟨flag₁, jy ▸ ind⟩⟩, ?_⟩
      simp only [μ, xf, flag₁, ↓reduceIte, jy]
      omega
    · change y.regs flag = 0 at flag₀
      change b.Realizes y.mem (membership (represented b x.mem)) at bits
      have same := represented_eq bits
      refine ⟨y, eb, ⟨eb.bounded bx, py, same ▸ bits, .inr ⟨flag₀, same ▸ cert⟩⟩, ?_⟩
      simp only [μ, xf, flag₀, Nat.zero_ne_one, ↓reduceIte]
      omega
  have start := setup 0
  have stop := setup 1
  change d.regs (Z 0) = b.base at start
  change d.regs (Z 1) = b.base + n at stop
  have fill := zeroFill_exec (w := w) (cur := Z 0) (stop := Z 1) (zero := Z 2) (one := Z 3)
    (by fin_index [Z]) (by fin_index [Z]) (by fin_index [Z]) (setup 2) (setup 3)
    (by omega) (hb.1 (Z 1))
  let a : Data (4 + (k + k)) := ⟨Function.update d.regs (Z 0) (d.regs (Z 1)),
    clear d.mem (d.regs (Z 0)) (d.regs (Z 1) - d.regs (Z 0))⟩
  let x := a.set flag (a.regs one)
  have setFlag : ExecWithin w (Code.op (B := .standard) (.copy flag one)) a x 1 := ExecWithin.copy
  have keep (i : Fin k) : x.regs (L i) = d.regs (L i) := by
    simp [x, a, Function.update_of_ne (hd i (finishReg 4)),
      Function.update_of_ne (show L i ≠ Z 0 by fin_index [L, Z, savedReg]), flag]
  have px := p.of_regs (z := x.comap L) (funext keep)
  have oneVal : x.regs one = 1 := px.finish 3
  have active : x.regs flag = 1 := by
    simpa [x, one, flag, Function.update_of_ne (hd (finishReg 3) (finishReg 4))] using oneVal
  have empty : b.Realizes x.mem (membership (∅ : Finset (Fin n))) := by
    intro i
    change clear d.mem (d.regs (Z 0)) (d.regs (Z 1) - d.regs (Z 0)) (b.base + i.val) = _
    rw [start, stop, Nat.add_sub_cancel_left]
    have owned : (Block.mk b.base n).Owns (b.base + i.val) := by
      exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left i.isLt _⟩
    simp [clear_of_owns owned, membership]
  have hx : Inv x := ⟨setFlag.bounded (fill.bounded hb), px, represented_eq empty ▸ empty,
    .inl ⟨active, represented_eq empty ▸ isCommonIndep_empty M₁ M₂⟩⟩
  obtain ⟨z, loop, ⟨_, pz, bits, result⟩, exit⟩ := ExecWithin.loop_invariant Inv μ step hx
  have zOne : z.regs one = 1 := pz.finish 3
  have cert := result.resolve_left (fun h => exit (h.1.trans zOne.symm))
  refine ⟨z, represented b z.mem, (fill.within.seq (setFlag.seq loop)).mono ?_, bits, cert.2⟩
  simp only [μ, active, ↓reduceIte, represented_eq empty, Finset.card_empty, Nat.sub_zero,
    start, stop, Nat.add_sub_cancel_left, budget]
  ring_nf
  omega

end Cslib.Algorithms.WordRAM.MatroidIntersection
