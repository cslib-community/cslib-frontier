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
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Tactic.FinIndex
import CslibFrontier.Tactic.UpdateSimp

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
  have fill := zeroFill_exec (w := w) (cur := Z 0) (stop := Z 1) (zero := Z 2) (one := Z 3)
    (by fin_index [Z]) (by fin_index [Z]) (by fin_index [Z]) (setup 2) (setup 3)
    ((setup 0).symm ▸ (setup 1).symm ▸ Nat.le_add_right _ _) (hb.1 (Z 1))
  refine Exists.imp (fun z hz => ⟨represented b z.mem, hz⟩) (WP.exists_execWithin ?_)
  wram_call fill.within
  wram_exec * []
  refine WP.name fun x hx => ?_
  have start : d.regs (Z 0) = b.base := setup 0
  have stop : d.regs (Z 1) = b.base + n := setup 1
  have keep (i : Fin k) : x.regs (L i) = d.regs (L i) := by
    have h1 : L i ≠ flag := hd i (finishReg 4)
    have h2 : L i ≠ Z 0 := by fin_index [L, Z, savedReg]
    update_simp [hx]
  have px := p.of_regs (z := x.comap L) (funext keep)
  have active : x.regs flag = 1 := by
    have : one ≠ Z 0 := by fin_index [one, L, Z, savedReg]
    update_simp [hx]
    exact p.finish 3
  have empty : b.Realizes x.mem (membership (∅ : Finset (Fin n))) := fun i => by
    simp only [Block.read, hx, Data.set_mem, start, stop, Nat.add_sub_cancel_left, membership,
      Finset.notMem_empty, ↓reduceIte]
    exact clear_of_owns ⟨Nat.le_add_right _ _, Nat.add_lt_add_left i.isLt _⟩
  have hxInv : Inv x :=
    ⟨hx ▸ (fill.bounded hb).set ((fill.bounded hb).1 one), px, represented_eq empty ▸ empty,
      .inl ⟨active, represented_eq empty ▸ isCommonIndep_empty M₁ M₂⟩⟩
  refine WP.loop_invariant (T := budget) Inv μ hxInv (fun v m inv active' => ?_)
    fun _ _ ⟨_, pz, bits, result⟩ exit => ?_
  · set x' := x.havoc body v m
    obtain ⟨bx, px', mx, state⟩ := inv
    have xf : x'.regs flag = 1 := active'.trans (px'.finish 3)
    have common : IsCommonIndep M₁ M₂ (represented b x'.mem) :=
      (state.resolve_right fun ⟨z, _⟩ => by omega).2
    obtain ⟨a, init, am, copied, kept⟩ := copyBank_exec (B := .standard) L R flag hi hd w x'
    obtain ⟨y, run, result, frame⟩ := ExecWithin.rename_post (f := R) (x := a) hi
      (hr b indep₁ indep₂ (represented b x'.mem) mb sb (a.comap R) h₁ h₂ common
        ((init.bounded bx).comap R) (am ▸ mx) (px'.of_regs (funext copied)) hr₁ hr₂ hw hc hlo hlim)
    have card : (represented b x'.mem).card ≤ n :=
      (represented b x'.mem).card_le_univ.trans_eq (Fintype.card_fin n)
    have bounded := Nat.mul_le_mul
      (Nat.mul_le_mul_left (Q₁ + Q₂) (Nat.sub_le n (represented b x'.mem).card))
      (Nat.add_le_add_left card 1)
    have eb : ExecWithin w body x' y budget :=
      (init.seq run).mono (by dsimp only [budget, n] at bounded ⊢; omega)
    have py := px'.of_regs (z := y.comap L) (funext fun i =>
      (frame (L i) (fun j => (hd i j).symm)).trans (kept (L i) (fun j => (hd i j).symm)))
    refine WP.of_execWithin eb ⟨le_rfl, ?_⟩
    unfold PhaseResult at result
    rcases result with ⟨flag₁, J, bits, ind, grow⟩ | ⟨flag₀, bits, cert⟩
    · change y.regs flag = 1 at flag₁
      have jy : represented b y.mem = J := represented_eq bits
      have small : J.card ≤ n := J.card_le_univ.trans_eq (Fintype.card_fin n)
      refine ⟨⟨eb.bounded bx, py, jy ▸ bits, .inl ⟨flag₁, jy ▸ ind⟩⟩, ?_⟩
      simp only [μ, xf, flag₁, ↓reduceIte, jy]
      omega
    · change y.regs flag = 0 at flag₀
      have same : represented b y.mem = represented b x'.mem := represented_eq bits
      refine ⟨⟨eb.bounded bx, py, same ▸ bits, .inr ⟨flag₀, same ▸ cert⟩⟩, ?_⟩
      simp only [μ, xf, flag₀, Nat.zero_ne_one, ↓reduceIte]
      omega
  · have cert := result.resolve_left (fun h => exit (h.1.trans (pz.finish 3).symm))
    refine ⟨?_, bits, cert.2⟩
    simp only [μ, active, ↓reduceIte, represented_eq empty, Finset.card_empty, Nat.sub_zero,
      start, stop, Nat.add_sub_cancel_left, budget]
    ring_nf
    omega

end Cslib.Algorithms.WordRAM.MatroidIntersection
