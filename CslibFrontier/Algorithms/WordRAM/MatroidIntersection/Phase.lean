/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MatroidIntersection.OracleSearch
public import CslibFrontier.Algorithms.WordRAM.MatroidIntersection.SearchAugment
public import CslibFrontier.Algorithms.WordRAM.MatroidIntersection.Separator
import CslibFrontier.Computability.WordRAM.RegisterFrame
import CslibFrontier.Computability.WordRAM.Subroutine
import CslibFrontier.Tactic.FinIndex

/-!
# One complete native matroid-intersection phase

Search runs on the actual oracle routines and bitmap. The sink-distance test then either
constructs the rank certificate in place, or traces the actual stored predecessors and applies
the resulting shortest augmentation. Raw table storage serves again as path storage after BFS.
-/

public section

namespace Cslib.Algorithms.WordRAM.MatroidIntersection

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.Algorithms.Lean.Matroid
open Cslib.Algorithms.Lean.MaxFlow Cslib.Algorithms.WordRAM.EdmondsKarp

/-- Register count of an oracle-backed dense search with BFS and callback register counts
`s` and `r`. Thirteen further registers suffice for the terminal and continuation branches. -/
abbrev searchRegisters (s r : ℕ) := (16 + s) + (5 + r)

/-- The five status and certificate registers at the beginning of the phase bank. -/
abbrev finishReg {k : ℕ} (i : Fin 5) : Fin (13 + k) := (i.castAdd 8).castAdd k

/-- The eight traceback and augmentation registers directly after the certificate registers. -/
abbrev augmentReg {k : ℕ} (i : Fin 8) : Fin (13 + k) := (Fin.natAdd 5 i).castAdd k

/-- Fixed argument values for a phase. The current independent set is held in memory and may
change between invocations. The reusable table/path buffer begins immediately after BFS scratch. -/
structure PhaseRegisters {s r : ℕ} (fr : Fin s) (args : Fin 5 ↪ Fin s) (g : Fin 9 ↪ Fin r)
    (b : Block) (mb sb : ℕ) (d : Data (13 + searchRegisters s r)) : Prop where
  /-- Search workspace arguments in their native register bank. -/
  search : OracleSearchRegisters fr args b.length mb sb
    ((d.comap (Fin.natAdd 13)).comap (Fin.castAdd (5 + r)))
  /-- Base, ground-set size, zero and unit in the oracle's native bank. -/
  oracle : RowRegisters g b none
    (((d.comap (Fin.natAdd 13)).comap (Fin.natAdd (16 + s))).comap (Fin.natAdd 5))
  /-- First word available for streaming the four exchange tables. -/
  cursor : d.regs (Fin.natAdd 13 (Fin.natAdd (16 + s) (Fin.natAdd 5 (g 7)))) =
    sb + ekScratch (2 + b.length)
  /-- Start, end, sentinel and unit for the stopping scan. -/
  finish :
    let c : Ctx := ⟨2 + b.length, mb, sb, 1⟩
    (∀ i : Fin 4, d.regs (finishReg i.castSucc) =
      ![distAddr c 2, distAddr c 2 + b.length, 2 + b.length, 1] i)
  /-- Source predecessor address, set bitmap and reusable path space. -/
  augment :
    let c : Ctx := ⟨2 + b.length, mb, sb, 1⟩
    d.regs (augmentReg 0) = predAddr c 0 ∧ d.regs (augmentReg 6) = b.base ∧
      d.regs (augmentReg 7) = sb + ekScratch (2 + b.length)

/-- All phase register assumptions survive a complete restore of the register bank,
independently of the contents of memory. -/
theorem PhaseRegisters.of_regs {s r : ℕ} {fr : Fin s} {args : Fin 5 ↪ Fin s}
    {g : Fin 9 ↪ Fin r} {b : Block} {mb sb : ℕ} {d z : Data (13 + searchRegisters s r)}
    (p : PhaseRegisters fr args g b mb sb d) (heq : z.regs = d.regs) :
    PhaseRegisters fr args g b mb sb z := by
  obtain ⟨search, oracle, cursor, finish, aug⟩ := p
  obtain ⟨mat, flow, bfs, bound⟩ := search
  obtain ⟨base, rem, zero, one, size⟩ := oracle
  constructor
  · constructor <;> simp_all [Data.comap, Function.comp_def]
  · constructor <;> simp_all [Data.comap, Function.comp_def]
  · simpa only [heq] using cursor
  · simpa only [heq] using finish
  · simpa only [heq] using aug

/-- A stopping phase outputs both bitmaps witnessing the min–max theorem. -/
@[expose] def CertifiedOutput {n : ℕ} (M₁ M₂ : Matroid (Fin n)) (I : Finset (Fin n))
    (mb sb : ℕ) (mem : ℕ → ℕ) : Prop :=
  let c : Ctx := ⟨2 + n, mb, sb, 1⟩
  ∃ U : Finset (Fin n), (∀ i : Fin n, mem (distAddr c (2 + i.val)) = membership U i) ∧
    IsMaxCommonIndep M₁ M₂ Finset.univ I ∧
    (I.card : ℕ∞) = M₁.eRk (U : Set (Fin n)) + M₂.eRk ((Finset.univ \ U : Finset (Fin n)) :
      Set (Fin n))

/-- A phase either returns a strictly larger represented common independent set with flag one,
or returns flag zero, the current bitmap and a rank-tight partition. -/
@[expose] def PhaseResult {k : ℕ} (b : Block) (M₁ M₂ : Matroid (Fin b.length))
    (I : Finset (Fin b.length)) (mb sb : ℕ) (z : Data (13 + k)) : Prop :=
  (z.regs (finishReg 4) = 1 ∧ ∃ J : Finset (Fin b.length), b.Realizes z.mem (membership J) ∧
    IsCommonIndep M₁ M₂ J ∧ J.card = I.card + 1) ∨
  (z.regs (finishReg 4) = 0 ∧ b.Realizes z.mem (membership I) ∧
    CertifiedOutput M₁ M₂ I mb sb z.mem)

/-- One program executes a complete phase for any ground set and any represented common
independent set. Its instruction bound charges the two callbacks per tested candidate and adds
quadratic host work including the stopping scan or the complete predecessor augmentation. -/
theorem exists_phase_code :
    ∃ (s C : ℕ) (fr : Fin s) (args : Fin 5 ↪ Fin s), 0 < C ∧ (∀ i, args i ≠ fr) ∧
      ∀ {r : ℕ} (g : Fin 9 ↪ Fin r) (ask₁ ask₂ : Code .standard r),
      ∃ code : Code .standard (13 + searchRegisters s r),
      ∀ {w limit Q₁ Q₂ : ℕ} (b : Block) {M₁ M₂ : Matroid (Fin b.length)}
        (indep₁ indep₂ : Finset (Fin b.length) → Bool) (I : Finset (Fin b.length))
        (mb sb : ℕ) (d : Data (13 + searchRegisters s r)),
        let n := b.length
        let c : Ctx := ⟨2 + n, mb, sb, 1⟩
        (∀ S, indep₁ S = true ↔ M₁.Indep (S : Set (Fin n))) →
        (∀ S, indep₂ S = true ↔ M₂.Indep (S : Set (Fin n))) →
        IsCommonIndep M₁ M₂ I → d.Bounded w → b.Realizes d.mem (membership I) →
        PhaseRegisters fr args g b mb sb d →
        IndepRoutine g w limit Q₁ b indep₁ ask₁ → IndepRoutine g w limit Q₂ b indep₂ ask₂ →
        Fits w limit → CtxFits w c → b.base + n ≤ mb →
        sb + ekScratch (2 + n) + 2 * n + 4 * n ^ 2 ≤ limit →
        ∃ z, ExecWithin w code d z ((Q₁ + Q₂) * (n - I.card) * (1 + I.card) + C * (n + 3) ^ 2) ∧
          PhaseResult b M₁ M₂ I mb sb z := by
  obtain ⟨s, C, fr, args, hC, dis, searches⟩ := exists_oracleSearch_code
  refine ⟨s, C + 30, fr, args, by omega, dis, ?_⟩
  intro r g ask₁ ask₂
  obtain ⟨search, searchRun⟩ := searches g ask₁ ask₂
  let k := searchRegisters s r
  let S := Fin.natAdd (m := k) 13
  let F := @finishReg k
  let A := @augmentReg k
  have hS : Function.Injective S := by fin_index [S]
  have hF : Function.Injective F := by fin_index [F, finishReg]
  have hA : Function.Injective A := by fin_index [A, augmentReg]
  let test := Cond.eq (F 4) (F 3)
  let idle := Code.op (B := .standard) (.copy (F 4) (F 4))
  refine ⟨.seq (search.rename S) (.seq (finishSearch.rename F)
    (.branch test (tracebackAugment.rename A) idle)), ?_⟩
  intro w limit Q₁ Q₂ b M₁ M₂ indep₁ indep₂ I mb sb d n c h₁ h₂ hI hb hm p hr₁ hr₂ hw hc hlo hlim
  let T := exchTables indep₁ indep₂ (List.finRange n) I
  let N := searchNetwork T
  let f := Network.Flow.zero N
  have sep := hc.1
  have below : b.base + n ≤ sb := hlo.trans ((Nat.le_add_right _ _).trans hc.1)
  have hs : mb + (2 + n) ^ 2 ≤ sb + ekScratch (2 + n) := by
    change mb + (2 + n) * (2 + n) ≤ sb at sep
    rw [Nat.pow_two]
    omega
  obtain ⟨y, e₁, bits, _, hd, hbfs, hp⟩ := searchRun b indep₁ indep₂ I mb sb (d.comap S)
    (hb.comap S) hm p.oracle p.search hr₁ hr₂ hw hc hlo (p.cursor ▸ hs) (p.cursor ▸ hlim)
  let u := y.extend S d
  have R₁ := e₁.rename (x := d) hS
  have F₀ (i : Fin 5) : u.regs (F i) = d.regs (F i) :=
    Data.extend_regs_of_forall_ne y d _ (fun j => by fin_index [F, S, finishReg])
  have A₀ (i : Fin 8) : u.regs (A i) = d.regs (A i) :=
    Data.extend_regs_of_forall_ne y d _ (fun j => by fin_index [A, S, augmentReg])
  have uf (i : Fin 4) := (F₀ i.castSucc).trans (p.finish i)
  obtain ⟨v, e₂, flag, choice⟩ := finishSearch_exec h₁ h₂ I hI mb sb (u.comap F)
    ((R₁.bounded hb).comap F) (uf 0) (uf 1) (uf 2) (uf 3) hd
  have vm : (u.comap F).mem = y.mem := rfl
  simp only [vm] at choice
  let a := v.extend F u
  have R₂ := e₂.rename (x := u) hF
  have af (i : Fin 5) : a.regs (F i) = v.regs i := Data.extend_regs_of_eq hF v u i _ rfl
  have aa (i : Fin 8) : a.regs (A i) = d.regs (A i) :=
    (Data.extend_regs_of_forall_ne v u (A i) (fun j => by
      fin_index [A, F, augmentReg, finishReg])).trans (A₀ i)
  have one : a.regs (F 3) = 1 := ((af 3).trans (e₂.regs_eq (i := 3) (by decide))).trans (uf 3)
  by_cases reached : (exchSearch (List.finRange n) T).isLeft = true
  · change (exchSearch (List.finRange n) T).isLeft = true at reached
    dsimp only [n, T] at reached
    have mem : v.mem = y.mem := by simpa only [reached, ↓reduceIte] using choice
    have vflag : a.regs (F 4) = 1 := (af 4).trans
      (by simpa only [reached, Bool.toNat_true] using flag)
    have q : test.Holds a := vflag.trans one.symm
    obtain ⟨pred, bit, path⟩ := p.augment
    have P := (aa 0).trans pred
    have B := (aa 6).trans bit
    have O := (aa 7).trans path
    have predEnd : predAddr c 0 + n + 2 = sb + ekScratch (2 + n) := by dsimp [c, ekScratch]; omega
    have pathEnd : Fits w (sb + ekScratch (2 + n) + n) := hw.of_le (by omega)
    have pos : f.resDist N.t < 2 + n := hd N.t ▸ hbfs.mpr reached
    obtain ⟨walk, z, _, hlen, e₃, zbits, zcommon, zcard, _⟩ :=
      tracebackAugment_exec_of_predecessors b h₁ h₂ I (a.comap A) B (mem ▸ bits)
        (by change Fits w (a.regs (A 0) + n + 2); rw [P, predEnd]; exact hc.2.1)
        (by change Fits w (a.regs (A 7) + n); rw [O]; exact pathEnd)
        (fun i => hw.of_le (by omega))
        (by change a.regs (A 0) + n + 2 ≤ a.regs (A 7); rw [P, O, predEnd])
        (fun j hj _ owned => by
          change a.regs (A 7) ≤ j at hj
          rw [O] at hj
          obtain ⟨_, h⟩ := owned
          exact (Nat.not_lt_of_ge (below.trans ((Nat.le_add_right sb _).trans hj))) h) pos (by
          intro i hi hlt
          obtain ⟨j, hj, hdist, hcap⟩ := hp i hi hlt
          refine ⟨j, ?_, hdist, hcap⟩
          change v.mem (a.regs (A 0) + i.val) = j.val
          rw [mem, P]
          simpa only [predAddr, Nat.add_zero] using hj)
    have R₃ := e₃.rename (x := a) hA
    refine ⟨z.extend A a, (R₁.seq (R₂.within.seq (ExecWithin.branch_pos q R₃.within))).mono ?_,
      Or.inl ⟨(Data.extend_regs_of_forall_ne z a (F 4) (fun j => by
        fin_index [A, F, augmentReg, finishReg])).trans vflag, _, zbits, zcommon, zcard⟩⟩
    simp only [reached, ↓reduceIte]
    nlinarith only [hlen, sq_nonneg (n : ℤ), Nat.zero_le n]
  · have fail : (exchSearch (List.finRange n) T).isLeft = false := Bool.eq_false_iff.mpr reached
    dsimp only [n, T] at fail
    have vflag : a.regs (F 4) = 0 := (af 4).trans
      (by simpa only [fail, Bool.toNat_false] using flag)
    have q : ¬test.Holds a := by change a.regs (F 4) ≠ a.regs (F 3); omega
    obtain ⟨U, hU, hmax, rank, keep⟩ := (by simpa only [fail, Bool.false_eq_true, ↓reduceIte]
      using choice : ∃ U : Finset (Fin n), (∀ i : Fin n, v.mem (distAddr c (2 + i.val)) =
        if i ∈ U then 1 else 0) ∧ IsMaxCommonIndep M₁ M₂ Finset.univ I ∧
        (I.card : ℕ∞) = M₁.eRk (U : Set (Fin n)) + M₂.eRk ((Finset.univ \ U : Finset (Fin n)) :
          Set (Fin n)) ∧ ∀ j, j < distAddr c 2 ∨ distAddr c 2 + n ≤ j → v.mem j = y.mem j)
    have terminal := ExecWithin.branch_neg (pos := tracebackAugment.rename A) q
      (ExecWithin.copy_self (w := w) (B := .standard) (x := a) (d := F 4))
    refine ⟨a, (R₁.seq (R₂.within.seq terminal)).mono ?_, Or.inr ⟨vflag, ?_, U, hU, hmax, rank⟩⟩
    · simp only [fail, Bool.false_eq_true, ↓reduceIte]
      nlinarith only [sq_nonneg (n : ℤ), Nat.zero_le n]
    · intro i
      apply (keep _ (.inl ?_)).trans (bits i)
      exact (show b.base + i.val < sb by omega).trans_le (by dsimp [c, distAddr]; omega)

end Cslib.Algorithms.WordRAM.MatroidIntersection
