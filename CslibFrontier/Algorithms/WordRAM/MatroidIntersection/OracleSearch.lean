/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MatroidIntersection.TableSearch
public import CslibFrontier.Algorithms.WordRAM.MatroidIntersection.Tables
import CslibFrontier.Computability.WordRAM.RegisterCopy
import CslibFrontier.Computability.WordRAM.RegisterFrame
import CslibFrontier.Computability.WordRAM.Subroutine
import CslibFrontier.Tactic.FinIndex

/-!
# From a membership bitmap and actual independence programs to the exchange BFS

First build the solver's four sparse arrays, copy their five physical boundaries into the matrix
reader, and run the dense search on the same memory. The current bitmap is below the matrix.
The caller reserves space for all possible records without having to predict any oracle answer.
-/

public section

namespace Cslib.Algorithms.WordRAM.MatroidIntersection

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure
open Cslib.Algorithms.Lean.Matroid Cslib.Algorithms.Lean.MaxFlow
open Cslib.Algorithms.WordRAM.EdmondsKarp

private theorem matrixInput_of_stream {n w mb start : ℕ} (T : ExchTables (Fin n)) (d : Data 12)
    (hb : d.Bounded w) (hbase : d.regs 0 = mb) (hpitch : d.regs 6 = 2 + n)
    (hconst : d.regs 7 = 1 ∧ d.regs 8 = 2 ∧ d.regs 11 = 0)
    (hsep : mb + (2 + n) * (2 + n) ≤ start) :
    let s := T.sources.map Fin.val
    let k := T.sinks.map Fin.val
    let f := T.arcs₁.flatMap fun e => [e.1.val, e.2.val]
    let l := T.arcs₂.flatMap fun e => [e.1.val, e.2.val]
    Block.HoldsList start (s ++ k ++ f ++ l) d.mem →
    (∀ i : Fin 5, d.regs (i.succ.castAdd 6) =
      ![start, start + s.length, start + s.length + k.length,
        start + s.length + k.length + f.length,
        start + (s ++ k ++ f ++ l).length] i) → MatrixInput w mb T d := by
  intro s k f l words ends
  obtain ⟨w₃, w₄⟩ := Block.holdsList_append_iff.mp words
  obtain ⟨w₂, w₃⟩ := Block.holdsList_append_iff.mp w₃
  obtain ⟨w₁, w₂⟩ := Block.holdsList_append_iff.mp w₂
  have a : d.regs 1 = start := ends 0
  have b : d.regs 2 = start + s.length := ends 1
  have c : d.regs 3 = start + s.length + k.length := ends 2
  have e : d.regs 4 = start + s.length + k.length + f.length := ends 3
  have q : d.regs 5 = start + (s ++ k ++ f ++ l).length := ends 4
  have hs : s.length = T.sources.length := List.length_map _
  have hk : k.length = T.sinks.length := List.length_map _
  have hf : f.length = 2 * T.arcs₁.length := by simp [f, List.length_flatMap, Nat.mul_comm]
  have hl : l.length = 2 * T.arcs₂.length := by simp [l, List.length_flatMap, Nat.mul_comm]
  refine ⟨hbase, hpitch, hconst, a ▸ hsep, hb.1 5, by omega, by omega, by omega, ?_,
    a ▸ w₁, b ▸ w₂, ?_, ?_⟩
  · simp only [List.length_append] at q
    omega
  · simpa only [c, List.length_append, Nat.add_assoc] using w₃
  · simpa only [e, List.length_append, Nat.add_assoc] using w₄

/-- Static search arguments supplied to the combined subroutine. The other registers may be
arbitrary bounded words, including all five sparse-table boundaries. -/
structure OracleSearchRegisters {s : ℕ} (frontier : Fin s) (args : Fin 5 ↪ Fin s)
    (n mb sb : ℕ) (d : Data (16 + s)) : Prop where
  /-- The matrix writer's base, adjusted dimension, one, two and zero. -/
  matrix :
    let m (i : Fin 12) := (i.castAdd 4).castAdd s
    d.regs (m 0) = mb ∧ d.regs (m 6) = 2 + n ∧
      d.regs (m 7) = 1 ∧ d.regs (m 8) = 2 ∧ d.regs (m 11) = 0
  /-- Arguments for zeroing the flow block. -/
  flow : d.regs ∘ (fun i : Fin 4 => (Fin.natAdd 12 i).castAdd s) = ![sb, sb + (2 + n) ^ 2, 0, 1]
  /-- Graph context and virtual source in the BFS register bank. -/
  bfs : (d.comap (Fin.natAdd 16)).regs ∘ args = WordEncoding.encode (Ctx.mk (2 + n) mb sb 1, 0)
  /-- Allocated search scratch. -/
  allocated : sb + ekScratch (2 + n) ≤ d.regs (Fin.natAdd 16 frontier)

/-- For every pair of actual RAM independence routines, a fixed graph/width-independent program
constructs the exchange graph and breadth-first distances from its bitmap. Its budget charges
each callback for its per-call bound on the solver's tested candidates and adds a quadratic host
term. Distances and predecessors are those of the verified exchange graph. -/
theorem exists_oracleSearch_code :
    ∃ (s C : ℕ) (frontier : Fin s) (args : Fin 5 ↪ Fin s), 0 < C ∧ (∀ i, args i ≠ frontier) ∧
      ∀ {r : ℕ} (g : Fin 9 ↪ Fin r) (ask₁ ask₂ : Code .standard r),
      ∃ code : Code .standard ((16 + s) + (5 + r)),
      ∀ {w limit Q₁ Q₂ : ℕ} (b : Block) (indep₁ indep₂ : Finset (Fin b.length) → Bool)
        (I : Finset (Fin b.length)) (mb sb : ℕ) (d : Data ((16 + s) + (5 + r))),
        let n := b.length
        let h (i : Fin (16 + s)) := i.castAdd (5 + r)
        let o (i : Fin (5 + r)) := Fin.natAdd (16 + s) i
        let src := d.regs (o (Fin.natAdd 5 (g 7)))
        let T := exchTables indep₁ indep₂ (List.finRange n) I
        let N := searchNetwork T
        let f := Network.Flow.zero N
        let c : Ctx := ⟨2 + n, mb, sb, 1⟩
        d.Bounded w → b.Realizes d.mem (membership I) →
        RowRegisters g b none ((d.comap o).comap (Fin.natAdd 5)) →
        OracleSearchRegisters frontier args n mb sb (d.comap h) →
        IndepRoutine g w limit Q₁ b indep₁ ask₁ → IndepRoutine g w limit Q₂ b indep₂ ask₂ →
        Fits w limit → CtxFits w c → b.base + n ≤ mb → mb + (2 + n) ^ 2 ≤ src →
        src + 2 * n + 4 * n ^ 2 ≤ limit →
        ∃ z, ExecWithin w code d z
            ((Q₁ + Q₂) * (n - I.card) * (1 + I.card) + C * (n + 3) ^ 2) ∧
          b.Realizes z.mem (membership I) ∧ (∀ j < mb, z.mem j = d.mem j) ∧
          (∀ v, z.mem (distAddr c v.val) = f.resDist v) ∧
          (z.mem (distAddr c N.t.val) < 2 + n ↔ (exchSearch (List.finRange n) T).isLeft) ∧
          ∀ v, 0 < f.resDist v → f.resDist v < 2 + n →
            ∃ u, z.mem (predAddr c v.val) = u.val ∧ f.resDist u + 1 = f.resDist v ∧
              0 < N.cap u v := by
  obtain ⟨s, C, fr, args, search, hC, dis, run⟩ := exists_tableSearch_code
  refine ⟨s, C + 100, fr, args, by omega, dis, ?_⟩
  intro r g ask₁ ask₂
  let h (i : Fin (16 + s)) := i.castAdd (5 + r)
  let o (i : Fin (5 + r)) := Fin.natAdd (16 + s) i
  let source (i : Fin 5) := o (i.castAdd r)
  let target (i : Fin 5) := h (((i.succ.castAdd 6).castAdd 4).castAdd s)
  let m (i : Fin 12) := (i.castAdd 4).castAdd s
  have hh : Function.Injective h := by fin_index [h]
  have ho : Function.Injective o := by fin_index [o]
  let pass := copyBank (B := .standard) source target (target 0)
  refine ⟨.seq ((buildExchangeTables g ask₁ ask₂).rename o) (.seq pass (search.rename h)), ?_⟩
  intro w limit Q₁ Q₂ b indep₁ indep₂ I mb sb d n _ _ start T N f c hb hm hr hregs
    hr₁ hr₂ hw hwidth hbitmap hspace hbuffer
  have hT := exchTables_lengths indep₁ indep₂ (List.finRange n) I
  simp only [List.length_finRange] at hT
  change T.sources.length ≤ n ∧ T.sinks.length ≤ n ∧ T.arcs₁.length ≤ n ^ 2 ∧
    T.arcs₂.length ≤ n ^ 2 at hT
  have cap : start + ((T.sources.map Fin.val) ++ (T.sinks.map Fin.val) ++
      (T.arcs₁.flatMap fun e => [e.1.val, e.2.val]) ++
      (T.arcs₂.flatMap fun e => [e.1.val, e.2.val])).length ≤ limit := by
    simp only [List.length_append, List.length_map, List.length_flatMap]
    simpa [Nat.mul_comm] using (show start + (T.sources.length + T.sinks.length +
      2 * T.arcs₁.length + 2 * T.arcs₂.length) ≤ limit by omega)
  obtain ⟨a, ha, out, ends⟩ := buildExchangeTables_exec g b indep₁ indep₂ ask₁ ask₂ hr₁ hr₂ I
    (d.comap o) (hb.comap o) hr hm hw (by change b.base + n ≤ start; omega) cap
  let u := a.extend o d
  have e₁ := ha.rename (x := d) ho
  have left (i : Fin (16 + s)) : u.regs (h i) = d.regs (h i) :=
    Data.extend_regs_of_forall_ne a d (h i) (fun j => by fin_index [h, o])
  have right (i : Fin 5) : u.regs (source i) = a.regs (i.castAdd r) :=
    Data.extend_regs_of_eq ho a d _ _ rfl
  obtain ⟨v, e₂, vm, vt, vf⟩ := copyBank_exec (B := .standard) source target (target 0)
    (by fin_index [target, h]) (by fin_index [source, target, h, o]) w u
  have kept (i : Fin (16 + s)) (hi : ∀ j : Fin 5, target j ≠ h i) :
      v.regs (h i) = d.regs (h i) := (vf _ hi).trans (left i)
  have vr := e₂.bounded (e₁.bounded hb)
  have matrix : MatrixInput w mb T ((v.comap h).comap m) := by
    obtain ⟨hbase, hpitch, hconst⟩ := hregs.matrix
    apply matrixInput_of_stream T _ ((vr.comap h).comap m)
      ((kept _ (by fin_index [target, h, m])).trans hbase)
      ((kept _ (by fin_index [target, h, m])).trans hpitch)
      ⟨(kept _ (by fin_index [target, h, m])).trans hconst.1,
       (kept _ (by fin_index [target, h, m])).trans hconst.2.1,
       (kept _ (by fin_index [target, h, m])).trans hconst.2.2⟩
      (by simpa [Nat.pow_two] using hspace)
    · change Block.HoldsList start _ v.mem
      rw [vm]
      exact out.array
    · intro i
      exact (vt i).trans ((right i).trans (congrFun ends i))
  have hz : (v.comap h).regs ∘ (fun i : Fin 4 => (Fin.natAdd 12 i).castAdd s) =
      ![sb, sb + (2 + n) ^ 2, 0, 1] := funext fun i =>
    (kept _ (by fin_index [target, h])).trans (congrFun hregs.flow i)
  have hargs : ((v.comap h).comap (Fin.natAdd 16)).regs ∘ args =
      WordEncoding.encode (c, N.s.val) := funext fun i =>
    (kept _ (by fin_index [target, h])).trans (congrFun hregs.bfs i)
  have hfront := kept (Fin.natAdd 16 fr) (by fin_index [target, h])
  obtain ⟨z, e₃, hd, hbranch, hp, hf⟩ := run indep₁ indep₂ I mb sb (v.comap h) (vr.comap h)
    matrix hz hargs hwidth (hfront ▸ hregs.allocated)
  have frame (j : ℕ) (hj : j < mb) : z.mem j = d.mem j :=
    (hf _ (.inl hj)).trans ((congrFun vm j).trans
      (out.frame j (by omega) (.inl (by change j < start; omega))))
  refine ⟨z.extend h v, (e₁.seq (e₂.seq (e₃.rename hh))).mono ?_,
    fun i => (frame _ (by omega)).trans (hm i), frame, hd, hbranch, hp⟩
  · have hk : I.card ≤ n := by
      simpa [n] using (Finset.card_le_univ I)
    have hnk := Nat.mul_le_mul_left (20 * n + 1) hk
    change _ ≤ (Q₁ + Q₂) * (n - I.card) * (1 + I.card) + (C + 100) * (n + 3) ^ 2
    dsimp only [n] at *
    nlinarith only [hnk, Nat.zero_le b.length, sq_nonneg (b.length : ℤ)]


end Cslib.Algorithms.WordRAM.MatroidIntersection
