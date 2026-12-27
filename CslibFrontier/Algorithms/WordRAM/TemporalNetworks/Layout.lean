/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.TemporalNetworks.Setup
public import CslibFrontier.Algorithms.WordRAM.TemporalNetworks.SparseInstance
public import CslibFrontier.Algorithms.WordRAM.TemporalNetworks.Step
import CslibFrontier.Computability.WordRAM.InputArray
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.FinCases

/-!
# The memory of the upper-case checker

`layoutProg` writes the arrays that the rounds of the upper-case checker use, from the input words
of a `SparseInstance`.

## Main results

* `TemporalNetworks.layoutProg_spec`: the arrays hold the network, with the potential `0`.
* `TemporalNetworks.realizes_layoutProg`: the machine code.
-/

public section

namespace Cslib.Algorithms.WordRAM.TemporalNetworks

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.Algorithms.TemporalNetworks

/-- The number of ordinary edges in memory for `M` requirements. -/
@[expose] def numRecords (n m M : ℕ) : ℕ := M + 2 * (m * n)

/-- The places of the arrays for a run that starts at the address `base`. The heap and the distance
table come first. -/
@[expose] def placesAt (base n m M : ℕ) : Places :=
  let recs := base + 10 * n + 15
  let lowers := recs + 3 * numRecords n m M
  let pot := lowers + 3 * m
  let todo := pot + 3 * n
  let stack := todo + m
  let links := stack + 2 * m + 1
  ⟨recs, lowers, pot, pot + n, pot + 2 * n, todo, stack, links, links + 7 * m⟩

/-- The arguments of the loops: the address of the first array and the numbers of time-points, links
and requirements. -/
abbrev LayoutArgs := ℕ × ℕ × ℕ × ℕ

private def copyArgs : LayoutArgs → (ℕ × ℕ) × ℕ
  | (base, n, m, M) => ((4, (placesAt base n m M).recs), 3 * M)

private def intoArgs : LayoutArgs → (ℕ × ℕ × ℕ) × ℕ
  | (base, n, m, M) => ((4 + 3 * M + 1, (placesAt base n m M).recs + 3 * M, n), m)

private def startArgs : LayoutArgs → (ℕ × ℕ × ℕ) × ℕ
  | (base, n, m, M) => ((4 + 3 * M, (placesAt base n m M).recs + 3 * (M + m * n), n), m)

private def lowersArgs : LayoutArgs → (ℕ × ℕ) × ℕ
  | (base, n, m, M) => ((4 + 3 * M, (placesAt base n m M).lowers), m)

private def linksArgs : LayoutArgs → (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ
  | (base, n, m, M) => ((4 + 3 * M, (placesAt base n m M).links, (placesAt base n m M).recs + 3 * M,
      (placesAt base n m M).recs + 3 * (M + m * n), n), m)

private def marksArgs : LayoutArgs → (ℕ × ℕ × ℕ) × ℕ
  | (base, n, m, M) => ((4 + 3 * M, (placesAt base n m M).ends, (placesAt base n m M).todo), m)

/-- Write the arrays. -/
def layoutProg (x : LayoutArgs) : Memory.Prog Unit := do
  copyProg (copyArgs x)
  rowsProg (intoArgs x)
  rowsProg (startArgs x)
  lowersProg (lowersArgs x)
  linksProg (linksArgs x)
  marksProg (marksArgs x)

/-- What the machine code of `layoutProg` needs. -/
def layoutSafe (w : ℕ) (x : LayoutArgs) (s : Memory.State) : Prop :=
  let s₁ := (Memory.spec 0).clientState s (copyProg (copyArgs x))
  let s₂ := (Memory.spec 0).clientState s₁ (rowsProg (intoArgs x))
  let s₃ := (Memory.spec 0).clientState s₂ (rowsProg (startArgs x))
  let s₄ := (Memory.spec 0).clientState s₃ (lowersProg (lowersArgs x))
  let s₅ := (Memory.spec 0).clientState s₄ (linksProg (linksArgs x))
  let (base, n, m, M) := x
  Fits w ((placesAt base n m M).out + 4 * M + 20) ∧ copySafe w (copyArgs x) s ∧
    rowsSafe w (intoArgs x) s₁ ∧ rowsSafe w (startArgs x) s₂ ∧ lowersSafe w (lowersArgs x) s₃ ∧
    linksSafe w (linksArgs x) s₄ ∧ marksSafe w (marksArgs x) s₅

/-- Uniform `Realizes .exact` certificate for `layoutProg`. -/
theorem realizes_layoutProg :
    Realizes .exact layoutProg WordEncoding.encode (WordEncoding.encode (α := Unit)) layoutSafe
      (fun _ _ => 0) := by
  unfold layoutProg copyArgs intoArgs startArgs lowersArgs linksArgs marksArgs placesAt numRecords
  realize [realizes_copyProg, realizes_rowsProg, realizes_lowersProg, realizes_linksProg,
    realizes_marksProg]
  all_goals
    rcases d with ⟨base, n, m, M⟩
    obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
    first | exact h₁ | exact h₂ | exact h₃ | exact h₄ | exact h₅ | exact h₆ |
      (unfold placesAt numRecords at h₀; dsimp only at h₀ ⊢; exact h₀.of_le (by omega))

/-- The tables before the first round: the requirements, and rows without edges. -/
@[expose] def SparseInstance.tables (I : SparseInstance) : STNU.Tables I.n I.m :=
  .init I.reqs

/-- The rounds before the first one, from the potential `h`. -/
@[expose] def SparseInstance.start (I : SparseInstance) (h : Vector ℤ I.n) :
    STNU.Rounds I.n I.m ℤ :=
  ⟨store finProdFinEquiv fun p => I.net.req p.1 p.2, h, List.finRange I.m, []⟩

/-- **The layout.** From the input the program makes what `HoldsRound` asks for before the first
round, with the potential `0`, and it does not touch the heap and the distance table. -/
theorem layoutProg_spec (I : SparseInstance) {w base : ℕ} {s : Memory.State}
    (hbase : base = 3 * I.reqs.length + 4 * I.m + 4)
    (hs : s.mem = (Data.init I.encode : Data 0).mem) (hwf : Memory.WellFormed w s)
    (hf : (placesAt base I.n I.m I.reqs.length).out ≤ s.frontier)
    (hw : Fits w ((placesAt base I.n I.m I.reqs.length).out + 4 * I.reqs.length + 20))
    (hW : Fits w (4 * I.maxAbs + 4)) :
    let P := placesAt base I.n I.m I.reqs.length
    let x := (base, I.n, I.m, I.reqs.length)
    layoutSafe w x s ∧ Memory.FramedTriple w s (layoutProg x)
      (6 * I.reqs.length + 6 * (I.m * I.n) + 22 * I.m) (Set.Ici P.recs) fun _ t =>
        t.frontier = s.frontier ∧
          HoldsRound P I.net I.tables (I.start (Vector.replicate I.n 0)) t.mem := by
  intro P x
  set M := I.reqs.length with hM
  have hmn : 0 ≤ I.m * I.n := Nat.zero_le _
  -- The places.
  obtain ⟨p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉⟩ : P.recs = base + 10 * I.n + 15 ∧
      P.lowers = P.recs + 3 * (M + 2 * (I.m * I.n)) ∧ P.pot = P.lowers + 3 * I.m ∧
      P.single = P.pot + I.n ∧ P.ends = P.pot + 2 * I.n ∧ P.todo = P.pot + 3 * I.n ∧
      P.stack = P.todo + I.m ∧ P.links = P.stack + 2 * I.m + 1 ∧ P.out = P.links + 7 * I.m :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  change P.out ≤ _ at hf
  change Fits w (P.out + _ + _) at hw
  have h1 : Fits w 1 := hw.of_le (by omega)
  -- The input.
  have hzero {a : ℕ} (ha : base ≤ a) : s.mem a = 0 := by
    rw [hs]; exact Data.init_mem_of_length_lt (by rw [I.length_encode]; omega)
  have hreq {i : ℕ} (hi : i < M) (j : Fin 3) : s.mem (4 + (3 * i + j)) =
      recordWords (I.reqs[i].1, I.reqs[i].2.1, (I.reqs[i].2.2 : WithTop ℤ)) j := by
    rw [hs, ← Nat.add_assoc, I.init_req hi j]
    fin_cases j <;> rfl
  have hlink (k : Fin I.m) (j : Fin 4) := (congrFun hs _).trans (I.init_link (r := 0) k j)
  have ha {k : ℕ} (hk : k < I.m) : s.mem (4 + 3 * M + 4 * k) = I.act ⟨k, hk⟩ := hlink ⟨k, hk⟩ 0
  have hb {k : ℕ} (hk : k < I.m) : s.mem (4 + 3 * M + 4 * k + 1) = I.tgt ⟨k, hk⟩ :=
    hlink ⟨k, hk⟩ 1
  have hl {k : ℕ} (hk : k < I.m) : s.mem (4 + 3 * M + 4 * k + 2) =
      Signed.encode (I.lower ⟨k, hk⟩) := hlink ⟨k, hk⟩ 2
  have hu {k : ℕ} (hk : k < I.m) : s.mem (4 + 3 * M + 4 * k + 3) =
      Signed.encode (I.upper ⟨k, hk⟩) := hlink ⟨k, hk⟩ 3
  -- The loops, one after the other.
  obtain ⟨safe₁, T₁⟩ := copyProg_spec (src := 4) (dst := P.recs) (count := 3 * M) hwf (by omega)
    (by omega)
  obtain ⟨_, s₁, -, e₁, T₁, m₁, ⟨⟨f₁, q₁⟩, w₁⟩⟩ := (T₁.wellFormed hwf).exists_eq
  have k₁ (a : ℕ) (ha : a < s.frontier) (h : a < P.recs ∨ P.recs + 3 * M ≤ a) :
      s₁.mem a = s.mem a := m₁.2 a ha (by rw [Set.mem_Ico]; omega)
  obtain ⟨safe₂, T₂⟩ := rowsProg_spec (src := 4 + 3 * M + 1) (dst := P.recs + 3 * M) (n := I.n)
    (m := I.m) w₁ (by omega) (by omega) h1
  obtain ⟨_, s₂, -, e₂, T₂, m₂, ⟨⟨f₂, q₂⟩, w₂⟩⟩ := (T₂.wellFormed w₁).exists_eq
  have k₂ (a : ℕ) (ha : a < s.frontier) (h : a < P.recs + 3 * M ∨
      P.recs + 3 * M + 3 * (I.m * I.n) ≤ a) :
      s₂.mem a = s₁.mem a := m₂.2 a (by omega) (by rw [Set.mem_Ico]; omega)
  obtain ⟨safe₃, T₃⟩ := rowsProg_spec (src := 4 + 3 * M) (dst := P.recs + 3 * (M + I.m * I.n))
    (n := I.n) (m := I.m) w₂ (by omega) (by omega) h1
  obtain ⟨_, s₃, -, e₃, T₃, m₃, ⟨⟨f₃, q₃⟩, w₃⟩⟩ := (T₃.wellFormed w₂).exists_eq
  have k₃ (a : ℕ) (ha : a < s.frontier) (h : a < P.recs + 3 * (M + I.m * I.n) ∨ P.lowers ≤ a) :
      s₃.mem a = s₂.mem a := m₃.2 a (by omega) (by rw [Set.mem_Ico]; omega)
  obtain ⟨safe₄, T₄⟩ := lowersProg_spec (src := 4 + 3 * M) (dst := P.lowers) (m := I.m) w₃
    (by omega) (by omega)
  obtain ⟨_, s₄, -, e₄, T₄, m₄, ⟨⟨f₄, q₄⟩, w₄⟩⟩ := (T₄.wellFormed w₃).exists_eq
  have k₄ (a : ℕ) (ha : a < s.frontier) (h : a < P.lowers ∨ P.pot ≤ a) :
      s₄.mem a = s₃.mem a := m₄.2 a (by omega) (by rw [Set.mem_Ico]; omega)
  have low₃ (a : ℕ) (h : a < P.recs) : s₃.mem a = s.mem a := by
    rw [k₃ a (by omega) (by omega), k₂ a (by omega) (by omega), k₁ a (by omega) (by omega)]
  have low₄ (a : ℕ) (h : a < P.recs) : s₄.mem a = s.mem a := by
    rw [k₄ a (by omega) (by omega), low₃ a h]
  let l (k : ℕ) : ℤ := if hk : k < I.m then I.lower ⟨k, hk⟩ else 0
  let u (k : ℕ) : ℤ := if hk : k < I.m then I.upper ⟨k, hk⟩ else 0
  obtain ⟨safe₅, T₅⟩ := linksProg_spec (src := 4 + 3 * M) (dst := P.links)
    (into := P.recs + 3 * M) (start := P.recs + 3 * (M + I.m * I.n)) (n := I.n) (m := I.m)
    (W := I.maxAbs) (l := l) (u := u) w₄ (by omega) (by omega) (hw.of_le (by omega))
    (hw.of_le (by omega))
    (fun k hk => by
      rw [low₄ _ (by omega), hl hk]; simp only [l, dite_eq_left hk]
      exact ⟨trivial, I.natAbs_lower_le _⟩)
    (fun k hk => by
      rw [low₄ _ (by omega), hu hk]; simp only [u, dite_eq_left hk]
      exact ⟨trivial, I.natAbs_upper_le _⟩) hW
  obtain ⟨_, s₅, -, e₅, T₅, m₅, ⟨f₅, q₅⟩⟩ := T₅.exists_eq
  have k₅ (a : ℕ) (ha : a < P.links) : s₅.mem a = s₄.mem a :=
    m₅.2 a (by omega) (by rw [Set.mem_Ico]; omega)
  have high₅ (a : ℕ) (h : P.pot ≤ a) (h' : a < P.links) : s₅.mem a = 0 := by
    rw [k₅ a h', k₄ a (by omega) (by omega), k₃ a (by omega) (by omega), k₂ a (by omega) (by omega),
      k₁ a (by omega) (by omega), hzero (by omega)]
  have htgt₅ {k : ℕ} (hk : k < I.m) : s₅.mem (4 + 3 * M + 4 * k + 1) = I.tgt ⟨k, hk⟩ := by
    rw [k₅ _ (by omega), low₄ _ (by omega), hb hk]
  obtain ⟨safe₆, T₆⟩ := marksProg_spec (w := w) (s := s₅) (src := 4 + 3 * M) (ends := P.ends)
    (todo := P.todo) (n := I.n) (m := I.m) (by omega) (by omega) (by omega) h1
    (fun q hq => high₅ _ (by omega) (by omega))
    (fun k hk => by rw [htgt₅ hk]; exact (I.tgt ⟨k, hk⟩).isLt)
  obtain ⟨_, s₆, -, e₆, T₆, m₆, ⟨f₆, q₆, q₇⟩⟩ := T₆.exists_eq
  have k₆ (a : ℕ) (ha : a < s.frontier) (h : a < P.ends ∨ P.stack ≤ a) :
      s₆.mem a = s₅.mem a := m₆.2 a (by omega) (by rw [Set.mem_Ico]; omega)
  refine ⟨?_, ?_⟩
  · dsimp only [layoutSafe, x]
    rw [show (Memory.spec 0).clientState s (copyProg (copyArgs (base, I.n, I.m, M))) = s₁ from e₁,
      show (Memory.spec 0).clientState s₁ (rowsProg (intoArgs (base, I.n, I.m, M))) = s₂ from e₂,
      show (Memory.spec 0).clientState s₂ (rowsProg (startArgs (base, I.n, I.m, M))) = s₃ from e₃,
      show (Memory.spec 0).clientState s₃ (lowersProg (lowersArgs (base, I.n, I.m, M))) = s₄ from
        e₄,
      show (Memory.spec 0).clientState s₄ (linksProg (linksArgs (base, I.n, I.m, M))) = s₅ from e₅]
    exact ⟨hw, safe₁, safe₂, safe₃, safe₄, safe₅, safe₆⟩
  -- The six regions do not meet, so each array keeps what its loop wrote.
  · unfold layoutProg
    have mono {p : Memory.Prog Unit} {a b : Memory.State} {c lo hi : ℕ}
        {u : Unit} (T : Memory.FramedTriple w a p c (Set.Ico lo hi) fun r t => r = u ∧ t = b)
        (h : P.recs ≤ lo) :
        Memory.FramedTriple w a p c (Set.Ici P.recs) fun _ t => t = b :=
      (T.frame_mono fun y hy => h.trans hy.1).mono le_rfl fun _ _ h => h.2
    refine Memory.FramedTriple.mono (c := 2 * (3 * M) + ((3 * I.n + 1) * I.m +
      ((3 * I.n + 1) * I.m + (6 * I.m + (11 * I.m + 3 * I.m))))) ?_ (by
        rw [show (3 * I.n + 1) * I.m = 3 * (I.m * I.n) + I.m by ring]; omega) fun _ _ => id
    refine .bind_same ((mono T₁ le_rfl).mono le_rfl fun _ t ht => ?_)
    rw [ht]
    refine .bind_same ((mono T₂ (by omega)).mono le_rfl fun _ t ht => ?_)
    rw [ht]
    refine .bind_same ((mono T₃ (by omega)).mono le_rfl fun _ t ht => ?_)
    rw [ht]
    refine .bind_same ((mono T₄ (by omega)).mono le_rfl fun _ t ht => ?_)
    rw [ht]
    refine .bind_same ((mono T₅ (by omega)).mono le_rfl fun _ t ht => ?_)
    rw [ht]
    refine (mono T₆ (by omega)).mono le_rfl fun _ t ht => ?_
    rw [ht]
    refine ⟨by omega, ?_⟩
    have rows (j : Fin I.m) (p : Fin I.n) : j * I.n + p < I.m * I.n := by
      have : (j + 1) * I.n ≤ I.m * I.n := Nat.mul_le_mul_right _ j.isLt
      have := p.isLt
      rw [Nat.succ_mul] at *
      omega
    have h₆₃ (a : ℕ) (h : a < P.lowers) : s₆.mem a = s₃.mem a := by
      rw [k₆ a (by omega) (by omega), k₅ a (by omega), k₄ a (by omega) (by omega)]
    refine ⟨?_, ?_, fun p => ?_, fun q => ?_, fun q => ?_, fun k i => ?_, ?_, fun i hi => ?_⟩
    · unfold STNU.Tables.records SparseInstance.tables STNU.Tables.init
      dsimp only
      rw [List.map_append, List.map_append, HoldsRecords.append_iff, HoldsRecords.append_iff,
        holdsRecords_rows_iff, holdsRecords_rows_iff]
      refine ⟨⟨fun i hi j => ?_, fun j p i => ?_⟩, fun j p i => ?_⟩
      · have hi' : i < M := by simpa using hi
        have := j.isLt
        rw [h₆₃ _ (by omega), k₃ _ (by omega) (by omega), k₂ _ (by omega) (by omega), Nat.add_assoc,
          q₁ _ (by omega), hreq hi' j]
        simp only [List.getElem_map]
      · have hjp := rows j p
        have := i.isLt
        obtain ⟨c₀, c₁, c₂⟩ := q₂ j j.isLt p p.isLt
        rw [k₁ _ (by omega) (by omega), show 4 + 3 * M + 1 + 4 * (j : ℕ) = 4 + 3 * M + 4 * j + 1 by
          omega, hb j.isLt] at c₁
        rw [List.length_map, List.length_map, h₆₃ _ (by omega), k₃ _ (by omega) (by omega)]
        fin_cases i
        exacts [c₀, c₁, c₂]
      · have hjp := rows j p
        have := i.isLt
        obtain ⟨c₀, c₁, c₂⟩ := q₃ j j.isLt p p.isLt
        rw [k₂ _ (by omega) (by omega), k₁ _ (by omega) (by omega), ha j.isLt] at c₁
        simp only [List.length_append, List.length_map, List.length_flatMap, List.length_finRange,
          List.map_const', List.sum_replicate_nat]
        rw [h₆₃ _ (by omega)]
        fin_cases i
        exacts [c₀, c₁, c₂]
    · intro k hk i
      have hk' : k < I.m := by simpa [STNU.lowerRecords] using hk
      have := i.isLt
      obtain ⟨c₀, c₁, c₂⟩ := q₄ k hk'
      rw [low₃ _ (by omega), ha hk'] at c₀
      rw [low₃ _ (by omega), hb hk'] at c₁
      rw [low₃ _ (by omega), hl hk'] at c₂
      rw [k₆ _ (by omega) (by omega), k₅ _ (by omega)]
      have hrec : I.net.lowerRecords[k]'(by simpa using hk) =
          (I.act ⟨k, hk'⟩, I.tgt ⟨k, hk'⟩, (I.lower ⟨k, hk'⟩ : WithTop ℤ)) := by
        simp [STNU.lowerRecords, SparseInstance.net]
      rw [List.getElem_map, hrec]
      fin_cases i
      exacts [c₀, c₁, c₂]
    · have := p.isLt
      rw [k₆ _ (by omega) (by omega), high₅ _ (by omega) (by omega)]
      simpa [SparseInstance.start] using (Signed.encode_natCast_eq_add_self 0).symm
    · have := q.isLt
      rw [k₆ _ (by omega) (by omega), high₅ _ (by omega) (by omega)]
    · rw [q₆ q q.isLt]
      refine ⟨fun h j hj => h j j.isLt ?_, fun h k hk hkq => h ⟨k, hk⟩ (Fin.ext ?_)⟩
      · rw [htgt₅ j.isLt, ← hj]; rfl
      · rw [← hkq, htgt₅ hk]; rfl
    · have := i.isLt
      have := k.isLt
      rw [k₆ _ (by omega) (by omega), q₅ k k.isLt i, low₄ _ (by omega), low₄ _ (by omega),
        ha k.isLt, hb k.isLt]
      simp only [l, u, dite_eq_left k.isLt]
      fin_cases i <;>
        first | rfl | (simp [linkWords, SparseInstance.tables, STNU.Tables.init]; ring)
    · refine (List.filter_eq_self.mpr fun j _ => ?_).symm
      simp [q₇ j j.isLt]
    · simp [SparseInstance.start] at hi

end Cslib.Algorithms.WordRAM.TemporalNetworks
