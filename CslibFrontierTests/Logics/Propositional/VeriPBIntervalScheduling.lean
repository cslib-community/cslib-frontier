/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

-- `import all` (from the former `*Decide` tests): the kernel evaluates `certify` and its private
-- helpers whose bodies are not exposed.
import all CslibFrontier.Logics.Propositional.PseudoBoolean.IntervalScheduling
import all CslibFrontier.Logics.Propositional.PseudoBoolean.LongestPath
import CslibFrontier.Logics.Propositional.PseudoBoolean.Print
import CslibFrontier.Logics.Propositional.PseudoBoolean.Text
import CslibFrontierTests.Logics.Propositional.VeriPBProofText
import Mathlib.Data.Fin.VecNotation
meta import CslibFrontier.Logics.Propositional.PseudoBoolean.IntervalScheduling
meta import CslibFrontier.Logics.Propositional.PseudoBoolean.LongestPath
meta import CslibFrontier.Logics.Propositional.PseudoBoolean.Print
meta import CslibFrontier.Logics.Propositional.PseudoBoolean.Text
meta import CslibFrontierTests.Logics.Propositional.VeriPBProofText

/-! # Tests for VeriPB certified weighted interval scheduling and longest-path dynamic programs -/

set_option linter.hashCommand false
set_option linter.privateModule false

/-! ## Logics/Propositional/VeriPBIntervalScheduling.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.VeriPBIntervalScheduling

open Cslib.Logic.PL Cslib.Logic.PL.VeriPB Cslib.Logic.PL.VeriPB.Graph
  Cslib.Logic.PL.VeriPB.IntervalScheduling
open CslibFrontierTests.Logics.Propositional.VeriPBProofText

/-! ### The theorems for an ordinary client -/

/-- Acceptance of the proof of the dynamic program gives the optimum. -/
example {n : ℕ} (a f v : Fin n → ℕ)
    (h : checkRed (cliqueConstraints (compat a f)) (some (negProfit v)) (certify a f v).proof =
      true) (S : Finset (Fin n))
    (hS : (S : Set (Fin n)).Pairwise fun i j => min (f i) (f j) ≤ max (a i) (a j)) :
    ∑ i ∈ S, v i ≤ (certify a f v).optimum :=
  (isGreatest_of_checkRed_certify h).2 ⟨S, hS, rfl⟩

/-- The encoding on an instance: `[0, 3)` and `[2, 5)` overlap, `[0, 3)` and `[3, 6)` do not, and
the empty `[4, 4)` overlaps nothing. -/
example : ¬ (compat ![0, 2, 3, 4] ![3, 5, 6, 4]).Adj 0 1 ∧
    (compat ![0, 2, 3, 4] ![3, 5, 6, 4]).Adj 0 2 ∧
    (compat ![0, 2, 3, 4] ![3, 5, 6, 4]).Adj 1 3 := by
  decide

/-! ### Evaluated runs -/

/-- The instance of the starts `as`, the finishes `fs` and the values `vs`. -/
def inst (as fs vs : List ℕ) : (Fin as.length → ℕ) × (Fin as.length → ℕ) × (Fin as.length → ℕ) :=
  (fun i => as.getD i 0, fun i => fs.getD i 0, fun i => vs.getD i 0)

/-- The largest value of a set of pairwise disjoint intervals, by brute force over all sets. -/
def brute (as fs vs : List ℕ) : ℕ :=
  let n := as.length
  (List.range (2 ^ n)).foldl (fun b mask =>
    let S := (List.range n).filter mask.testBit
    if S.all fun i => S.all fun j => i == j ||
        decide (min (fs.getD i 0) (fs.getD j 0) ≤ max (as.getD i 0) (as.getD j 0))
    then max b (S.map (vs.getD · 0)).sum else b) 0

/-- Run the dynamic program: its optimum, and whether the checker accepts its proof. -/
def run (as fs vs : List ℕ) : ℕ × Bool :=
  let (a, f, v) := inst as fs vs
  let c := certify a f v
  (c.optimum, checkRed (cliqueConstraints (compat a f)) (some (negProfit v)) c.proof)

/-- The run is accepted and agrees with the brute force. -/
def agrees (as fs vs : List ℕ) : Bool :=
  let (k, ok) := run as fs vs
  ok && k == brute as fs vs

/-- The proof of the dynamic program with its conclusion changed to the optimum `k + d`. -/
def shifted (as fs vs : List ℕ) (d : ℤ) : Bool :=
  let (a, f, v) := inst as fs vs
  let c := certify a f v
  match c.proof.conclusion with
  | .bounds _ q _ _ =>
    checkRed (cliqueConstraints (compat a f)) (some (negProfit v))
      ⟨c.proof.steps, .bounds (some (-(c.optimum + d))) q (some (-(c.optimum + d))) none⟩
  | _ => false

#guard run [] [] [] == (0, true)
#guard agrees [0] [3] [5]
#guard agrees [0, 1, 3, 2] [3, 4, 6, 5] [5, 1, 8, 4]
-- Nested, identical and touching intervals.
#guard agrees [0, 1, 2, 0, 0] [10, 9, 3, 10, 2] [7, 3, 2, 7, 1]
#guard agrees [0, 2, 4, 6] [2, 4, 6, 8] [1, 2, 3, 4]
-- Empty and inverted intervals, which overlap nothing, and zero values.
#guard agrees [2, 5, 0, 3, 7] [2, 5, 4, 7, 1] [3, 4, 2, 6, 5]
#guard agrees [0, 1, 2] [5, 6, 7] [0, 0, 0]
#guard agrees [1, 3, 0, 4, 3, 5, 6, 8] [4, 5, 6, 7, 9, 9, 10, 11] [3, 2, 4, 1, 5, 2, 3, 4]

-- A wrong optimum is rejected, above or below the true one.
#guard !shifted [0, 1, 3, 2] [3, 4, 6, 5] [5, 1, 8, 4] 1
#guard !shifted [0, 1, 3, 2] [3, 4, 6, 5] [5, 1, 8, 4] (-1)
#guard shifted [0, 1, 3, 2] [3, 4, 6, 5] [5, 1, 8, 4] 0

/-- A linear congruential generator. -/
def lcg (s : ℕ) : ℕ := (s * 1103515245 + 12345) % 2147483648

/-- `m` random intervals from the seed `s`: starts in `[0, 20)`, lengths in `[0, 8)` and values in
`[0, 10)`. -/
def randIntervals (s m : ℕ) : List ℕ × List ℕ × List ℕ :=
  let (_, as, fs, vs) := (List.range m).foldl (fun (s, as, fs, vs) _ =>
    let s₁ := lcg s
    let s₂ := lcg s₁
    let s₃ := lcg s₂
    let a := s₁ / 65536 % 20
    (s₃, a :: as, (a + s₂ / 65536 % 8) :: fs, (s₃ / 65536 % 10) :: vs)) (s, [], [], [])
  (as, fs, vs)

#guard (List.range 40).all fun s =>
  let (as, fs, vs) := randIntervals s (s % 12)
  agrees as fs vs

#guard let (as, fs, vs) := randIntervals 7 24; (run as fs vs).2

/-! ### Kernel text -/

/-- The instance as OPB text, by the library's printer. -/
def opbText (as fs vs : List ℕ) : String :=
  let (a, f, v) := inst as fs vs
  Text.printOPB ⟨cliqueConstraints (compat a f), some (negProfit v), none⟩

/-- The text front end accepts the printed proof against the printed instance, with the
conclusion of the dynamic program. -/
def textAgrees (as fs vs : List ℕ) : Bool :=
  let (a, f, v) := inst as fs vs
  let c := certify a f v
  Text.checkOPB (opbText as fs vs) (pbpText (cliqueConstraints (compat a f)).length c.proof) ==
    some c.proof.conclusion

/-- The instances whose texts were checked by VeriPB and CakePB. -/
def printCases : List (List ℕ × List ℕ × List ℕ) :=
  [([], [], []), ([0, 1, 3, 2], [3, 4, 6, 5], [5, 1, 8, 4]),
    ([0, 1, 2, 0, 0], [10, 9, 3, 10, 2], [7, 3, 2, 7, 1]),
    ([2, 5, 0, 3, 7], [2, 5, 4, 7, 1], [3, 4, 2, 6, 5]),
    ([1, 3, 0, 4, 3, 5, 6, 8], [4, 5, 6, 7, 9, 9, 10, 11], [3, 2, 4, 1, 5, 2, 3, 4]),
    randIntervals 7 24]

#guard printCases.all fun (as, fs, vs) => textAgrees as fs vs

end CslibFrontierTests.Logics.Propositional.VeriPBIntervalScheduling
end

/-! ## Logics/Propositional/VeriPBIntervalSchedulingDecide.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.VeriPBIntervalSchedulingDecide

open Cslib.Logic.PL.VeriPB Cslib.Logic.PL.VeriPB.Graph
  Cslib.Logic.PL.VeriPB.IntervalScheduling

/-- The starts. -/
def a : Fin 5 → ℕ := ![0, 1, 3, 2, 4]

/-- The finishes: `[0, 3)`, `[1, 4)`, `[3, 6)`, `[2, 5)` and the empty `[4, 4)`. -/
def f : Fin 5 → ℕ := ![3, 4, 6, 5, 4]

/-- The values. -/
def v : Fin 5 → ℕ := ![5, 1, 8, 4, 0]

/-- The checker accepts the proof of the dynamic program. -/
theorem accepted :
    checkRed (cliqueConstraints (compat a f)) (some (negProfit v)) (certify a f v).proof =
      true := by
  decide +kernel

theorem optimum_eq : (certify a f v).optimum = 13 := by decide +kernel

/-- **The optimum is `13`**: `[0, 3)` and `[3, 6)`, and no better set of disjoint intervals. -/
theorem isGreatest :
    IsGreatest ((fun S : Finset (Fin 5) => ∑ i ∈ S, v i) ''
      {S : Finset (Fin 5) |
        (S : Set (Fin 5)).Pairwise fun i j => min (f i) (f j) ≤ max (a i) (a j)}) 13 :=
  optimum_eq ▸ isGreatest_of_checkRed_certify accepted

/-- With no intervals, the optimum is `0`. -/
example : checkRed (cliqueConstraints (compat ![] ![])) (some (negProfit ![]))
    (certify ![] ![] ![]).proof = true ∧ (certify ![] ![] ![]).optimum = 0 := by
  decide +kernel

end CslibFrontierTests.Logics.Propositional.VeriPBIntervalSchedulingDecide
end

/-! ## Logics/Propositional/VeriPBLongestPath.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.VeriPBLongestPath

open Cslib.Logic.PL Cslib.Logic.PL.VeriPB Cslib.Logic.PL.VeriPB.LongestPath
open CslibFrontierTests.Logics.Propositional.VeriPBProofText

/-! ### The theorems for an ordinary client -/

/-- Acceptance of the proof of the dynamic program on an acyclic graph bounds every walk. -/
example {m n : ℕ} (src dst : Fin n → Fin m) (c : Fin n → ℕ) (s t : Fin m)
    (hG : Relation.Acyclic fun u v => ∃ e, src e = u ∧ dst e = v)
    (h : checkRed (formula src dst s t) (some (negProfit c)) (certify src dst c s t).proof = true)
    (k : ℕ) (hk : (certify src dst c s t).optimum = some k) (l : List (Fin n))
    (hl : IsWalk src dst s l t) : (l.map c).sum ≤ k :=
  ((isGreatest_of_checkRed_certify hG h).1 k hk).2 ⟨l, hl, rfl⟩

/-- The sources of the edges `0 → 1` and `1 → 2`. -/
def src₀ : Fin 2 → Fin 3 := ![0, 1]

/-- The targets of the edges. -/
def dst₀ : Fin 2 → Fin 3 := ![1, 2]

/-- The encoding on an instance: choosing both edges satisfies flow conservation from `0` to `2`,
and choosing the first alone does not. -/
example : (∀ c ∈ formula src₀ dst₀ 0 2, c.Holds fun v => v == 0 || v == 1) ∧
    ¬ ∀ c ∈ formula src₀ dst₀ 0 2, c.Holds fun v => v == 0 := by
  decide

/-! ### Evaluated runs -/

/-- The graph on the vertices `Fin (m + 1)` with the edges `es`, as triples of a source, a target
and a length. -/
def inst (m : ℕ) (es : List (ℕ × ℕ × ℕ)) :
    (Fin es.length → Fin (m + 1)) × (Fin es.length → Fin (m + 1)) × (Fin es.length → ℕ) :=
  (fun e => Fin.ofNat _ (es.getD e (0, 0, 0)).1, fun e => Fin.ofNat _ (es.getD e (0, 0, 0)).2.1,
    fun e => (es.getD e (0, 0, 0)).2.2)

/-- The longest walk from `v` to `t` of at most `fuel` edges, by brute force over all walks. -/
def brute (es : List (ℕ × ℕ × ℕ)) (t : ℕ) : ℕ → ℕ → Option ℕ
  | 0, v => if v = t then some 0 else none
  | fuel + 1, v =>
    (es.filter (·.1 == v)).foldl (fun b e => match brute es t fuel e.2.1, b with
      | some d, some d' => some (max (d + e.2.2) d')
      | some d, none => some (d + e.2.2)
      | none, _ => b) (if v = t then some 0 else none)

/-- Run the dynamic program from `s` to `t`: its optimum, and whether the checker accepts its
proof. -/
def run (m : ℕ) (es : List (ℕ × ℕ × ℕ)) (s t : ℕ) : Option ℕ × Bool :=
  let (src, dst, c) := inst m es
  let cert := certify src dst c (Fin.ofNat _ s) (Fin.ofNat _ t)
  (cert.optimum,
    checkRed (formula src dst (Fin.ofNat _ s) (Fin.ofNat _ t)) (some (negProfit c)) cert.proof)

/-- The run is accepted and agrees with the brute force, for a DAG on `m + 1` vertices. -/
def agrees (m : ℕ) (es : List (ℕ × ℕ × ℕ)) (s t : ℕ) : Bool :=
  let (k, ok) := run m es s t
  ok && k == brute es t (m + 1) s

/-- The proof of the dynamic program with its conclusion changed to the optimum `k + d`. -/
def shifted (m : ℕ) (es : List (ℕ × ℕ × ℕ)) (s t : ℕ) (d : ℤ) : Bool :=
  let (src, dst, c) := inst m es
  let cert := certify src dst c (Fin.ofNat _ s) (Fin.ofNat _ t)
  match cert.proof.conclusion, cert.optimum with
  | .bounds _ q _ _, some k =>
    checkRed (formula src dst (Fin.ofNat _ s) (Fin.ofNat _ t)) (some (negProfit c))
      ⟨cert.proof.steps, .bounds (some (-(k + d))) q (some (-(k + d))) none⟩
  | _, _ => false

/-- A DAG whose numbering is not a topological order: `0` comes before `1` and `5` after `4`. -/
def g₁ : List (ℕ × ℕ × ℕ) := [(1, 2, 2), (2, 4, 3), (1, 3, 4), (3, 4, 1), (0, 1, 9), (4, 5, 1),
  (2, 3, 0), (1, 4, 3), (1, 4, 5)]

#guard run 0 [] 0 0 == (some 0, true)
#guard agrees 1 [] 0 1
#guard agrees 5 g₁ 1 4
#guard agrees 5 g₁ 0 5
#guard agrees 5 g₁ 2 2
#guard agrees 5 g₁ 4 1
#guard agrees 5 g₁ 3 0
#guard run 5 g₁ 4 1 == (none, true)

-- A wrong optimum is rejected, above or below the true one.
#guard !shifted 5 g₁ 1 4 1
#guard !shifted 5 g₁ 1 4 (-1)
#guard shifted 5 g₁ 1 4 0

-- On a graph with the cycle `0 → 4 → 1 → 0` the proof is rejected.
#guard !(run 4 [(3, 1, 2), (1, 0, 3), (3, 2, 4), (2, 0, 1), (1, 2, 5), (0, 4, 2), (4, 1, 7)]
  3 0).2

/-- A linear congruential generator. -/
def lcg (s : ℕ) : ℕ := (s * 1103515245 + 12345) % 2147483648

/-- A random DAG on `m + 1` vertices with `k` edges of lengths in `[0, 10)`, from the seed `s`:
each edge goes forward in the random order `π`, and the vertices are labelled by `π` so that the
numbering is not that order. -/
def randDag (s m k : ℕ) : List (ℕ × ℕ × ℕ) :=
  let π := (List.range (m + 1)).map fun i => (i * 5 + s) % (m + 1)
  let π := if π.Nodup then π else List.range (m + 1)
  ((List.range k).foldl (fun (s, es) _ =>
    let s₁ := lcg s
    let s₂ := lcg s₁
    let s₃ := lcg s₂
    let i := s₁ / 65536 % (m + 1)
    let j := s₂ / 65536 % (m + 1)
    if i = j then (s₃, es)
    else (s₃, (π.getD (min i j) 0, π.getD (max i j) 0, s₃ / 65536 % 10) :: es)) (s, [])).2

#guard (List.range 40).all fun s =>
  let m := s % 8
  agrees m (randDag s m (2 * m + 3)) (s % (m + 1)) (s * 3 % (m + 1))

/-! ### Kernel text -/

/-- The instance as OPB text, by the library's printer. -/
def opbText (m : ℕ) (es : List (ℕ × ℕ × ℕ)) (s t : ℕ) : String :=
  let (src, dst, c) := inst m es
  Text.printOPB ⟨formula src dst (Fin.ofNat _ s) (Fin.ofNat _ t), some (negProfit c), none⟩

/-- The text front end accepts the printed proof against the printed instance, with the
conclusion of the dynamic program. -/
def textAgrees (m : ℕ) (es : List (ℕ × ℕ × ℕ)) (s t : ℕ) : Bool :=
  let (src, dst, c) := inst m es
  let cert := certify src dst c (Fin.ofNat _ s) (Fin.ofNat _ t)
  Text.checkOPB (opbText m es s t) (pbpText (2 * (m + 1)) cert.proof) ==
    some cert.proof.conclusion

/-- The instances whose texts were checked by VeriPB and CakePB. -/
def printCases : List (ℕ × List (ℕ × ℕ × ℕ) × ℕ × ℕ) :=
  [(0, [], 0, 0), (1, [], 0, 1), (5, g₁, 1, 4), (5, g₁, 0, 5), (5, g₁, 2, 2), (5, g₁, 4, 1),
    (7, randDag 3 7 17, 3, 1), (7, randDag 11 7 17, 3, 1)]

#guard printCases.all fun (m, es, s, t) => textAgrees m es s t

end CslibFrontierTests.Logics.Propositional.VeriPBLongestPath
end

/-! ## Logics/Propositional/VeriPBLongestPathDecide.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.VeriPBLongestPathDecide

open Cslib.Logic.PL.VeriPB Cslib.Logic.PL.VeriPB.LongestPath

/-- The sources of the edges `3 → 1`, `1 → 0`, `3 → 2`, `2 → 0`, `1 → 2`, `1 → 4` and `4 → 2`. -/
def src : Fin 7 → Fin 5 := ![3, 1, 3, 2, 1, 1, 4]

/-- The targets of the edges. -/
def dst : Fin 7 → Fin 5 := ![1, 0, 2, 0, 2, 4, 2]

/-- The lengths of the edges. -/
def c : Fin 7 → ℕ := ![2, 3, 4, 1, 5, 2, 7]

/-- The graph is acyclic: positions in the order `3, 1, 4, 2, 0` increase along every edge. -/
theorem acyclic : Relation.Acyclic fun u v => ∃ e, src e = u ∧ dst e = v := by
  have hstep : ∀ e, (![4, 1, 3, 0, 2] (src e) : ℕ) < ![4, 1, 3, 0, 2] (dst e) := by decide
  have key : ∀ u v, Relation.TransGen (fun u v => ∃ e, src e = u ∧ dst e = v) u v →
      (![4, 1, 3, 0, 2] u : ℕ) < ![4, 1, 3, 0, 2] v := by
    intro u v h
    induction h with
    | single h => obtain ⟨e, rfl, rfl⟩ := h; exact hstep e
    | tail _ h ih => obtain ⟨e, rfl, rfl⟩ := h; exact ih.trans (hstep e)
  exact ⟨fun v h => lt_irrefl _ (key v v h)⟩

/-- The checker accepts the proof of the dynamic program from `3` to `0`. -/
theorem accepted :
    checkRed (formula src dst 3 0) (some (negProfit c)) (certify src dst c 3 0).proof = true := by
  decide +kernel

theorem optimum_eq : (certify src dst c 3 0).optimum = some 12 := by decide +kernel

/-- **The longest walk from `3` to `0` has length `12`**: `3 → 1 → 4 → 2 → 0`. -/
theorem isGreatest :
    IsGreatest ((fun l => (l.map c).sum) '' {l | IsWalk src dst 3 l 0}) 12 :=
  (isGreatest_of_checkRed_certify acyclic accepted).1 12 optimum_eq

/-- **There is no walk from `4` to `1`.** -/
theorem no_walk (l : List (Fin 7)) : ¬ IsWalk src dst 4 l 1 :=
  (isGreatest_of_checkRed_certify (c := c) acyclic (by decide +kernel)).2 (by decide +kernel) l

end CslibFrontierTests.Logics.Propositional.VeriPBLongestPathDecide
end
