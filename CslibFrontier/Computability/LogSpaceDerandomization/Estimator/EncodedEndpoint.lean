/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.CallData
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.MatrixFacts

/-!
# Descriptor endpoints from stored data

`Desc.encodedEndpoint` computes the endpoint of the term of a descriptor on natural-number
representatives, from the stored task, environment and cursor. An exact descriptor follows an
outgoing base port. A recursive descriptor asks a lookup for the positions of the ports of its
child rows: a product checks the midpoint between its two lookups, and a copy enters through its
source symbol and completes through its target symbol. Every kind uses the same source and
terminal tests.

## Main definitions

* `PortSystem.PositionReadAgrees`: a lookup reads the positions of the ports of a port system at
  budgets below the caller's budget by at least the slack.
* `Desc.lineEndpoint`: the endpoint of the line of a descriptor, before the terminal test.
* `Desc.encodedEndpoint`: the endpoint of the term of a descriptor.

## Main results

* `Desc.encodedEndpoint_eq_pos`: the stored endpoint is the endpoint `Desc.pos` of the term,
  including rejection, when the base ports and the lookup agree with the port system.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
open Matrix

open Cslib Cslib.Probability NormalizedMoments

/-- The vertex of the next stage with the parent `v` and the symbol `j`, on natural numbers, if it
is below `P`. -/
@[expose] def childNat (m P v : ℕ) (j : Fin (m + 1)) : Option ℕ :=
  if v * (m + 1) + j.val < P then some (v * (m + 1) + j.val) else none

/-- Appending a symbol on natural numbers agrees with the field operation, including the
out-of-range case. -/
theorem child_map_val {HP : FourthRootHierarchyParams 16 1 16 32 8} {P : ℕ} [Fact P.Prime]
    (j : Fin (HP.m + 1)) (y : ZMod P) :
    (HierarchyBase.child HP j y).map ZMod.val = childNat HP.m P y.val j := by
  unfold HierarchyBase.child childNat
  split_ifs with h
  · simp only [Option.map_some, ZMod.val_natCast_of_lt h]
  · rfl

/-- A natural-number lookup reads the positions of the ports of the rows of a port system, at
budgets below the caller's budget `M` by at least the slack `d`. -/
abbrev PortSystem.PositionReadAgrees {HP : FourthRootHierarchyParams 16 1 16 32 8}
    {P N : ℕ} [Fact P.Prime] {B : HierarchyBase HP}
    (Q : PortSystem P B N) (M d : ℕ) (lookup : RowCallData HP.m → ℕ → Option ℕ) : Prop :=
  ∀ (task : RowTask P HP) (clock : ℕ) (env : Environment P 3) (port : Fin N) (z : ZMod P),
    clock + d ≤ M →
      lookup ⟨.ofTask task, clock, ofEnv env, port.val⟩ z.val =
        (Q.pos task clock env z port).map ZMod.val

namespace Desc

variable {m : ℕ}

/-- The endpoint of the line of a descriptor at the cursor `x`, before the terminal test, given
the visit data of the descriptor. An exact line follows the outgoing base port `port`. The other
lines ask `lookup` for the ports of their child rows at the visit's budget and environment. -/
@[expose] noncomputable def lineEndpoint (D : Desc m) (port : ℕ → ℕ → Option ℕ)
    (τ : RowTaskData m) (rounds N d P : ℕ) (lookup : RowCallData m → ℕ → Option ℕ)
    (visit : DescVisitData) (x : ℕ) : Option ℕ :=
  let k := D.exponent τ.frame.a d
  let call (task : RowTaskData m) (q : ℕ) : RowCallData m :=
    ⟨task, visit.tableBudget, visit.environment, q⟩
  match D.kind with
  | .exact =>
    if D.right % N = 0 ∧ visit.tableBudget ≠ 0 then
      (port x (D.left % N)).filter (τ.frame.exactTarget P m k visit.environment)
    else none
  | .product =>
    (τ.resolveLeft rounds).bind fun left =>
      ((lookup (call left (D.left % N)) x).filter
        ((call left (D.left % N)).acceptsMidpoint P)).bind
        (lookup (call (τ.right k) (D.right % N)))
  | .copy i j =>
    if D.right % N = 0 ∧ x % (m + 1) = i.val then
      (lookup (call (τ.copy P k i j) (D.left % N)) (x / (m + 1))).bind fun u => childNat m P u j
    else none
  | kind =>
    (kind.firstRowTask τ rounds P k).bind fun task =>
      if D.right % N = 0 then lookup (call task (D.left % N)) x else none

/-- The endpoint of the term of a descriptor at the cursor `x`: the descriptor and its source pass
the tests of the visit prelude, and the endpoint of its line passes the terminal test in the
original environment. -/
@[expose] noncomputable def encodedEndpoint (D : Desc m) (port : ℕ → ℕ → Option ℕ)
    (p : EstimatorParams) (τ : RowTaskData m) (rounds N M d P : ℕ) (σ : EnvData 3)
    (lookup : RowCallData m → ℕ → Option ℕ) (x : ℕ) : Option ℕ :=
  (D.visitPrelude p τ M d P σ x).bind fun visit =>
    (D.lineEndpoint port τ rounds N d P lookup visit x).filter
      (τ.frame.terminalFits P m visit.terminalExponent visit.word σ)

section Agreement

variable {HP : FourthRootHierarchyParams 16 1 16 32 8} {P : ℕ} [Fact P.Prime]
  {B : HierarchyBase HP} {N : ℕ} [NeZero N]
  (Q : PortSystem P B N) {port : ℕ → ℕ → Option ℕ}
  (hbase : ∀ x q, (Q.base x q).map ZMod.val = port x.val q.val)
  (D : Desc HP.m) (p : EstimatorParams) (τ : RowTask P HP) {M d : ℕ}
  {lookup : RowCallData HP.m → ℕ → Option ℕ} (hlookup : Q.PositionReadAgrees M d lookup)

include hbase hlookup in
/-- At a visit whose budget leaves the slack, the endpoint of the line of a descriptor is the
endpoint of its term at that budget and environment. -/
theorem lineEndpoint_eq_termPt (b c : ℕ) (w : List (Letter 3)) (σ : Environment P 3)
    (hc : c + d ≤ M) (x : ZMod P) :
    D.lineEndpoint port (.ofTask τ) HP.k N d P lookup ⟨b, c, w, ofEnv σ⟩ x.val =
      (Q.termPt τ (D.line τ.frame.a d) c σ x (D.ports N)).map ZMod.val := by
  classical
  have hport : D.right % N = 0 ↔ (D.ports N).2 = 0 := by
    rw [Fin.ext_iff]
    rfl
  have hleft : (D.ports N).1.val = D.left % N := rfl
  have hright : (D.ports N).2.val = D.right % N := rfl
  have hchild (task : RowTask P HP) (q : Fin N) (z : ZMod P) :
      lookup ⟨.ofTask task, c, ofEnv σ, q.val⟩ z.val = (Q.pos task c σ z q).map ZMod.val :=
    hlookup task c σ q z hc
  have hsingle (task : RowTask P HP) :
      (if D.right % N = 0 then lookup ⟨.ofTask task, c, ofEnv σ, D.left % N⟩ x.val else none) =
        (PortSystem.single (Q.pos task c σ x) (D.ports N)).map ZMod.val := by
    by_cases hz : D.right % N = 0
    · simpa only [PortSystem.single, hz, hport.mp hz, ↓reduceIte, hleft] using
        hchild task (D.ports N).1 x
    · simp only [PortSystem.single, hz, hport.not.mp hz, ↓reduceIte, Option.map_none]
  have hscale : (RowTaskData.ofTask τ).frame.a = τ.frame.a := rfl
  have hfirst (κ : DescKind (Fin (HP.m + 1))) :=
    DescKind.firstRowTask_ofTask κ τ (D.exponent τ.frame.a d) (P := P)
  cases hk : D.kind with
  | prep =>
    simp only [lineEndpoint, hk, hscale, hfirst, Desc.line, DescKind.line, PortSystem.termPt]
    by_cases hprep : τ.masked
    · simpa only [hprep, ↓reduceIte, Option.map_some, Option.bind_some] using
        hsingle τ.preparation
    · simp [hprep]
  | direct =>
    simpa only [lineEndpoint, hk, hscale, hfirst, Option.map_some, Option.bind_some, Desc.line,
      DescKind.line, PortSystem.termPt, PortSystem.linePt] using
      hsingle (τ.direct (D.exponent τ.frame.a d))
  | neg =>
    simpa only [lineEndpoint, hk, hscale, hfirst, Option.map_some, Option.bind_some, Desc.line,
      DescKind.line, PortSystem.termPt, PortSystem.linePt] using hsingle τ.negative
  | exact =>
    simp only [lineEndpoint, hk, hscale, Desc.line, DescKind.line, PortSystem.termPt,
      PortSystem.linePt, PortSystem.single]
    by_cases hz : D.right % N = 0
    · by_cases hc0 : c = 0
      · simp [hc0]
      · simp only [hz, ne_eq, hc0, not_false_eq_true, and_self, ↓reduceIte, hport.mp hz]
        rw [← hleft, ← hbase x (D.ports N).1]
        cases Q.base x (D.ports N).1 with
        | none => rfl
        | some y =>
          have ht := RowFrameData.exactTarget_ofFrame (HP := HP) τ.frame
            (D.exponent τ.frame.a d) σ y
          by_cases hy : τ.frame.Y (copyBase P HP) (max τ.frame.a (D.exponent τ.frame.a d)) σ y
          · simp only [Option.map_some, Option.filter_some, RowTaskData.ofTask, ht.mpr hy,
              decide_eq_true_eq, hy, ↓reduceIte]
          · simp only [Option.map_some, Option.filter_some, RowTaskData.ofTask,
              Bool.eq_false_iff.mpr (hy ∘ ht.mp), decide_eq_true_eq, hy, Bool.false_eq_true,
              ↓reduceIte, Option.map_none]
    · simp [hz, hport.not.mp hz]
  | product =>
    simp only [lineEndpoint, hk, hscale, Desc.line, DescKind.line, PortSystem.termPt,
      PortSystem.linePt, ← RowTaskData.ofTask_resolveLeft]
    cases hl : τ.leftKind with
    | none => rfl
    | some κ =>
      simp only [Option.map_some, Option.bind_some]
      have hl' := hchild (τ.left κ) (D.ports N).1 x
      rw [hleft] at hl'
      rw [hl']
      cases Q.pos (τ.left κ) c σ x (D.ports N).1 with
      | none => rfl
      | some z =>
        have hm := RowCallData.acceptsMidpoint_of_left τ κ σ z c (D.left % N)
        by_cases hy : τ.leftFrame.Y (copyBase P HP) τ.stage σ z
        · simpa only [Option.map_some, Option.filter_some, hm.mpr hy, decide_eq_true_eq, hy,
            ↓reduceIte, Option.bind_some, ← RowTaskData.ofTask_right, hright] using
            hchild (τ.right (D.exponent τ.frame.a d)) (D.ports N).2 z
        · simp only [Option.map_some, Option.filter_some, decide_eq_true_eq, hy,
            Bool.false_eq_true, Bool.eq_false_iff.mpr (hy ∘ hm.mp), ↓reduceIte,
            Option.bind_none, Option.map_none]
  | copy i j =>
    simp only [lineEndpoint, hk, hscale, Desc.line, DescKind.line, PortSystem.termPt,
      PortSystem.linePt, PortSystem.single, ← RowTaskData.ofTask_copy]
    by_cases hz : D.right % N = 0
    · by_cases hs : HierarchyBase.symbol HP x = i
      · have hx : x.val % (HP.m + 1) = i.val := by
          rw [← hs]
          rfl
        have hu := hchild (τ.copy (D.exponent τ.frame.a d) i j) (D.ports N).1
          (HierarchyBase.parent HP x)
        rw [hleft, parent_val] at hu
        simp only [hz, hx, and_self, ↓reduceIte, hs, hport.mp hz, hu]
        cases Q.pos (τ.copy (D.exponent τ.frame.a d) i j) c σ (HierarchyBase.parent HP x)
          (D.ports N).1 with
        | none => rfl
        | some u =>
          simp only [Option.map_some, Option.bind_some]
          rw [← child_map_val]
      · have hx : x.val % (HP.m + 1) ≠ i.val := fun h => hs (Fin.ext h)
        simp [hx, hs]
    · simp [hz, hport.not.mp hz]

include hbase hlookup in
/-- **The stored endpoint of a descriptor** is the endpoint of its term, including rejection,
when the base ports and the lookup agree with the port system. -/
theorem encodedEndpoint_eq_pos (σ : Environment P 3) (x : ZMod P) :
    D.encodedEndpoint port p (.ofTask τ) HP.k N M d P (ofEnv σ) lookup x.val =
      (D.pos Q p τ M d σ x).map ZMod.val := by
  classical
  rw [encodedEndpoint, D.visitPrelude_ofTask, Desc.pos]
  split_ifs with h
  · rw [Option.bind_some, D.lineEndpoint_eq_termPt Q hbase τ hlookup _ _ _ _
      h.1.budget_add_slack_le]
    cases Q.termPt τ (D.line τ.frame.a d) (D.budget τ.frame.a M d) (D.move τ p.walk M d σ)
      x (D.ports N) with
    | none => rfl
    | some y =>
      simp only [Option.map_some, Option.filter_some, RowTaskData.ofTask]
      have ht := RowFrameData.terminalFits_ofFrame (HP := HP) τ.frame (D.kind.mask τ.frame)
        (wordOfNat 3 (D.steps p.walk τ.frame.a M d) D.word) σ y
      change _ = true ↔ τ.frame.TerminalFits (copyBase P HP) (D.kind.mask τ.frame)
        (D.letters p.walk τ.frame.a M d) σ y at ht
      by_cases hy : τ.frame.TerminalFits (copyBase P HP) (D.kind.mask τ.frame)
          (D.letters p.walk τ.frame.a M d) σ y
      · simp only [ht.mpr hy, decide_eq_true_eq, hy, ↓reduceIte, Option.map_some]
      · simp only [Bool.eq_false_iff.mpr (hy ∘ ht.mp), decide_eq_true_eq, hy, Bool.false_eq_true,
          ↓reduceIte, Option.map_none]
  · rfl

end Agreement

end Desc

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
