/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Algorithms.Lean.Knapsack.ProfitDP
import CslibFrontier.Logics.Propositional.PseudoBoolean.Knapsack
import CslibFrontier.Logics.Propositional.PseudoBoolean.KnapsackCertify
import CslibFrontier.Logics.Propositional.PseudoBoolean.KnapsackDP
-- `import all` (from the former `*Decide` tests): the kernel evaluates `propagate` and
-- `Inst.propagate` together with their private helpers whose bodies are not exposed.
import all CslibFrontier.Logics.Propositional.PseudoBoolean.KnapsackPropagator
import all CslibFrontier.Logics.Propositional.PseudoBoolean.KnapsackTrick
import CslibFrontier.Logics.Propositional.PseudoBoolean.KnapsackTrickProof
import CslibFrontier.Logics.Propositional.PseudoBoolean.Print
import CslibFrontier.Logics.Propositional.PseudoBoolean.Text
import CslibFrontierTests.Logics.Propositional.VeriPBProofText
import Mathlib.Data.Fin.VecNotation
meta import CslibFrontier.Algorithms.Lean.Knapsack.ProfitDP
meta import CslibFrontier.Logics.Propositional.PseudoBoolean.Knapsack
meta import CslibFrontier.Logics.Propositional.PseudoBoolean.KnapsackPropagator
meta import CslibFrontier.Logics.Propositional.PseudoBoolean.KnapsackTrickProof
meta import CslibFrontier.Logics.Propositional.PseudoBoolean.Print
meta import CslibFrontier.Logics.Propositional.PseudoBoolean.Text
meta import CslibFrontierTests.Logics.Propositional.VeriPBProofText

/-! # Tests for VeriPB certified knapsack and knapsack propagators -/

set_option linter.hashCommand false
set_option linter.privateModule false

/-! ## Logics/Propositional/VeriPBKnapsack.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.VeriPBKnapsack

open Cslib.Logic.PL Cslib.Logic.PL.VeriPB Cslib.Logic.PL.VeriPB.Knapsack
open CslibFrontierTests.Logics.Propositional.VeriPBProofText

/-! ### The theorems for an ordinary client -/

/-- The answer of the dynamic program is the optimum, on every instance. -/
example {n : ℕ} (w p : Fin n → ℕ) (B : ℕ) :
    ∀ S : Finset (Fin n), ∑ i ∈ S, w i ≤ B → ∑ i ∈ S, p i ≤ (certify w p B).optimum :=
  fun S hS => (isGreatest_certify w p B).2 ⟨S, hS, rfl⟩

/-- Acceptance of the proof of the dynamic program gives the optimum. -/
example {n : ℕ} (w p : Fin n → ℕ) (B : ℕ)
    (h : checkRed (formula w B) (some (negProfit p)) (certify w p B).proof = true) :
    ∀ S : Finset (Fin n), ∑ i ∈ S, w i ≤ B → ∑ i ∈ S, p i ≤ (certify w p B).optimum :=
  fun S hS => (isGreatest_of_checkRed_certify h).2 ⟨S, hS, rfl⟩

/-- The encoding on an instance: taking the items `0` and `2`, of weight `2 + 4 > 5`, violates
the capacity, and the objective value is `-(3 + 5)`. -/
example : ¬ (capacity ![2, 3, 4] 5).Holds (fun v => v == 0 || v == 2) ∧
    (negProfit ![3, 4, 5]).eval (fun v => v == 0 || v == 2) = -8 := by
  rw [holds_capacity_iff, eval_negProfit]
  decide

/-! ### Evaluated runs -/

/-- Run the dynamic program on the weights `ws`, the profits `ps` and the capacity `B`: its
optimum, whether the checker accepts its proof, and the profit of `profitDP`'s selection. -/
def run (ws ps : List ℕ) (B : ℕ) : ℕ × Bool × ℕ :=
  let w : Fin ws.length → ℕ := fun i => ws.getD i 0
  let p : Fin ws.length → ℕ := fun i => ps.getD i 0
  let c := certify w p B
  (c.optimum, checkRed (formula w B) (some (negProfit p)) c.proof,
    ((Cslib.Algorithms.Lean.Knapsack.profitDP w p B (List.finRange ws.length)).map p).sum)

/-- The run is accepted and agrees with `profitDP`. -/
def agrees (ws ps : List ℕ) (B : ℕ) : Bool :=
  let (k, ok, k') := run ws ps B
  ok && k == k'

/-- The proof of the dynamic program with its conclusion changed to the optimum `k + d`. -/
def shifted (ws ps : List ℕ) (B : ℕ) (d : ℤ) : Bool :=
  let w : Fin ws.length → ℕ := fun i => ws.getD i 0
  let p : Fin ws.length → ℕ := fun i => ps.getD i 0
  let c := certify w p B
  match c.proof.conclusion with
  | .bounds _ q _ _ =>
    checkRed (formula w B) (some (negProfit p))
      ⟨c.proof.steps, .bounds (some (-(c.optimum + d))) q (some (-(c.optimum + d))) none⟩
  | _ => false

#guard run [] [] 0 == (0, true, 0)
#guard run [2, 3, 4] [3, 4, 5] 0 == (0, true, 0)
#guard run [6, 7] [5, 9] 5 == (0, true, 0)
#guard run [2, 3, 4] [3, 4, 5] 5 == (7, true, 7)
#guard run [0, 3, 4, 1] [3, 0, 5, 2] 5 == (10, true, 10)
#guard run [2, 3, 4] [3, 4, 5] 100 == (12, true, 12)
#guard run [5, 4, 6, 3, 7, 2, 8] [10, 40, 30, 50, 35, 40, 30] 15 == (160, true, 160)

-- A wrong optimum is rejected, above or below the true one.
#guard !shifted [2, 3, 4] [3, 4, 5] 5 1
#guard !shifted [2, 3, 4] [3, 4, 5] 5 (-1)
#guard shifted [2, 3, 4] [3, 4, 5] 5 0

/-- A linear congruential generator. -/
def lcg (s : ℕ) : ℕ := (s * 1103515245 + 12345) % 2147483648

/-- `m` random items with weights and profits in `[1, 10]`, from the seed `s`. -/
def randItems (s m : ℕ) : List ℕ × List ℕ :=
  ((List.range m).foldl (fun (s, ws, ps) _ =>
    let s₁ := lcg s
    let s₂ := lcg s₁
    (s₂, (s₁ / 65536 % 10 + 1) :: ws, (s₂ / 65536 % 10 + 1) :: ps)) (s, [], [])).2

#guard (List.range 12).all fun s =>
  let (ws, ps) := randItems s (s % 12)
  agrees ws ps (s * 7 % 40)

#guard let (ws, ps) := randItems 7 20; agrees ws ps 40

/-! ### Kernel text -/

/-- The knapsack instance as OPB text, by the library's printer. -/
def opbText (ws ps : List ℕ) (B : ℕ) : String :=
  let w : Fin ws.length → ℕ := fun i => ws.getD i 0
  let p : Fin ws.length → ℕ := fun i => ps.getD i 0
  Text.printOPB ⟨formula w B, some (negProfit p), none⟩

/-- The proof of the dynamic program as kernel text. -/
def proofText (ws ps : List ℕ) (B : ℕ) : String :=
  pbpText 1 (certify (fun i : Fin ws.length => ws.getD i 0) (fun i => ps.getD i 0) B).proof

/-- The text front end accepts the printed proof against the printed instance, with the
conclusion `BOUNDS -k : q -k` of the dynamic program. -/
def textAgrees (ws ps : List ℕ) (B : ℕ) : Bool :=
  let c := certify (fun i : Fin ws.length => ws.getD i 0) (fun i => ps.getD i 0) B
  Text.checkOPB (opbText ws ps B) (pbpText 1 c.proof) == some c.proof.conclusion

/-- The instances whose texts were checked by VeriPB and CakePB. -/
def printCases : List (List ℕ × List ℕ × ℕ) :=
  [([], [], 0), ([2, 3, 4], [3, 4, 5], 0), ([6, 7], [5, 9], 5), ([2, 3, 4], [3, 4, 5], 5),
    ([0, 3, 4, 1], [3, 0, 5, 2], 5), ([2, 3, 4], [3, 4, 5], 100),
    ([5, 4, 6, 3, 7, 2, 8], [10, 40, 30, 50, 35, 40, 30], 15),
    let (ws, ps) := randItems 7 20; (ws, ps, 40)]

#guard printCases.all fun (ws, ps, B) => textAgrees ws ps B

end CslibFrontierTests.Logics.Propositional.VeriPBKnapsack
end

/-! ## Logics/Propositional/VeriPBKnapsackDecide.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.VeriPBKnapsackDecide

open Cslib.Logic.PL.VeriPB Cslib.Logic.PL.VeriPB.Knapsack

/-- The weights. -/
def w : Fin 6 → ℕ := ![5, 4, 6, 3, 7, 2]

/-- The profits. -/
def p : Fin 6 → ℕ := ![10, 40, 30, 50, 35, 40]

/-- The checker accepts the proof of the dynamic program for the capacity `10`. -/
theorem accepted : checkRed (formula w 10) (some (negProfit p)) (certify w p 10).proof = true := by
  decide +kernel

theorem optimum_eq : (certify w p 10).optimum = 130 := by decide +kernel

/-- **The optimum is `130`**: items `1`, `3` and `5`, of weight `9`, and no better set fits. -/
theorem isGreatest :
    IsGreatest ((fun S : Finset (Fin 6) => ∑ i ∈ S, p i) '' {S | ∑ i ∈ S, w i ≤ 10}) 130 :=
  optimum_eq ▸ isGreatest_of_checkRed_certify accepted

/-- The certified optimum is the profit of `profitDP`'s selection. -/
example : (certify w p 10).optimum =
    ((Cslib.Algorithms.Lean.Knapsack.profitDP w p 10 (List.finRange 6)).map p).sum := by
  decide +kernel

/-- With no items, the optimum is `0`. -/
example : checkRed (formula ![] 3) (some (negProfit ![])) (certify ![] ![] 3).proof = true ∧
    (certify ![] ![] 3).optimum = 0 := by
  decide +kernel

end CslibFrontierTests.Logics.Propositional.VeriPBKnapsackDecide
end

/-! ## Logics/Propositional/VeriPBKnapsackPropagator.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.VeriPBKnapsackPropagator

open Cslib.Logic.PL Cslib.Logic.PL.VeriPB Cslib.Logic.PL.VeriPB.Knapsack

/-! ### The theorems for an ordinary client -/

/-- A removed value is unsupported. -/
example {n : ℕ} (w p : Fin n → ℕ) (C P : ℕ) (dom : Fin n → Option Bool) (j : Fin n) (b : Bool)
    (h : (j.val, b) ∈ (propagate w p C P dom).removed) : ¬ Supported w p C P dom j b :=
  ((mem_removed_iff w p C P dom j b).1 h).2

/-- A supported value of a free item is kept. -/
example {n : ℕ} (w p : Fin n → ℕ) (C P : ℕ) (dom : Fin n → Option Bool) (j : Fin n) (b : Bool)
    (h : Supported w p C P dom j b) : (j.val, b) ∉ (propagate w p C P dom).removed :=
  fun hm => ((mem_removed_iff w p C P dom j b).1 hm).2 h

/-- `Supported` unfolds: a supported value comes with a set of items that agrees with the domains,
takes `j` exactly when `b`, weighs at most `C` and earns at least `P`. -/
example {n : ℕ} (w p : Fin n → ℕ) (C P : ℕ) (dom : Fin n → Option Bool) (j : Fin n) (b : Bool)
    (h : Supported w p C P dom j b) :
    ∃ S : Finset (Fin n), (∀ i c, dom i = some c → (i ∈ S ↔ c = true)) ∧ (j ∈ S ↔ b = true) ∧
      ∑ i ∈ S, w i ≤ C ∧ P ≤ ∑ i ∈ S, p i := by
  obtain ⟨S, hd, hj, hw, hp⟩ := h
  exact ⟨S, hd, hj, hw, hp⟩

/-- `propFormula` unfolds: the knapsack constraint holds exactly when the items taken weigh at
most `C` and earn at least `P`. -/
example {n : ℕ} (w p : Fin n → ℕ) (C P : ℕ) (σ : ℕ → Bool) :
    (∀ c ∈ propFormula w p C P, c.Holds σ) ↔
      ∑ i ∈ chosen n σ, w i ≤ C ∧ P ≤ ∑ i ∈ chosen n σ, p i := by
  simp [propFormula, holds_capacity_iff, holds_profitBound_iff]

/-- The proof derives the removal clause `D ⇒ xⱼ ≠ b` of every removed value: the checker reaches
a database holding it. -/
example {n : ℕ} (w p : Fin n → ℕ) (C P : ℕ) (dom : Fin n → Option Bool) (j : Fin n) (b : Bool)
    (h : (j.val, b) ∈ (propagate w p C P dom).removed) :
    ∃ s, runTop (propFormula w p C P) none
        (State.init (propFormula w p C P) none (some (List.range n)))
        (propagate w p C P dom).proof.steps = some s ∧
      ∃ k, lookup s.db k = some (remClause dom j b).normalize :=
  have ⟨s, hs, hrem⟩ := runTop_propagate w p C P dom
  ⟨s, hs, hrem j b h⟩

/-- The removal clause says `D ⇒ xⱼ ≠ b`. -/
example {n : ℕ} (dom : Fin n → Option Bool) (j : Fin n) (b : Bool) (σ : ℕ → Bool)
    (hD : ∀ i c, dom i = some c → σ i = c) (h : (remClause dom j b).Holds σ) : σ j ≠ b :=
  (holds_remClause_iff dom j b σ).1 h hD

/-! ### Evaluated runs -/

/-- The instance of the lists `ws`, `ps`, `ds`. -/
structure Case where
  ws : List ℕ
  ps : List ℕ
  C : ℕ
  P : ℕ
  ds : List (Option Bool)

/-- The propagator's output on a case. -/
def Case.out (c : Case) : Propagation :=
  propagate (fun i : Fin c.ws.length => c.ws.getD i 0) (fun i => c.ps.getD i 0) c.C c.P
    (fun i => c.ds.getD i none)

/-- The formula of a case. -/
def Case.formula (c : Case) : List PBConstr :=
  propFormula (fun i : Fin c.ws.length => c.ws.getD i 0) (fun i => c.ps.getD i 0) c.C c.P

/-- The checker accepts the proof, with the item variables preserved and without a preserved
set. -/
def Case.accepted (c : Case) : Bool :=
  checkRed c.formula none c.out.proof (some (List.range c.ws.length)) &&
    checkRed c.formula none c.out.proof

/-- The value `b` of item `j` is supported, by brute force over all sets of items. -/
def Case.supported (c : Case) (j : ℕ) (b : Bool) : Bool :=
  (List.range (2 ^ c.ws.length)).any fun m =>
    let σ := fun i => m.testBit i
    (List.range c.ws.length).all (fun i => (c.ds.getD i none).all (σ i == ·)) &&
      σ j == b &&
      decide (((List.range c.ws.length).map fun i => if σ i then c.ws.getD i 0 else 0).sum ≤
        c.C) &&
      decide (c.P ≤ ((List.range c.ws.length).map fun i => if σ i then c.ps.getD i 0 else 0).sum)

/-- The values the propagator should remove: those in the domains and unsupported. -/
def Case.expected (c : Case) : List (ℕ × Bool) :=
  (List.range c.ws.length).flatMap fun j =>
    ([false, true].filter fun b => (c.ds.getD j none).all (· == b) && !c.supported j b).map
      fun b => (j, b)

/-- The run is accepted and removes exactly the expected values. -/
def Case.agrees (c : Case) : Bool :=
  c.accepted && c.out.removed.all (c.expected.contains ·) &&
    c.expected.all (c.out.removed.contains ·)

/-- The boundary and hand-made cases. -/
def cases : List Case :=
  [⟨[], [], 0, 0, []⟩, ⟨[], [], 0, 1, []⟩,
    ⟨[3, 4, 5, 2], [4, 5, 6, 3], 7, 9, [none, some true, none, none]⟩,
    ⟨[3, 4, 5, 2], [4, 5, 6, 3], 7, 9, [none, none, none, none]⟩,
    ⟨[3, 4, 5], [4, 5, 6], 2, 9, [none, none, none]⟩,
    ⟨[0, 3, 0, 2], [1, 0, 0, 2], 3, 3, [none, none, some false, none]⟩,
    ⟨[2, 3, 4], [3, 4, 5], 100, 0, [none, none, none]⟩,
    ⟨[2, 3, 4], [3, 4, 5], 100, 12, [none, none, none]⟩,
    ⟨[5, 4, 6, 3, 7], [10, 40, 30, 50, 35], 12, 90, [none, none, none, none, none]⟩]

#guard cases.all Case.agrees

/-- A linear congruential generator. -/
def lcg (s : ℕ) : ℕ := (s * 1103515245 + 12345) % 2147483648

/-- A random case of `m` items from the seed `s`: weights and profits in `[0, 9]`, each domain
free with probability `3/5`, and a capacity and a profit bound around half the totals. -/
def randCase (s m : ℕ) : Case :=
  let r := (List.range m).foldl (fun (s, ws, ps, ds) _ =>
    let s₁ := lcg s
    let s₂ := lcg s₁
    let s₃ := lcg s₂
    let d := match s₃ / 65536 % 5 with
      | 0 => some false
      | 1 => some true
      | _ => none
    (s₃, (s₁ / 65536 % 10) :: ws, (s₂ / 65536 % 10) :: ps, d :: ds)) (s, [], [], [])
  let (_, ws, ps, ds) := r
  ⟨ws, ps, ws.sum / 2 + s % 3, ps.sum / 2 + s % 4, ds⟩

#guard (List.range 15).all fun s => (randCase s (s % 9)).agrees

/-! ### Kernel text -/

/-- The name of a literal. -/
def litText (l : Literal ℕ) : String := (if l.2 then "x" else "~x") ++ toString (l.1 + 1)

/-- A constraint `a₁ ℓ₁ … >= d`. -/
def constrText (c : PBConstr) : String :=
  String.join (c.terms.map fun t => s!"{t.1} {litText t.2} ") ++ s!">= {c.degree}"

/-- A witness `x -> 0 …`. -/
def witnessText (ω : Witness) : String :=
  " ".intercalate (ω.map fun e => s!"x{e.1 + 1} -> " ++ match e.2 with
    | .zero => "0"
    | .one => "1"
    | .lit l => litText l)

/-- The operations of a `pol` step. -/
def opText : PolOp → String
  | .id k => toString k
  | .lit l => litText l
  | .add => "+"
  | .mul k => s!"{k} *"
  | .div k => s!"{k} d"
  | .sat => "s"
  | .weaken v => s!"x{v + 1} w"

/-- A top-level step, in the fragment the propagator writes. -/
def stepText : TopStep → String
  | .step (.pol ops) => s!"pol {" ".intercalate (ops.map opText)} ;\n"
  | .step (.rup c hs) =>
    s!"rup {constrText c} : " ++
      " ".intercalate (hs.map fun | .neg => "~" | .id k => toString k) ++ " ;\n"
  | .red c ω (some []) none => s!"red {constrText c} : {witnessText ω} : subproof\nqed ;\n"
  | _ => "unsupported ;\n"

/-- A proof without a conclusion for a formula of `m` constraints, in the kernel format. -/
def pbpText (m : ℕ) (P : RedProof) : String :=
  s!"pseudo-Boolean proof version 3.0\nf {m} ;\n" ++ String.join (P.steps.map stepText) ++
    "output NONE ;\nconclusion NONE ;\nend pseudo-Boolean proof ;\n"

/-- The formula of a case as OPB text, by the library's printer. -/
def Case.opbText (c : Case) : String := Text.printOPB ⟨c.formula, none, none⟩

/-- The proof of a case as kernel text. -/
def Case.proofText (c : Case) : String := pbpText 2 c.out.proof

/-- The text front end accepts the printed proof against the printed formula. -/
def Case.textAgrees (c : Case) : Bool :=
  Text.checkOPB c.opbText c.proofText == some .noClaim

/-- The cases whose texts were checked by VeriPB and CakePB. -/
def printCases : List Case := cases ++ [randCase 17 8, randCase 25 7, randCase 44 8]

#guard printCases.all Case.textAgrees

/-- Write the texts of `printCases` to `dir`, for the external checkers. -/
def writeCases (dir : System.FilePath) : IO Unit := do
  for (c, k) in printCases.zipIdx do
    IO.FS.writeFile (dir / s!"prop{k}.opb") c.opbText
    IO.FS.writeFile (dir / s!"prop{k}.pbp") c.proofText

end CslibFrontierTests.Logics.Propositional.VeriPBKnapsackPropagator
end

/-! ## Logics/Propositional/VeriPBKnapsackPropagatorDecide.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.VeriPBKnapsackPropagatorDecide

open Cslib.Logic.PL Cslib.Logic.PL.VeriPB Cslib.Logic.PL.VeriPB.Knapsack

/-- The weights. -/
def w : Fin 4 → ℕ := ![3, 4, 5, 2]

/-- The profits. -/
def p : Fin 4 → ℕ := ![4, 5, 6, 3]

/-- The domains: item `1` fixed to `1`, the others free. -/
def dom : Fin 4 → Option Bool := ![none, some true, none, none]

theorem removed_eq : (propagate w p 7 9 dom).removed = [(3, true), (2, true), (0, false)] := by
  decide +kernel

/-- The checker accepts the proof, as `checkRed_propagate` says of every instance. -/
example : checkRed (propFormula w p 7 9) none (propagate w p 7 9 dom).proof
    (some (List.range 4)) = true := by
  decide +kernel

/-- **Item `2` cannot be taken**: with item `1` taken, no set of weight at most `7` and profit at
least `9` contains item `2`. -/
example : ¬ Supported w p 7 9 dom 2 true :=
  ((mem_removed_iff w p 7 9 dom 2 true).1 (by rw [removed_eq]; decide)).2

/-- **Item `0` must be taken.** -/
example : ¬ Supported w p 7 9 dom 0 false :=
  ((mem_removed_iff w p 7 9 dom 0 false).1 (by rw [removed_eq]; decide)).2

/-- **Taking item `0` is supported**, the value not being removed. -/
example : Supported w p 7 9 dom 0 true := by
  by_contra h
  have := (mem_removed_iff w p 7 9 dom 0 true).2 ⟨.inl rfl, h⟩
  rw [removed_eq] at this
  simp at this

/-- **An unjustified removal is rejected**: appending `x₁ ⇒ x₀ ≠ 1`, which no RUP step derives,
makes the checker reject the proof. -/
example : checkRed (propFormula w p 7 9) none
    ⟨(propagate w p 7 9 dom).proof.steps ++ [.step (.rup (clause [(1, false), (0, false)]) [.neg])],
      .noClaim⟩ (some (List.range 4)) = false := by
  decide +kernel

end CslibFrontierTests.Logics.Propositional.VeriPBKnapsackPropagatorDecide
end

/-! ## Logics/Propositional/VeriPBKnapsackTrick.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.VeriPBKnapsackTrick

open Cslib.Logic.PL Cslib.Logic.PL.VeriPB Cslib.Logic.PL.VeriPB.Knapsack.Trick
open CslibFrontierTests.Logics.Propositional.VeriPBProofText (pbpText)

/-! ### The theorems for an ordinary client -/

/-- The checker accepts every proof of the propagator. -/
example (I : Inst) : checkRed I.formula none I.propagate.proof (some I.pres) = true :=
  I.checkRed_propagate

/-- A removed value of an item is unsupported. -/
example (I : Inst) {j k : ℕ} (h : (j, k) ∈ I.propagate.removed) : ¬ I.SupportedN j k :=
  (I.mem_removed_iff.1 h).2.2

/-- A supported value of the weight in its current domain is kept. -/
example (I : Inst) {k : ℕ} (h : I.SupportedS false k) : k ∉ I.propagate.removedW :=
  fun hm => (I.mem_removedW_iff.1 hm).2 h

/-- The proof derives the removal clause `D ⇒ [xⱼ ≠ v]` of every removed item value: the checker
reaches a database holding it. -/
example (I : Inst) {j k : ℕ} (h : (j, k) ∈ I.propagate.removed) :
    ∃ s, runTop I.formula none (State.init I.formula none (some I.pres))
        I.propagate.proof.steps = some s ∧
      ∃ m, lookup s.db m = some (I.remClause j k).normalize :=
  have ⟨s, hs, hrem, _⟩ := I.runTop_propagate
  ⟨s, hs, hrem j k h⟩

/-- The removal clause says `D ⇒ [xⱼ ≠ v]`. -/
example (I : Inst) {j k : ℕ} (σ : ℕ → Bool) (hD : Consistent σ I.antecedent)
    (h : (I.remClause j k).Holds σ) : σ (I.var j k) = false :=
  (I.holds_remClause_iff j k σ).1 h hD

/-- The solutions of the encoding under the antecedent pick values of the current domains. -/
example (I : Inst) (σ : ℕ → Bool) (hF : ∀ c ∈ I.formula, c.Holds σ)
    (hD : Consistent σ I.antecedent) : ∃ c, I.Solution c := by
  obtain ⟨c, kw, kp, hc, hkw, hkp, hw, hp, -⟩ := (I.holds_formula_iff σ).1 ⟨hF, hD⟩
  exact ⟨c, hc, ⟨kw, hkw, hw⟩, kp, hkp, hp⟩

/-- `SupportedN` and `SupportedS` unfold: a supported value comes with a choice of positions of
the current domains whose weight and profit are values of the current domains of `W` and `P`. -/
example (I : Inst) {j k : ℕ} (h : I.SupportedN j k) :
    j < I.n ∧ ∃ c : ℕ → ℕ, (∀ i < I.n, c i ∈ livePos (I.dom i)) ∧ c j = k ∧
      (∃ kw ∈ livePos I.wDom, dval I.wDom kw = ((List.range I.n).map fun i => I.cw i (c i)).sum) ∧
      ∃ kp ∈ livePos I.pDom, dval I.pDom kp = ((List.range I.n).map fun i => I.cp i (c i)).sum := by
  obtain ⟨hj, c, ⟨hc, hw, hp⟩, hcj⟩ := h
  exact ⟨hj, c, hc, hcj, hw, hp⟩

example (I : Inst) {k : ℕ} (h : I.SupportedS true k) :
    k ∈ livePos I.pDom ∧ ∃ c : ℕ → ℕ, I.Solution c ∧
      dval I.pDom k = ((List.range I.n).map fun i => I.cp i (c i)).sum := by
  obtain ⟨hk, c, hs, he⟩ := h
  exact ⟨hk, c, hs, he⟩

/-! ### Evaluated runs -/

/-- A domain from its values and its removed values. -/
def mkDom (vs : List ℕ) (dead : List ℕ := []) : Dom := vs.map fun v => (v, !dead.contains v)

/-- An instance from lists: the items as weight, profit and domain, and the sums' domains. -/
def mk (items : List (ℕ × ℕ × Dom)) (W P : Dom) : Inst :=
  ⟨items.length, fun j => (items.getD j (0, 0, [])).1, fun j => (items.getD j (0, 0, [])).2.1,
    fun j => (items.getD j (0, 0, [])).2.2, W, P⟩

/-- Two items, `x₀ ∈ {0, 1, 2}` of weight `2` and profit `1` and `x₁ ∈ {0, 1}` of weight `3` and
profit `2`, with `W ∈ {0, …, 4}` and `P ∈ {2, 3}`. -/
def ex : Inst := mk [(2, 1, mkDom [0, 1, 2]), (3, 2, mkDom [0, 1])] (mkDom [0, 1, 2, 3, 4])
  (mkDom [2, 3])

/-- On a concrete choice: `(x₀, x₁) = (2, 0)`, of weight `4` and profit `2`, supports the value
`2` of `x₀`. -/
example : ex.SupportedN 0 2 :=
  ⟨by decide, fun j => if j = 0 then 2 else 0, ⟨by decide, ⟨4, by decide, by decide⟩, 0,
    by decide, by decide⟩, rfl⟩

/-- On a concrete choice: `(x₀, x₁) = (0, 1)`, of weight `3` and profit `2`, supports the value
`3` of `W`, at position `3`. -/
example : ex.SupportedS false 3 :=
  ⟨by decide, fun j => if j = 0 then 0 else 1, ⟨by decide, ⟨3, by decide, by decide⟩, 0,
    by decide, by decide⟩, by decide⟩

/-- All choices of positions for domains of the given lengths. -/
def choices : List ℕ → List (List ℕ)
  | [] => [[]]
  | m :: ms => (List.range m).flatMap fun k => (choices ms).map (k :: ·)

/-- The solutions, by brute force: the choices of positions of the current domains whose weight
and profit are in theirs. -/
def sols (I : Inst) : List (List ℕ) :=
  let wt (c : List ℕ) := ((List.range I.n).map fun j => I.cw j (c.getD j 0)).sum
  let pt (c : List ℕ) := ((List.range I.n).map fun j => I.cp j (c.getD j 0)).sum
  (choices ((List.range I.n).map I.len)).filter fun c =>
    (List.range I.n).all (fun j => dlive (I.dom j) (c.getD j 0)) &&
      (livePos I.wDom).any (fun k => dval I.wDom k == wt c) &&
      (livePos I.pDom).any (fun k => dval I.pDom k == pt c)

/-- The values to remove, by brute force. -/
def expected (I : Inst) : List (ℕ × ℕ) × List ℕ × List ℕ :=
  let wt (c : List ℕ) := ((List.range I.n).map fun j => I.cw j (c.getD j 0)).sum
  let pt (c : List ℕ) := ((List.range I.n).map fun j => I.cp j (c.getD j 0)).sum
  let S := sols I
  ((List.range I.n).flatMap fun j =>
      ((livePos (I.dom j)).filter fun k => !(S.any fun c => c.getD j 0 == k)).map (j, ·),
    (livePos I.wDom).filter fun k => !(S.any fun c => wt c == dval I.wDom k),
    (livePos I.pDom).filter fun k => !(S.any fun c => pt c == dval I.pDom k))

/-- Two lists have the same elements, once each. -/
def same {α : Type} [BEq α] (x y : List α) : Bool :=
  x.all (y.contains ·) && y.all (x.contains ·) && x.length == y.length

/-- The run is accepted, with and without the preserved set, and removes exactly the expected
values. -/
def agrees (I : Inst) : Bool :=
  let P := I.propagate
  let E := expected I
  checkRed I.formula none P.proof (some I.pres) && checkRed I.formula none P.proof &&
    same P.removed E.1 && same P.removedW E.2.1 && same P.removedP E.2.2

/-- The boundary and hand-made cases. -/
def cases : List Inst :=
  [mk [] (mkDom [0]) (mkDom [0]), mk [] (mkDom [1]) (mkDom [0]), mk [] [] [],
    mk [(2, 1, mkDom [0, 1, 2]), (3, 2, mkDom [0, 1])] (mkDom [0, 1, 2, 3, 4]) (mkDom [2, 3]),
    mk [(2, 3, mkDom [0, 1, 2]), (3, 1, mkDom [0, 1]), (1, 2, mkDom [0, 1, 3] [3])]
      (mkDom [0, 1, 2, 3, 4, 5, 6, 7] [3]) (mkDom [3, 4, 5, 6, 7, 8]),
    mk [(1, 1, mkDom [0, 1]), (2, 0, [])] (mkDom [0, 1, 2]) (mkDom [0, 1]),
    mk [(0, 0, mkDom [0, 5]), (1, 1, mkDom [1, 1])] (mkDom [0, 1, 1]) (mkDom [1]),
    mk [(3, 2, mkDom [0, 1, 2] [0, 1, 2])] (mkDom [0, 3, 6]) (mkDom [0, 2, 4]),
    mk [(1, 2, mkDom [0, 1]), (2, 1, mkDom [0, 1])] (mkDom [0, 1, 2, 3] [1, 3]) (mkDom [0, 3])]

#guard cases.all agrees

/-- A linear congruential generator. -/
def lcg (s : ℕ) : ℕ := (s * 1103515245 + 12345) % 2147483648

/-- A random number below `m` and the next seed. -/
def rnd (s m : ℕ) : ℕ × ℕ := let s' := lcg s; (s', s' / 65536 % m)

/-- A random domain of `len` values below `maxv`, each in the current domain with probability
`3/4`. -/
def randDom (s len maxv : ℕ) : ℕ × Dom :=
  (List.range len).foldl (fun (s, D) _ =>
    let (s, v) := rnd s maxv
    let (s, l) := rnd s 4
    (s, D ++ [(v, l != 0)])) (s, [])

/-- A random instance from the seed `s`: up to `3` items of weights and profits below `4` with
domains of up to `3` values below `4`, and domains of up to `7` values below `12` for the sums. -/
def randInst (s : ℕ) : Inst :=
  let (s, n) := rnd s 4
  let (s, items) := (List.range n).foldl (fun (s, items) _ =>
    let (s, w) := rnd s 4
    let (s, p) := rnd s 4
    let (s, l) := rnd s 4
    let (s, D) := randDom s l 4
    (s, items ++ [(w, p, D)])) (s, [])
  let (s, lw) := rnd s 8
  let (s, W) := randDom s lw 12
  let (s, lp) := rnd s 8
  let (_, P) := randDom s lp 12
  mk items W P

#guard (List.range 15).all fun s => agrees (randInst (s * 7919 + 3))

/-! ### Kernel text -/

/-- The formula of an instance as OPB text, by the library's printer. -/
def opbText (I : Inst) : String := Text.printOPB ⟨I.formula, none, none⟩

/-- The proof of an instance as kernel text. -/
def proofText (I : Inst) : String := pbpText I.formula.length I.propagate.proof

/-- The text front end accepts the printed proof against the printed formula. -/
def textAgrees (I : Inst) : Bool := Text.checkOPB (opbText I) (proofText I) == some .noClaim

/-- The cases whose texts were checked by VeriPB and CakePB. -/
def printCases : List Inst := cases ++ [randInst 10, randInst 31, randInst 58, randInst 93]

#guard printCases.all textAgrees

/-- Write the texts of `printCases` to `dir`, for the external checkers. -/
def writeCases (dir : System.FilePath) : IO Unit := do
  for (c, k) in printCases.zipIdx do
    IO.FS.writeFile (dir / s!"trick{k}.opb") (opbText c)
    IO.FS.writeFile (dir / s!"trick{k}.pbp") (proofText c)

end CslibFrontierTests.Logics.Propositional.VeriPBKnapsackTrick
end

/-! ## Logics/Propositional/VeriPBKnapsackTrickDecide.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.VeriPBKnapsackTrickDecide

open Cslib.Logic.PL Cslib.Logic.PL.VeriPB Cslib.Logic.PL.VeriPB.Knapsack.Trick

/-- The instance. -/
def J : Inst :=
  ⟨2, fun j => [2, 3].getD j 0, fun j => [1, 2].getD j 0,
    fun j => [[(0, true), (1, true), (2, true)], [(0, true), (1, true)]].getD j [],
    [(0, true), (1, true), (2, true), (3, true), (4, true)], [(2, true), (3, true)]⟩

theorem removed_eq : J.propagate.removed = [(0, 1)] := by decide +kernel

theorem removedW_eq : J.propagate.removedW = [0, 1, 2] := by decide +kernel

theorem removedP_eq : J.propagate.removedP = [1] := by decide +kernel

/-- The checker accepts the proof, as `Inst.checkRed_propagate` says of every instance. -/
example : checkRed J.formula none J.propagate.proof (some J.pres) = true := by
  decide +kernel

/-- **`x₀ = 1` is unsupported**: no solution takes it. -/
example : ¬ J.SupportedN 0 1 :=
  (J.mem_removed_iff.1 (by rw [removed_eq]; decide)).2.2

/-- **`W = 2` is unsupported.** -/
example : ¬ J.SupportedS false 2 :=
  (J.mem_removedW_iff.1 (by rw [removedW_eq]; decide)).2

/-- **`x₀ = 2` is supported**, the value not being removed. -/
example : J.SupportedN 0 2 := by
  by_contra h
  have := J.mem_removed_iff.2 ⟨by decide, by decide, h⟩
  rw [removed_eq] at this
  simp at this

/-- **An unjustified removal is rejected**: appending `[x₀ ≠ 0]`, which no RUP step derives,
makes the checker reject the proof. -/
example : checkRed J.formula none
    ⟨J.propagate.proof.steps ++ [.step (.rup (Knapsack.clause [(0, false)]) [.neg])], .noClaim⟩
    (some J.pres) = false := by
  decide +kernel

end CslibFrontierTests.Logics.Propositional.VeriPBKnapsackTrickDecide
end
