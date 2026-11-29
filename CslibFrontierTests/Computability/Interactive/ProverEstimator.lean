/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Interactive.ProverEstimator

/-!
# Tests for the prover-estimator game

The edge cases first: a game of depth `0`, where the root is a leaf; the stability parameter
`ρ = 0`, where the reward ratio is `0`; and a prover for which no answers are consistent, because
its subqueries depend on the estimator's initial estimate. Then a game of depth `1` whose root
combines two proof bits by conjunction, with both proof bits `true`: announcing `true` gives
exactly `r ^ 2`, and announcing `false` gives exactly `0`.
-/

public section

namespace CslibFrontierTests.ProverEstimator

open Cslib Cslib.Interactive.ProverEstimator

/-! ### Depth `0` -/

/-- A game of depth `0` with `ρ = 2`: the root is a leaf, whose verdict is the proof bit. -/
noncomputable def leafGame : Game Unit Unit Unit 1 where
  depth := 0
  stability := 2
  root _ := ()
  combine _ _ _ _ _ := false
  verdict _ _ u := u ()

/-- A prover that announces `b` and whose proof bit is `true`. -/
def leafProver (b : Bool) : Prover Unit Unit Unit 1 where
  claim _ := b
  dir _ _ := 1
  tuple _ _ _ := ()
  index _ _ _ := 0
  proof _ _ := true

/-- At depth `0`, against the estimator that announces the leaf's verdict, announcing the
verdict `true` pays exactly `r = 1 / 2`. -/
example : leafGame.expectedPayoff (leafProver true)
    (leafGame.ofAnswers fun k x v =>
      leafGame.treeValue true (fun _ _ _ _ => ()) (fun _ => true) x k v) () = 1 / 2 := by
  have h := leafGame.expectedPayoff_ofAnswers
    (leafGame.consistent_treeValue (A := leafProver true) (T := fun _ _ _ _ => ())
      (fun _ _ => rfl) ())
  refine h.trans ?_
  simp [Game.ratio, Game.treeValue, leafGame, leafProver]

/-! ### `ρ = 0` -/

/-- With `ρ = 0` the reward ratio is `0`, so against an estimator that announces consistent
answers every prover's expected payoff is `0`. -/
example {Input Query ProofIx : Type} {q : ℕ} {G : Game Input Query ProofIx q}
    (h0 : G.stability = 0) {g : ℕ → Input → Query → Bool} {A : Prover Input Query ProofIx q}
    {x : Input} (hg : G.Consistent g A x) : G.expectedPayoff A (G.ofAnswers g) x = 0 := by
  rw [G.expectedPayoff_ofAnswers hg, Game.ratio, h0]
  simp

/-! ### No consistent answers -/

/-- A game of depth `1` and width `1`: a node takes the value of its one subquery, and a leaf
query is its own verdict. -/
noncomputable def copyGame : Game Unit Bool Unit 1 where
  depth := 1
  stability := 1
  root _ := true
  combine _ _ _ _ z := z 0
  verdict _ v _ := v

open Classical in
/-- A prover whose subquery at the root is `true` when the initial estimate is the point mass at
`true`, and `false` otherwise. -/
noncomputable def switchProver : Prover Unit Bool Unit 1 where
  claim _ := true
  dir _ _ := 1
  tuple _ e _ := if e.init true = 1 then true else false
  index _ _ _ := 0
  proof _ _ := true

/-- No answers are consistent with `switchProver`: the root answer would have to be both `true`
and `false`. -/
example : ¬ ∃ g, copyGame.Consistent g switchProver () := by
  rintro ⟨g, hg⟩
  have n1 : g 0 () true = g 1 () true := by
    simpa [copyGame, switchProver, PMF.pure_apply] using hg.node 0 ⟨PMF.pure true, []⟩ (.init _)
  have n2 : g 0 () false = g 1 () true := by
    simpa [copyGame, switchProver, PMF.pure_apply] using hg.node 0 ⟨PMF.pure false, []⟩ (.init _)
  have l1 : true = g 0 () true := by
    simpa [copyGame, switchProver, PMF.pure_apply] using
      hg.leaf _ (.step (PMF.pure fun _ => true) (.init (G := copyGame) (PMF.pure true)))
  have l2 : false = g 0 () false := by
    simpa [copyGame, switchProver, PMF.pure_apply] using
      hg.leaf _ (.step (PMF.pure fun _ => true) (.init (G := copyGame) (PMF.pure false)))
  exact absurd ((l1.trans n1).trans (l2.trans n2).symm) (by decide)

/-! ### A conjunction of two proof bits -/

/-- A game of depth `1` and width `2` with `ρ = 2`: the root query `none` is the conjunction of the
two leaf queries `some 0` and `some 1`, and the leaf `some i` is the proof bit `i`. -/
noncomputable def andGame : Game Unit (Option (Fin 2)) (Fin 2) 2 where
  depth := 1
  stability := 2
  root _ := none
  combine _ _ _ _ z := z 0 && z 1
  verdict _ v u := match v with
    | some i => u i
    | none => false

/-- The prover's subqueries: the two leaves. -/
def andTuples : ℕ → Unit → Option (Fin 2) → Fin 2 → Option (Fin 2) := fun _ _ _ i => some i

/-- A prover that announces `c`, asks the two leaves, and whose proof bits are both `true`. -/
def andProver (c : Bool) : Prover Unit (Option (Fin 2)) (Fin 2) 2 where
  claim _ := c
  dir _ _ := 1
  tuple _ _ := andTuples 0 () none
  index _ _ _ := 0
  proof _ _ := true

theorem isContextFree_andProver (c : Bool) : andGame.IsContextFree (andProver c) andTuples :=
  fun _ _ => rfl

/-- Announcing `true` against the estimator that announces the values of the prover's own tree
pays exactly `r ^ 2`, which is `1 / 4`. -/
example : andGame.expectedPayoff (andProver true)
    (andGame.ofAnswers fun k x v => andGame.treeValue true andTuples (fun _ => true) x k v) () =
      andGame.ratio ^ 2 ∧ andGame.ratio ^ 2 = 1 / 4 := by
  have h := andGame.expectedPayoff_ofAnswers
    (andGame.consistent_treeValue (isContextFree_andProver true) ())
  refine ⟨?_, by norm_num [Game.ratio, andGame]⟩
  refine h.trans ?_
  simp [Game.treeValue, andGame, andProver, andTuples]

/-- Announcing `false` against the same estimator pays exactly `0`. -/
example : andGame.expectedPayoff (andProver false)
    (andGame.ofAnswers fun k x v => andGame.treeValue false andTuples (fun _ => true) x k v) () =
      0 := by
  have h := andGame.expectedPayoff_ofAnswers
    (andGame.consistent_treeValue (isContextFree_andProver false) ())
  refine h.trans ?_
  simp [Game.treeValue, andGame, andProver, andTuples]

end CslibFrontierTests.ProverEstimator
