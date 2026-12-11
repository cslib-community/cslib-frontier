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

Against an arbitrary estimator the payoff is computed in closed form, which fixes the signs and
the powers of the ratio: at depth `0` it is `b / 2 + s (1 - b)` for the direction `s`, and in the
conjunction game it is `b / 4 + (a - b) / 2 + (1 - t)`. Completeness at depth `0` holds against
every estimator, and the honest prover of the conjunction is paid exactly `r ^ 2` against the
estimator that announces the answers of its tree. Completeness also holds for the conjunction, at
one input and over the point mass with `γ = 0`; there the stability hypothesis is not vacuous, and
it follows from Observation A.7.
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

/-- The hypothesis `hroot` of `Game.expectedPayoff_ofAnswers_le`, with `L` constantly `true`:
announcing `true` agrees with the root answer of the prover's own tree, and `true` is `L`. So the
prover is paid at most `r ^ 2`. -/
example : andGame.expectedPayoff (andProver true)
    (andGame.ofAnswers fun k x v => andGame.treeValue true andTuples (fun _ => true) x k v) () ≤
      andGame.ratio ^ 2 := by
  have h := andGame.expectedPayoff_ofAnswers_le (fun _ => true)
    (andGame.consistent_treeValue (isContextFree_andProver true) ()) fun _ => rfl
  simpa [andProver, show andGame.depth = 1 from rfl] using h

/-- Announcing `false` against the same estimator pays exactly `0`. -/
example : andGame.expectedPayoff (andProver false)
    (andGame.ofAnswers fun k x v => andGame.treeValue false andTuples (fun _ => true) x k v) () =
      0 := by
  have h := andGame.expectedPayoff_ofAnswers
    (andGame.consistent_treeValue (isContextFree_andProver false) ())
  refine h.trans ?_
  simp [Game.treeValue, andGame, andProver, andTuples]


/-! ### The announced bit selects the decomposition -/

/-- The conjunction game with the reading of Figure 2 at the root: in the `false` branch the root
combines its answers into the complement of their conjunction. Elsewhere it is `andGame`. -/
noncomputable def notAndGame : Game Unit (Option (Fin 2)) (Fin 2) 2 :=
  { andGame with
    combine := fun c k _ _ z => if !c && k = 1 then !(z 0 && z 1) else z 0 && z 1 }

/-- An estimator with fixed declarations: the initial estimate is `false`, and every round's
distribution is the point mass at all answers `true`. -/
noncomputable def fixedEstimator : Estimator Unit (Option (Fin 2)) 2 where
  init _ _ := PMF.pure false
  dist _ _ _ _ _ := PMF.pure fun _ => true

/-- Announcing `false` in `notAndGame` against `fixedEstimator`: the initial reward is `r ^ 2`, the
root round compares the complement `false` of the conjunction of the two `true` answers with the
initial estimate `0`, and the leaf round compares the proof bit `true` with the estimate `1`. The
payoff is `r ^ 2 = 1 / 4`. Since the `false` branch complements only at level `1`, this also checks
the level the root is handed: at any other level the root combines into the plain conjunction, and
the payoff is `3 / 4`. -/
example : notAndGame.expectedPayoff (andProver false) fixedEstimator () = 1 / 4 := by
  rw [Game.expectedPayoff_eq, Game.initReward_eq, show notAndGame.depth = 0 + 1 from rfl,
    Game.roundsFrom_succ, Game.roundsFrom_zero, Game.roundReward_eq, Game.roundReward_eq,
    Exchange.estimate_mk_nil, Exchange.estimate_push, Exchange.parent_push]
  simp only [fixedEstimator, PMF.pure_map]
  simp [notAndGame, andGame, andProver, andTuples, Game.ratio, PMF.pure_apply]
  norm_num

/-- The same prover and estimator in `andGame`, which ignores the announced bit as a game that
always selected the `true` branch would: the root round now pays `r (1 - 0)`, and the payoff is
`r ^ 2 + r = 3 / 4`. So the payoff above depends on the branch the announced bit selects. -/
example : andGame.expectedPayoff (andProver false) fixedEstimator () = 3 / 4 := by
  rw [Game.expectedPayoff_eq, Game.initReward_eq, show andGame.depth = 0 + 1 from rfl,
    Game.roundsFrom_succ, Game.roundsFrom_zero, Game.roundReward_eq, Game.roundReward_eq,
    Exchange.estimate_mk_nil, Exchange.estimate_push, Exchange.parent_push]
  simp only [fixedEstimator, PMF.pure_map]
  simp [andGame, andProver, andTuples, Game.ratio, PMF.pure_apply]
  norm_num

/-! ### The payoff against any estimator, and completeness -/

/-- A prover that announces `true`, gives the direction `s`, and whose proof bit is `true`. -/
def leafProverDir (s : SignType) : Prover Unit Unit Unit 1 where
  claim _ := true
  dir _ _ := s
  tuple _ _ _ := ()
  index _ _ _ := 0
  proof _ _ := true

/-- Against any estimator, with `b` the initial mass on `true`, the payoff at depth `0` is
`b / 2 + s (1 - b)`: the initial reward `r b` and the leaf reward `s (1 - b)`. -/
theorem expectedPayoff_leafProverDir (s : SignType) (B : Estimator Unit Unit 1) :
    leafGame.expectedPayoff (leafProverDir s) B () =
      (B.init () true true).toReal / 2 + (s : ℝ) * (1 - (B.init () true true).toReal) := by
  rw [Game.expectedPayoff_eq, Game.initReward_eq, show leafGame.depth = 0 from rfl,
    Game.roundsFrom_zero, Game.roundReward_eq,
    Exchange.estimate_mk_nil, Exchange.parent_mk_nil]
  simp only [leafGame, leafProverDir, Game.ratio]
  norm_num
  ring

/-- With direction `1` the payoff is `b / 2 + (1 - b)`. -/
example (B : Estimator Unit Unit 1) :
    leafGame.expectedPayoff (leafProverDir 1) B () =
      (B.init () true true).toReal / 2 + (1 - (B.init () true true).toReal) := by
  rw [expectedPayoff_leafProverDir]
  simp

/-- With direction `-1` the payoff is `b / 2 - (1 - b)`. -/
example (B : Estimator Unit Unit 1) :
    leafGame.expectedPayoff (leafProverDir (-1)) B () =
      (B.init () true true).toReal / 2 - (1 - (B.init () true true).toReal) := by
  rw [expectedPayoff_leafProverDir]
  simp
  ring

/-- At depth `0` no query lies below the root. -/
theorem not_visits_leafGame {T : ℕ → Unit → Unit → Fin 1 → Unit} {k : ℕ} {v : Unit} :
    ¬ leafGame.Visits T () (k + 1) v := by
  intro h
  have : ∀ {n w}, leafGame.Visits T () n w → n = 0 := by
    intro n w hw
    induction hw with
    | root => rfl
    | child i _ ih => exact absurd ih (Nat.succ_ne_zero _)
  exact Nat.succ_ne_zero k (this h)

/-- Completeness at depth `0`: the honest prover for the proof bit `true` is paid at least
`r = 1 / 2` against every estimator. -/
example (B : Estimator Unit Unit 1) :
    (1 : ℝ) / 2 ≤ leafGame.expectedPayoff
      (leafGame.honestProver (fun _ _ _ _ => ()) (fun _ _ => true) (fun _ _ _ => true)) B () := by
  have h := leafGame.le_expectedPayoff_honestProver (by norm_num [leafGame])
    (T := fun _ _ _ _ => ()) (u := fun _ _ => true) (g := fun _ _ _ => true) (x := ())
    ⟨fun _ _ hv => absurd hv not_visits_leafGame, fun _ _ => rfl⟩
    (fun _ _ hv => absurd hv not_visits_leafGame) B
  refine le_trans (le_of_eq ?_) h
  norm_num [Game.ratio, leafGame]

/-- A prover that announces `true`, gives the direction `1`, asks the two leaves, always recurses
on the first, and whose proof bits are both `true`. -/
def andProverOne : Prover Unit (Option (Fin 2)) (Fin 2) 2 where
  claim _ := true
  dir _ _ := 1
  tuple _ _ := andTuples 0 () none
  index _ _ _ := 0
  proof _ _ := true

/-- The probability that both answers are `true` is the mass of the point `(true, true)`. -/
theorem toReal_map_and_true (P : PMF (BitString 2)) :
    ((P.map fun z => z 0 && z 1) true).toReal = (P fun _ => true).toReal := by
  rw [PMF.map_apply, tsum_eq_single (fun _ => true)]
  · simp
  · intro z hz
    have : (z 0 && z 1) = false := by
      by_contra h
      simp only [Bool.not_eq_false, Bool.and_eq_true] at h
      exact hz (funext fun i => by fin_cases i <;> simp [h.1, h.2])
    simp [this]

/-- Against any estimator, with `b` the initial mass on `true`, `a` the mass of the root
distribution on both answers `true` and `t` its mass on the first answer `true`, the payoff is
`b / 4 + (a - b) / 2 + (1 - t)`. -/
example (B : Estimator Unit (Option (Fin 2)) 2) :
    andGame.expectedPayoff andProverOne B () =
      (B.init () true true).toReal / 4 +
        ((B.dist () true ⟨B.init () true, []⟩ 1 (andTuples 0 () none) fun _ => true).toReal -
          (B.init () true true).toReal) / 2 +
        (1 - (((B.dist () true ⟨B.init () true, []⟩ 1 (andTuples 0 () none)).map
          fun z => z 0) true).toReal) := by
  rw [Game.expectedPayoff_eq, Game.initReward_eq, show andGame.depth = 0 + 1 from rfl,
    Game.roundsFrom_succ, Game.roundsFrom_zero, Game.roundReward_eq, Game.roundReward_eq,
    Exchange.estimate_mk_nil, Exchange.estimate_push, Exchange.parent_push]
  simp only [andProverOne, andGame, Game.ratio]
  rw [toReal_map_and_true]
  simp only [andTuples]
  norm_num
  ring

/-- The answers of the conjunction tree with both proof bits `true`. -/
noncomputable def andAnswers : ℕ → Unit → Option (Fin 2) → Bool :=
  fun k x v => andGame.treeValue true andTuples (fun _ => true) x k v

/-- The conjunction tree is correct on its input. -/
theorem isProvableAt_andAnswers :
    andGame.IsProvableAt andTuples (fun _ _ => true) andAnswers () :=
  ⟨fun k v _ => by cases k <;> simp [andAnswers, Game.treeValue, andGame, andTuples],
    fun _ _ => rfl⟩

/-- The honest prover for the conjunction, against the estimator that announces the answers of its
tree, is paid exactly `r ^ 2`, which is `1 / 4`. -/
example : andGame.expectedPayoff (andGame.honestProver andTuples (fun _ _ => true) andAnswers)
    (andGame.ofAnswers andAnswers) () = 1 / 4 := by
  rw [andGame.expectedPayoff_honestProver_ofAnswers isProvableAt_andAnswers]
  norm_num [Game.ratio, andGame]

/-- The conjunction tree is `2`-stable: its one inner node has fractional block sensitivity at most
`2`, the number of coordinates, so it is `2`-stable by Observation A.7. Unlike at depth `0`, the
stability hypothesis of completeness is not vacuous here. -/
theorem isStableAlong_andAnswers : andGame.IsStableAlong andTuples andAnswers () :=
  fun _ _ _ => QueryComplexity.isMarginallyStableAt_iff_fractionalBlockSensitivityAt_le.2
    ((QueryComplexity.fractionalBlockSensitivityAt_le_card _ _).trans (by norm_num [andGame]))

/-- Completeness at depth `1`: the honest prover of the conjunction is paid at least `r ^ 2`,
which is `1 / 4`, against every estimator. -/
example (B : Estimator Unit (Option (Fin 2)) 2) :
    (1 : ℝ) / 4 ≤ andGame.expectedPayoff
      (andGame.honestProver andTuples (fun _ _ => true) andAnswers) B () := by
  refine le_trans (le_of_eq ?_) (andGame.le_expectedPayoff_honestProver (by norm_num [andGame])
    isProvableAt_andAnswers isStableAlong_andAnswers B)
  norm_num [Game.ratio, andGame]

/-- The same over the point mass at the one input, with `γ = 0`: with probability `1`, the honest
prover is paid at least `r ^ 2` against every estimator. -/
example :
    1 ≤ (PMF.pure ()).toOuterMeasure {x | ∀ B : Estimator Unit (Option (Fin 2)) 2,
      andGame.ratio ^ (andGame.depth + 1) ≤ andGame.expectedPayoff
        (andGame.honestProver andTuples (fun _ _ => true) andAnswers) B x} := by
  have h := andGame.le_toOuterMeasure_le_expectedPayoff_honestProver (by norm_num [andGame])
    (PMF.pure ()) 0 (T := andTuples) (u := fun _ _ => true) (g := andAnswers)
    (by simp [isProvableAt_andAnswers]) (by simp [isStableAlong_andAnswers])
  simpa using h

end CslibFrontierTests.ProverEstimator
