/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.CollisionResistant.Concrete
import CslibFrontier.Crypto.Computational.MerkleTree.Concrete
import CslibFrontier.Crypto.Computational.OneTimeSignature.Concrete
import CslibFrontier.Crypto.Computational.Stretch.Concrete
import CslibFrontier.Crypto.Computational.TreeSignature.Concrete
import CslibFrontier.Tactic.PolyTime

/-!
# Concrete size, query-accounting, impossibility, and conditional-reduction tests

Regression tests covering `OneTimeSignature.Concrete`, `MerkleTree.Concrete`, `Stretch.Concrete`,
and `TreeSignature.Concrete` using non-exported (`private`) declarations and non-trivial
input-reading witnesses (`#4088`, `#5285`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteOtsTreeMerkleStretch

open Cslib Cslib.Crypto Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Lamport one-time signature concrete bounds and attacks -/

private def bitNotHash (w : List Bool) : List Bool :=
  w.map not

private theorem bitNotHash_polyTime : ComputableInPolyTime bitNotHash encBits encBits := by
  have hmap : ComputableInPolyTime bitNotHash (encList encBool) (encList encBool) :=
    ComputableInPolyTime.mapWith
      ((ComputableInPolyTime.of_finite (encIn := encBool) (encOut := encBool) not).comp
        (ComputableInPolyTime.snd encBool encBool))
      (ComputableInPolyTime.const true) ComputableInPolyTime.id'
  exact (bits_encList_polyTime encBool).2.comp (hmap.comp (bits_encList_polyTime encBool).1)

private theorem length_bitNotHash_le {n : ℕ} (w : List Bool) (hw : w.length = n) :
    (bitNotHash w).length ≤ n := by
  simp [bitNotHash, hw]

example {n : ℕ} {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (lamportKeyGen bitNotHash n)).support) :
    keys.1.length ≤ 2 * n * (2 * n + 1) ∧ keys.2.length = 2 * n * (2 * n + 1) :=
  ⟨length_pk_lamportKeyGen_le (B := n) length_bitNotHash_le hkeys,
    length_sk_lamportKeyGen hkeys⟩

-- At `n = 0` even zero-query forgers win: no bound below `1` holds for that class.
example :
    ¬ Game.SuccWithin
        (fun A m =>
          ProbComp.eval ((lamportScheme bitNotHash bitNotHash_polyTime).eufOneTimeGame A m))
        (fun m (_ : Unit) A => Game.WithinAllQueries m 0 A) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_succWithin_eufOneTimeGame_lamport_zero bitNotHash_polyTime ()
    (withinAllQueries_lamportConstForger 0) (by norm_num)

private def replicateTrueHash (w : List Bool) : List Bool :=
  List.replicate w.length true

private theorem replicateTrueHash_polyTime :
    ComputableInPolyTime replicateTrueHash encBits encBits := by
  unfold replicateTrueHash
  have hrep : ComputableInPolyTime (fun len : ℕ => List.replicate len true) encUnary encBits := by
    polytime
  exact hrep.comp (ComputableInPolyTime.length_bits)

example (n : ℕ) :
    Game.succProbability (ProbComp.eval
      ((lamportScheme replicateTrueHash replicateTrueHash_polyTime).eufOneTimeGame
        lamportConstForger n)) = 1 :=
  succProbability_eufOneTimeGame_lamport_eq_one_of_const replicateTrueHash_polyTime fun w hw => by
    simp [replicateTrueHash, hw]

-- For a hash that is constant on `n`-bit words, zero-query forgers win at every `n`.
example (n : ℕ) :
    ¬ Game.SuccWithin
        (fun A m => ProbComp.eval
          ((lamportScheme replicateTrueHash replicateTrueHash_polyTime).eufOneTimeGame A m))
        (fun m (_ : Unit) A => Game.WithinAllQueries m 0 A) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_succWithin_eufOneTimeGame_lamport_of_const replicateTrueHash_polyTime n ()
    (fun w hw => by simp [replicateTrueHash, hw]) (withinAllQueries_lamportConstForger n)
    (by norm_num)

/-- One-query input-reading Lamport forger querying `0^n` and forging with flipped leading bit. -/
private def oneQueryFlipForger : Forger := fun n pk => do
  let sig ← ProbOracleComp.query ((), List.replicate n false)
  return ((!pk.headD false) :: List.replicate (n - 1) false, sig)

example (n : ℕ) : Game.WithinAllQueries n 1 oneQueryFlipForger := by
  intro _
  unfold oneQueryFlipForger
  have hq : ProbOracleComp.IsQueryBounded
      (ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
        ((), List.replicate n false)) 1 :=
    ProbOracleComp.IsQueryBounded.query _
  exact (hq.bind (m := 0) fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega)

/-! ### Merkle position binding: converse collision reduction, pigeonhole, and Theorem 8.8 -/

private def tagHash (k x : List Bool) : List Bool :=
  [k.headD false && !x.isEmpty]

private def allLeaves (_ : ℕ) (_ : List Bool) : Bool := true

private def tinyLeaves : ℕ → List (List Bool) := fun _ => [[], [false], [true]]

example (n : ℕ) :
    Game.succProbability (ProbComp.eval (merkleBindingGame tagHash allLeaves
      (collisionToBindingAdversary tagHash (constPairCollisionFinder [false] [true])) n)) = 1 :=
  succProbability_merkleBindingGame_const_eq_one tagHash allLeaves
    (by decide) rfl rfl fun k _ => rfl

example {Resource : Type*} {Within : ℕ → Resource → MerkleBindingAdversary → Prop}
    {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r : Resource)
    (hadmit : Within n r
      (collisionToBindingAdversary tagHash (bruteForceCollisionFinder tagHash tinyLeaves)))
    (hlt1 : ε n r < 1) :
    ¬ Game.SuccWithin (fun A m => ProbComp.eval (merkleBindingGame tagHash allLeaves A m))
      Within ε :=
  not_succWithin_merkleBindingGame_of_bruteForce n (ℓ := fun _ => 1) (msgs := tinyLeaves)
    (fun _ _ _ _ => rfl) (by dsimp [tinyLeaves]; decide) (by dsimp [tinyLeaves]; decide)
    (fun _ _ => rfl) r hadmit hlt1

/-! ### PRG stretch: zero boundary, exhaustive seed break, and conditional hybrid step -/

private def prependFalseGen (s : List Bool) : List Bool := false :: s

/-- Input-reading distinguisher checking the leading bit of the candidate word. -/
private def headBitDistinguisher : Distinguisher := fun _ word => pure (word.headD false)

-- With zero expansion, an input-reading distinguisher has advantage `0` in the class of all
-- distinguishers.
example (n : ℕ) :
    Game.advantage
      (ProbComp.eval (prgRealGame (PRGStretch.stretch prependFalseGen (fun _ => 0))
        headBitDistinguisher n))
      (ProbComp.eval (prgIdealGame (fun m => m + 0) headBitDistinguisher n)) ≤ 0 :=
  PRGStretch.indistinguishableWithin_stretch_zero prependFalseGen (fun _ => rfl)
    (fun _ (_ : Unit) _ => True) n () headBitDistinguisher trivial

example (n : ℕ) :
    (2 : ℝ≥0)⁻¹ ≤ Game.advantage
      (ProbComp.eval (prgRealGame (PRGStretch.stretch prependFalseGen (fun _ => 1))
        (generatorImageDist (PRGStretch.stretch prependFalseGen (fun _ => 1))) n))
      (ProbComp.eval (prgIdealGame (fun m => m + 1)
        (generatorImageDist (PRGStretch.stretch prependFalseGen (fun _ => 1))) n)) := by
  have hge := PRGStretch.advantage_stretch_generatorImageDist_ge prependFalseGen (fun _ => 1) n
  have hval : (1 : ℝ≥0) - ((2 : ℝ≥0)⁻¹) ^ 1 = (2 : ℝ≥0)⁻¹ := by
    rw [pow_one]
    have h2 : (2 : ℝ≥0) ≠ 0 := by norm_num
    rw [eq_comm]
    refine eq_tsub_of_add_eq ?_
    calc (2 : ℝ≥0)⁻¹ + (2 : ℝ≥0)⁻¹ = 2 * (2 : ℝ≥0)⁻¹ := (two_mul _).symm
      _ = 1 := mul_inv_cancel₀ h2
  rwa [hval] at hge

/-! ### Tree signatures: real 2-query forger, query accounting, and conditional transfer -/

/-- Two-query adaptive tree forger submitting `0^n` and `1^n` before forging `false :: 1^(n-1)`. -/
private def twoQueryTreeForger : Forger := fun n _ => do
  let s0 ← ProbOracleComp.query ((), List.replicate n false)
  let s1 ← ProbOracleComp.query ((), List.replicate n true)
  return (false :: List.replicate (n - 1) true, if s0.isEmpty then s1 else s0)

private theorem withinAllQueries_twoQueryTreeForger (n : ℕ) :
    Game.WithinAllQueries n 2 twoQueryTreeForger := by
  intro _
  unfold twoQueryTreeForger
  have hq0 : ProbOracleComp.IsQueryBounded
      (ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
        ((), List.replicate n false)) 1 :=
    ProbOracleComp.IsQueryBounded.query _
  have hq1 : ProbOracleComp.IsQueryBounded
      (ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
        ((), List.replicate n true)) 1 :=
    ProbOracleComp.IsQueryBounded.query _
  exact (hq0.bind (m := 1) fun _ =>
    (hq1.bind (m := 0) fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega)).mono
    (by omega)

example (S : IndexedSignatureScheme) (T : S.Seeded) (depth slotBound sigCap : ℕ → ℕ)
    (n : ℕ) (hdepth_pos : 1 ≤ depth n) :
    Game.WithinAllQueries n (2 * depth n)
        (TreeSignature.indexedForger S depth slotBound sigCap twoQueryTreeForger) ∧
      (TreeSignature.simulateTreeGame S T depth twoQueryTreeForger n).IsQueryBounded
        (1 + 2 * (2 * (depth n - 1) + 2)) :=
  ⟨TreeSignature.withinAllQueries_indexedForger S depth slotBound sigCap twoQueryTreeForger
      hdepth_pos (withinAllQueries_twoQueryTreeForger n),
    TreeSignature.isQueryBounded_simulateTreeGame S T depth twoQueryTreeForger
      (withinAllQueries_twoQueryTreeForger n)⟩

end CslibFrontierTests.Crypto.ConcreteOtsTreeMerkleStretch
