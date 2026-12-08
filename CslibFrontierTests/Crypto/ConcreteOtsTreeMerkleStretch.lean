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

private theorem bitNotHash_constOn_eq_false {n : ℕ} (w : List Bool) (hw : w.length = n) :
    (bitNotHash w).length ≤ n := by
  simp [bitNotHash, hw]

example {n : ℕ} {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (lamportKeyGen bitNotHash n)).support) :
    keys.1.length ≤ 2 * n * (2 * n + 1) ∧ keys.2.length = 2 * n * (2 * n + 1) :=
  ⟨length_pk_lamportKeyGen_le (B := n) bitNotHash_constOn_eq_false hkeys,
    length_sk_lamportKeyGen hkeys⟩

example {Resource : Type*} {Within : ℕ → Resource → Forger → Prop} {ε : ℕ → Resource → ℝ≥0}
    (r : Resource) (hadmit : Within 0 r lamportZeroForger) (hε : ε 0 r < 1) :
    ¬ Game.SuccWithin
        (fun A m =>
          ProbComp.eval ((lamportScheme bitNotHash bitNotHash_polyTime).eufOneTimeGame A m))
        Within ε :=
  not_succWithin_eufOneTimeGame_lamport_zero bitNotHash_polyTime r hadmit hε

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

example {Resource : Type*} {Within : ℕ → Resource → Forger → Prop} {ε : ℕ → Resource → ℝ≥0}
    (n : ℕ) (r : Resource) (hadmit : Within n r lamportConstForger) (hε : ε n r < 1) :
    ¬ Game.SuccWithin
        (fun A m => ProbComp.eval
          ((lamportScheme replicateTrueHash replicateTrueHash_polyTime).eufOneTimeGame A m))
        Within ε :=
  not_succWithin_eufOneTimeGame_lamport_of_const replicateTrueHash_polyTime n r
    (fun w hw => by simp [replicateTrueHash, hw]) hadmit hε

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

example {TargetResource SourceResource : Type*}
    {TargetWithin : ℕ → TargetResource → Forger → Prop}
    {SourceWithin : ℕ → SourceResource → Inverter → Prop}
    {ε_ow : ℕ → SourceResource → ℝ≥0}
    (hOW : Game.SuccWithin
      (fun B m => ProbComp.eval (inversionGameOn bitNotHash (fun k w => decide (w.length = k)) B m))
      SourceWithin ε_ow)
    (mapRes : ℕ → TargetResource → SourceResource)
    (hwithin : ∀ m r adv, TargetWithin m r adv →
      SourceWithin m (mapRes m r) (lamportInverter bitNotHash bitNotHash_polyTime adv))
    (m : ℕ) (r : TargetResource) (hm : TargetWithin m r oneQueryFlipForger) :
    Game.succProbability
        (ProbComp.eval
          ((lamportScheme bitNotHash bitNotHash_polyTime).eufOneTimeGame oneQueryFlipForger m)) ≤
      (dyadicSize (2 * m) : ℝ≥0) * ε_ow m (mapRes m r) :=
  succWithin_eufOneTimeGame_lamport_of_reduction_within bitNotHash_polyTime
    (fun k w hw => by simp [hw]) hOW mapRes hwithin m r oneQueryFlipForger hm

/-! ### Merkle position binding: converse collision reduction, pigeonhole, and Theorem 8.8 -/

private def tagHash (k x : List Bool) : List Bool :=
  [k.headD false && !x.isEmpty]

private def allLeaves (_ : ℕ) (_ : List Bool) : Bool := true

private def tinyLeaves : ℕ → List (List Bool) := fun _ => [[], [false], [true]]

example (n : ℕ) :
    Game.succProbability (ProbComp.eval (merkleBindingGame tagHash allLeaves
      (constMerkleBindingAdversary tagHash [false] [true]) n)) = 1 :=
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

/-- Input-reading depth-`0` Merkle adversary built from a key-reading collision finder. -/
private def keyBitCollisionFinder : CollisionFinder := fun _ k =>
  pure ([k.headD false], [k.headD false, false])

example {CRResource BindingResource : Type*}
    {CRWithin : ℕ → CRResource → CollisionFinder → Prop}
    {BindingWithin : ℕ → BindingResource → MerkleBindingAdversary → Prop}
    {ε_bind : ℕ → BindingResource → ℝ≥0}
    (hbind : Game.SuccWithin (fun A m => ProbComp.eval (merkleBindingGame tagHash allLeaves A m))
      BindingWithin ε_bind)
    (mapRes : ℕ → CRResource → BindingResource)
    (hwithin : ∀ m r colFinder, CRWithin m r colFinder →
      BindingWithin m (mapRes m r) (collisionToBindingAdversary tagHash colFinder))
    (m : ℕ) (r : CRResource) (hr : CRWithin m r keyBitCollisionFinder) :
    Game.succProbability
        (ProbComp.eval (collisionGame tagHash allLeaves keyBitCollisionFinder m)) ≤
      ε_bind m (mapRes m r) :=
  succWithin_collisionGame_of_merkleBinding hbind mapRes hwithin m r keyBitCollisionFinder hr

example {BindingResource CRResource : Type*}
    {H : List Bool → List Bool → List Bool} (hlen : ∀ k x, (H k x).length = k.length)
    {BindingWithin : ℕ → BindingResource → MerkleBindingAdversary → Prop}
    {CRWithin : ℕ → CRResource → CollisionFinder → Prop}
    {ε_cr : ℕ → CRResource → ℝ≥0}
    (hCR : Game.SuccWithin
      (fun B m => ProbComp.eval (collisionGame H (merkleHashDomain allLeaves) B m)) CRWithin ε_cr)
    (mapRes : ℕ → BindingResource → CRResource)
    (hwithin : ∀ m r adv, BindingWithin m r adv →
      CRWithin m (mapRes m r) (merkleCollisionFinder H adv))
    (m : ℕ) (r : BindingResource) (adv : MerkleBindingAdversary) (hw : BindingWithin m r adv) :
    Game.succProbability (ProbComp.eval (merkleBindingGame H allLeaves adv m)) ≤
      ε_cr m (mapRes m r) :=
  succWithin_merkleBindingGame_of_reduction_within hlen hCR mapRes hwithin m r adv hw

/-! ### PRG stretch: zero boundary, exhaustive seed break, and conditional hybrid step -/

private def prependFalseGen (s : List Bool) : List Bool := false :: s

/-- Input-reading distinguisher checking the leading bit of the candidate word. -/
private def headBitDistinguisher : Distinguisher := fun _ word => pure (word.headD false)

example {Resource : Type*} (Within : ℕ → Resource → Distinguisher → Prop)
    (n : ℕ) (r : Resource) (hw : Within n r headBitDistinguisher) :
    Game.advantage
      (ProbComp.eval (prgRealGame (PRGStretch.stretch prependFalseGen (fun _ => 0))
        headBitDistinguisher n))
      (ProbComp.eval (prgIdealGame (fun m => m + 0) headBitDistinguisher n)) ≤ 0 :=
  PRGStretch.indistinguishableWithin_stretch_zero prependFalseGen (fun _ => rfl) Within
    n r headBitDistinguisher hw

example (n : ℕ) :
    (2 : ℝ≥0)⁻¹ ≤ Game.advantage
      (ProbComp.eval (prgRealGame (PRGStretch.stretch prependFalseGen (fun _ => 1))
        (PRGStretch.exhaustiveSeedDistinguisher prependFalseGen (fun _ => 1)) n))
      (ProbComp.eval (prgIdealGame (fun m => m + 1)
        (PRGStretch.exhaustiveSeedDistinguisher prependFalseGen (fun _ => 1)) n)) := by
  have hge := PRGStretch.exhaustiveSeedDistinguisher_advantage_ge prependFalseGen (fun _ => 1) n
  have hval : (1 : ℝ≥0) - ((2 : ℝ≥0)⁻¹) ^ 1 = (2 : ℝ≥0)⁻¹ := by
    rw [pow_one]
    have h2 : (2 : ℝ≥0) ≠ 0 := by norm_num
    rw [eq_comm]
    refine eq_tsub_of_add_eq ?_
    calc (2 : ℝ≥0)⁻¹ + (2 : ℝ≥0)⁻¹ = 2 * (2 : ℝ≥0)⁻¹ := (two_mul _).symm
      _ = 1 := mul_inv_cancel₀ h2
  rwa [hval] at hge

example {TargetResource SourceResource : Type*}
    {TargetWithin : ℕ → TargetResource → Distinguisher → Prop}
    {SourceWithin : ℕ → SourceResource → Distinguisher → Prop}
    {ε : ℕ → SourceResource → ℝ≥0}
    (hPRG : Game.IndistinguishableWithin
      (fun B m => ProbComp.eval (prgRealGame prependFalseGen B m))
      (fun B m => ProbComp.eval (prgIdealGame (fun m => m + 1) B m))
      SourceWithin ε)
    (mapRes : ℕ → TargetResource → SourceResource)
    (hwithin : ∀ m r adv, TargetWithin m r adv →
      SourceWithin m (mapRes m r) (PRGStretch.reduction prependFalseGen (fun m => m + 2) adv))
    (m : ℕ) (r : TargetResource) (hm : TargetWithin m r headBitDistinguisher) :
    Game.advantage
        (ProbComp.eval (prgRealGame (PRGStretch.stretch prependFalseGen (fun k => k + 2))
          headBitDistinguisher m))
        (ProbComp.eval (prgIdealGame (fun k => k + (k + 2)) headBitDistinguisher m)) ≤
      ((2 * (m + 2) : ℕ) : ℝ≥0) * ε m (mapRes m r) :=
  PRGStretch.indistinguishableWithin_stretch_of_reduction_within (fun k => k + 2)
    hPRG mapRes hwithin m r headBitDistinguisher hm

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

example {TargetResource PRFResource SigResource : Type*}
    (S : IndexedSignatureScheme) (T : S.Seeded)
    (family : List Bool → List Bool → List Bool)
    (depth N inv slotBound sigCap : ℕ → ℕ)
    (hcoins : ComputableInPolyTime
      (fun ((k, input, length) : List Bool × List Bool × ℕ) => prfCoins family k input length)
      (encProd encBits (encProd encBits encUnary)) encBits)
    (hN : ComputableInPolyTime N encUnary encUnary)
    (hdepth : ComputableInPolyTime depth encUnary encUnary)
    (hcap : ∀ n, 2 ≤ S.capacity n) (hdepth_pos : ∀ n, 1 ≤ depth n) (hinv : ∀ n, inv (N n) = n)
    (hwidth : ∀ n, 2 * depth n + 4 ≤ N n) (hkgBudget : ∀ n, T.keyGenBudget n ≤ N n)
    (hsgBudget : ∀ n, ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support, ∀ u ≤ 1, ∀ msg,
      TreeSignature.TreeMsg S n msg → T.signBudget keys.2 u msg ≤ N n)
    (hsigCap : ∀ n, ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support, ∀ u ≤ 1, ∀ msg,
      TreeSignature.TreeMsg S n msg →
      ∀ σ ∈ (ProbComp.eval (S.sign keys.2 u msg)).support, σ.length ≤ sigCap n)
    {TargetWithin : ℕ → TargetResource → Forger → Prop}
    {PRFWithin : ℕ → PRFResource → OracleDistinguisher → Prop}
    {SigWithin : ℕ → SigResource → IndexedForger → Prop}
    {ε_prf : ℕ → PRFResource → ℝ≥0} {ε_sig : ℕ → SigResource → ℝ≥0}
    (hPRF : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame id family B n))
      (fun B n => ProbComp.eval (prfIdealGame id id B n)) PRFWithin ε_prf)
    (hSig : Game.SuccWithin (fun B n => ProbComp.eval (S.indexedEufCmaGame B n)) SigWithin ε_sig)
    (mapPrfRes : ℕ → TargetResource → PRFResource)
    (mapSigRes : ℕ → TargetResource → SigResource)
    (hslot : ∀ n (_ : TargetResource), 2 * depth n ≤ slotBound n)
    (hwithinQ : ∀ n r adv, TargetWithin n r adv → Game.WithinAllQueries n 2 adv)
    (hprfWithin : ∀ n r adv, TargetWithin n r adv →
      PRFWithin (N n) (mapPrfRes n r)
        (coinDistinguisher (TreeSignature.treeCoinAdversary S T depth N inv adv)))
    (hsigWithin : ∀ n r adv, TargetWithin n r adv →
      SigWithin n (mapSigRes n r) (TreeSignature.indexedForger S depth slotBound sigCap adv))
    (n : ℕ) (r : TargetResource) (hr : TargetWithin n r twoQueryTreeForger) :
    Game.succProbability (ProbComp.eval
      ((TreeSignature.scheme S T (prfCoins family) N depth hcoins hN hdepth hcap
        hdepth_pos).eufCmaGame twoQueryTreeForger n)) ≤
      ε_prf (N n) (mapPrfRes n r) +
        (dyadicSize (slotBound n) : ℝ≥0) * ε_sig n (mapSigRes n r) +
        ((2 : ℕ) : ℝ≥0) ^ 2 / 2 ^ (depth n + 1) :=
  TreeSignature.succWithin_eufCmaGame_scheme_of_reduction_within
    S T family depth N inv slotBound sigCap hcoins hN hdepth hcap hdepth_pos hinv hwidth hkgBudget
    hsgBudget hsigCap hPRF hSig mapPrfRes mapSigRes (fun _ _ => 2) hslot
    (fun m r' adv hw _ _ => hwithinQ m r' adv hw _) hprfWithin hsigWithin n r
    twoQueryTreeForger hr

end CslibFrontierTests.Crypto.ConcreteOtsTreeMerkleStretch
