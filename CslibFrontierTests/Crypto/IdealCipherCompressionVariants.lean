/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Primitives.IdealCipher.CompressionVariants
import CslibFrontier.Languages.Probabilistic.Notation
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import CslibFrontier.Languages.Probabilistic.IdealCipher
import CslibFrontier.Crypto.Primitives.Hash.BlockCipherCompression
import CslibFrontier.Crypto.Primitives.IdealCipher.Compression

/-!
# Ideal-Cipher Compression and Insecure Variants Tests

Consolidated tests for Davies–Meyer ideal-cipher compression and insecure block-cipher
compression variants, preserving the choice-free axiom guard for `keyMaskedInput_collision`.
-/

set_option linter.privateModule false

section

open Cslib Cslib.Crypto.BlockCipherCompression Cslib.IdealCipher Cslib.OracleComp Cslib.Probability

namespace IdealCipherCompressionVariantsTests

/-- Explicit 2-query collision finder for `keyMasked` (`h₄` with arguments swapped) on `n`-bit
strings. -/
def bitStringH4Adversary (n : ℕ) : CollisionFinder (BitString n) (BitString n) :=
  keyMaskedAdversary (fun _ => false) (fun _ => true) (fun _ => false)

/-- Explicit 2-query collision finder for `keyMaskedInput` (`h₅`) on `n`-bit strings. -/
def bitStringH5Adversary (n : ℕ) : CollisionFinder (BitString n) (BitString n) :=
  keyMaskedInputAdversary (fun _ => false) (fun _ => true) (fun _ => false)

theorem bitStringH4Adversary_wins {n : ℕ} (hn : 1 ≤ n) :
    Pr[collisionGame (keyMasked (B := BitString n)) (bitStringH4Adversary n)] = 1 := by
  have hk : (fun _ : Fin n => false) ≠ (fun _ : Fin n => true) := by
    intro h
    have := congrFun h ⟨0, hn⟩
    simp at this
  rw [bitStringH4Adversary, keyMaskedAdversary_wins hk]
  simp

theorem bitStringH5Adversary_wins {n : ℕ} (hn : 1 ≤ n) :
    Pr[collisionGame (keyMaskedInput (B := BitString n)) (bitStringH5Adversary n)] = 1 := by
  have hk : (fun _ : Fin n => false) ≠ (fun _ : Fin n => true) := by
    intro h
    have := congrFun h ⟨0, hn⟩
    simp at this
  rw [bitStringH5Adversary, keyMaskedInputAdversary_wins hk]
  simp

example :
    collisionGame (keyMasked (B := ZMod 16)) (keyMaskedAdversary (0 : ZMod 16) 1 0) =
      PMF.pure true :=
  keyMaskedAdversary_wins (by decide) 0

example :
    collisionGame (keyMaskedInput (B := ZMod 16))
        (keyMaskedInputAdversary (0 : ZMod 16) 1 0) = PMF.pure true :=
  keyMaskedInputAdversary_wins (by decide) 0

instance : Fact (1 < 16) := ⟨by norm_num⟩

example : ∃ A : CollisionFinder (ZMod 16) (ZMod 16),
    A.IsQueryBounded 2 ∧ Pr[collisionGame (keyMasked (B := ZMod 16)) A] = 1 :=
  exists_collisionFinder_keyMasked

example : ∃ A : CollisionFinder (ZMod 16) (ZMod 16),
    A.IsQueryBounded 2 ∧ Pr[collisionGame (keyMaskedInput (B := ZMod 16)) A] = 1 :=
  exists_collisionFinder_keyMaskedInput

example : ¬ ∃ A : CollisionFinder (ZMod 16) (ZMod 16),
    A.IsQueryBounded 2 ∧
      Pr[collisionGame (daviesMeyer (K := ZMod 16) (B := ZMod 16)) A] = 1 := by
  rintro ⟨A, hA, h1⟩
  have h := daviesMeyer_collisionGame_mul_le hA
  have hcard : Fintype.card (ZMod 16) = 16 := ZMod.card 16
  rw [hcard, h1] at h
  norm_num at h

private def xorCipher2 (k : BitString 2) : Equiv.Perm (BitString 2) :=
  Equiv.addLeft k

example :
    (![false, false], -![false, false] + (xorCipher2 ![false, false]).symm (0 - ![false, false])) ≠
      (![true, true], -![true, true] + (xorCipher2 ![true, true]).symm (0 - ![true, true])) :=
  (keyMaskedInput_collision xorCipher2 (k := ![false, false]) (k' := ![true, true])
    (by decide) 0).1

example :
    keyMaskedInput xorCipher2 (![false, false], ![false, false]) =
      keyMaskedInput xorCipher2 (![true, true], ![true, true]) := by
  decide

private def swapCipher (k : ZMod 5) : Equiv.Perm (ZMod 5) :=
  Equiv.swap k (k + 1)

example : ∀ k y : ZMod 5,
    keyMaskedInput swapCipher (k, -k + (swapCipher k).symm (y - k)) = y := by
  decide

example : keyMaskedInput swapCipher (1, 1) = 2 ∧ keyMaskedInput swapCipher (3, 0) = 2 := by
  decide

private theorem collisionGame_eq_pure_false_of_subsingleton {Key Block : Type} [DecidableEq Key]
    [Fintype Key] [DecidableEq Block] [Fintype Block] [Nonempty Block] [Subsingleton Key]
    [Subsingleton Block]
    (H : (Key → Equiv.Perm Block) → Key × Block → Block) (A : CollisionFinder Key Block) :
    collisionGame H A = PMF.pure false := by
  unfold collisionGame
  have hcol : ∀ (E : Key → Equiv.Perm Block) (x₁ x₂ : Key × Block),
      collides x₁ x₂ (H E x₁) (H E x₂) = false := by
    intro E x₁ x₂
    simp [collides, Subsingleton.elim x₁ x₂]
  have hmap : ∀ E : Key → Equiv.Perm Block,
      ((OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle fun (q : Query Key Block) =>
          PMF.pure (Cslib.RandomPermutation.evalPerm (E q.1) q.2)) A).map
        fun (x₁, x₂) => collides x₁ x₂ (H E x₁) (H E x₂)) = PMF.pure false := by
    intro E
    simp_rw [hcol]
    exact PMF.map_const _ false
  simp_rw [hmap]
  exact PMF.bind_const _ (PMF.pure false)

example (A : CollisionFinder Unit Unit) :
    Pr[collisionGame (keyMasked (B := Unit)) A] = 0 := by
  rw [collisionGame_eq_pure_false_of_subsingleton]
  simp

section
set_option linter.hashCommand false

/-- info: 'Cslib.Crypto.BlockCipherCompression.keyMaskedInput_collision' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cslib.Crypto.BlockCipherCompression.keyMaskedInput_collision
end

end IdealCipherCompressionVariantsTests

end

namespace CslibFrontierTests.Crypto.Merged.IdealCipherCompression

open Cslib Cslib.OracleComp Cslib.Crypto.BlockCipherCompression Cslib.Probability
  Cslib.IdealCipher Cslib.RandomPermutation

def E1 : Fin 2 → Equiv.Perm (ZMod 2) := fun _ => Equiv.refl _
def E2 : Fin 2 → Equiv.Perm (ZMod 2) := fun k => if k = 0 then Equiv.refl _ else Equiv.swap 0 1

example : cipherOutput E1 (1, 0) = 0 := rfl
example : cipherOutput E2 (1, 1) = 0 := rfl

example : daviesMeyer E1 (1, 0) = 0 := rfl
example : daviesMeyer E2 (1, 1) = 1 := rfl

noncomputable def test_collisionGame : PMF Bool :=
  collisionGame (cipherOutput (K := Fin 2) (B := ZMod 2))
    (cipherOutputAdversary (0 : Fin 2) (1 : Fin 2) 0)

example : test_collisionGame = PMF.pure true :=
  cipherOutputAdversary_wins (k1 := (0 : Fin 2)) (k2 := (1 : Fin 2)) (by decide) (0 : ZMod 2)

/- ### Ideal-cipher switching bound (`abs_sub_uniformPerm_forgetful_le`) -/

noncomputable def twoQueryIdealCipherProg :
    OracleComp (Spec (Fin 2) (ZMod 16)) (ZMod 16 × ZMod 16) := do
  let y ← OracleComp.query ((0 : Fin 2), PermQuery.forward (0 : ZMod 16))
  let x ← OracleComp.query ((0 : Fin 2), PermQuery.inverse y)
  return (x, y)

theorem isQueryBounded_twoQueryIdealCipherProg :
    twoQueryIdealCipherProg.IsQueryBounded 2 :=
  IsCostBounded.bind (cost := fun _ => 1) (IsCostBounded.query _) fun _ =>
    IsCostBounded.bind (IsCostBounded.query _) fun _ =>
      IsCostBounded.pure _ 0

theorem twoQueryIdealCipherProg_diff_le :
    |(((do
        let P ← PMF.pi (fun _ : Fin 2 => PMF.uniformOfFintype (Equiv.Perm (ZMod 16)))
        OracleComp.interpret (fun (q : Query (Fin 2) (ZMod 16)) =>
          PMF.pure (evalPerm (P q.1) q.2)) twoQueryIdealCipherProg).bind
        (PMF.pure (α := ZMod 16 × ZMod 16))) (0, 0)).toReal -
      (((((OracleComp.interpret IdealCipher.forgetfulAnswer twoQueryIdealCipherProg).run
        (fun _ => [])).map Prod.fst).bind
        (PMF.pure (α := ZMod 16 × ZMod 16))) (0, 0)).toReal| ≤
      (1 : ℝ) / 16 := by
  have h := abs_sub_uniformPerm_forgetful_le isQueryBounded_twoQueryIdealCipherProg
    (PMF.pure (α := ZMod 16 × ZMod 16)) (0, 0)
  have hcard : Fintype.card (ZMod 16) = 16 := ZMod.card 16
  rw [hcard] at h
  norm_num at h ⊢
  exact h

/- ### Nonvacuous Theorem 7.5 collision bounds on `daviesMeyer` -/

noncomputable def zeroQueryDMAdversary :
    ProbOracleComp (Spec (Fin 2) (ZMod 16)) ((Fin 2 × ZMod 16) × (Fin 2 × ZMod 16)) :=
  return (((0 : Fin 2), (0 : ZMod 16)), ((1 : Fin 2), (1 : ZMod 16)))

theorem isQueryBounded_zeroQueryDMAdversary :
    zeroQueryDMAdversary.IsQueryBounded 0 :=
  IsCostBounded.pure _ 0

example :
    Pr[collisionGame (daviesMeyer (K := Fin 2) (B := ZMod 16)) zeroQueryDMAdversary] ≤
      (1 : ℝ) / 8 := by
  have h := daviesMeyer_collisionGame_le isQueryBounded_zeroQueryDMAdversary
  have hcard : Fintype.card (ZMod 16) = 16 := ZMod.card 16
  rw [hcard] at h
  norm_num at h ⊢
  exact h

noncomputable def oneQueryDMAdversary :
    ProbOracleComp (Spec (Fin 2) (ZMod 16)) ((Fin 2 × ZMod 16) × (Fin 2 × ZMod 16)) := do
  let y ← ProbOracleComp.query (spec := Spec (Fin 2) (ZMod 16))
    ((0 : Fin 2), PermQuery.forward (0 : ZMod 16))
  return (((0 : Fin 2), (0 : ZMod 16)), ((1 : Fin 2), y))

theorem isQueryBounded_oneQueryDMAdversary :
    oneQueryDMAdversary.IsQueryBounded 1 :=
  IsCostBounded.bind (ProbOracleComp.IsQueryBounded.query _) fun _ => IsCostBounded.pure _ 0

example :
    Pr[collisionGame (daviesMeyer (K := Fin 2) (B := ZMod 16)) oneQueryDMAdversary] ≤
      (3 : ℝ) / 8 := by
  have h := daviesMeyer_collisionGame_mul_le isQueryBounded_oneQueryDMAdversary
  have hcard : Fintype.card (ZMod 16) = 16 := ZMod.card 16
  rw [hcard] at h
  norm_num at h ⊢
  exact h

/-- A genuinely randomized 1-query collision finder that samples private coins (`k` and `x`)
before querying the ideal cipher. -/
noncomputable def randomizedOneQueryDMAdversary :
    ProbOracleComp (Spec (Fin 2) (ZMod 16)) ((Fin 2 × ZMod 16) × (Fin 2 × ZMod 16)) := do
  let k ← ProbOracleComp.sample ($ᵗ Fin 2)
  let x ← ProbOracleComp.sample ($ᵗ ZMod 16)
  let y ← ProbOracleComp.query (spec := Spec (Fin 2) (ZMod 16)) (k, PermQuery.forward x)
  return ((k, x), (k + 1, y))

theorem isQueryBounded_randomizedOneQueryDMAdversary :
    randomizedOneQueryDMAdversary.IsQueryBounded 1 :=
  (ProbOracleComp.IsQueryBounded.sample ($ᵗ Fin 2)).bind fun _ =>
    (ProbOracleComp.IsQueryBounded.sample ($ᵗ ZMod 16)).bind fun _ =>
      (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
        IsCostBounded.pure _ 0

example :
    Pr[collisionGame (daviesMeyer (K := Fin 2) (B := ZMod 16)) randomizedOneQueryDMAdversary] ≤
      (3 : ℝ) / 8 := by
  have h := daviesMeyer_collisionGame_mul_le isQueryBounded_randomizedOneQueryDMAdversary
  have hcard : Fintype.card (ZMod 16) = 16 := ZMod.card 16
  rw [hcard] at h
  norm_num at h ⊢
  exact h

end CslibFrontierTests.Crypto.Merged.IdealCipherCompression
