/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.PCP.KPlayerXOR.CommutingEmbedding

/-!
# Tests for `KPlayerXOR.CommutingEmbedding`

Concrete witnesses exercising `CommutingEmbedding`, `OrderedContradiction`,
`GeneralizedXORGame.blr`, and the commuting-embedding theorems of
[Braverman and Minzer][BravermanMinzer2026].
-/

namespace CslibFrontierTests.Computability.PCP.KPlayerXOR.CommutingEmbedding

open Cslib.PCP
open Cslib.Probability.PMF (uniformOfFintype)

example : Nonempty (CommutingEmbedding
    (⟨PMF.pure (fun _ : Unit => (), (0 : ZMod 2))⟩ :
      GeneralizedXORGame 2 Unit (fun _ => Unit)) ℂ) := by
  refine ⟨{
    state := 1
    state_ne_zero := one_ne_zero
    op := fun _ _ => LinearEquiv.refl ℂ ℂ
    commute := fun _ _ _ _ _ => Commute.refl _
    eigen := fun q hq => by
      have hq' : q = (fun _ => (), (0 : ZMod 2)) := by
        simpa only [PMF.support_pure, Set.mem_singleton_iff] using hq
      subst hq'
      simp
  }⟩

example : Nonempty (OrderedContradiction
    (⟨uniformOfFintype ((∀ _ : Unit, Unit) × ZMod 2)⟩ :
      GeneralizedXORGame 2 Unit (fun _ => Unit)) 2) := by
  refine ⟨{
    challenge := fun
      | ⟨0, _⟩ => (fun _ => (), 1)
      | ⟨1, _⟩ => (fun _ => (), 0)
    sign := fun
      | ⟨0, _⟩ => true
      | ⟨1, _⟩ => false
    mem_support := fun r => by fin_cases r <;> simp
    target_ne_zero := by decide
    word_eq_one := fun _ => by
      change FreeGroup.mk [((), true), ((), false)] = 1
      simpa [FreeGroup.of, FreeGroup.invRev] using mul_inv_cancel (FreeGroup.of ())
  }⟩

example (n : ℕ) :
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let Φ : GeneralizedXORGame 2 Unit (fun _ => Unit) :=
      ⟨uniformOfFintype ((∀ _ : Unit, Unit) × ZMod 2)⟩
    (GeneralizedXORGame.blrChallenge (fun _ => ()) 1 (fun _ => 0), (1 : ZMod 2)) ∈
        Φ.blr.dist.support ∧
      Φ.powValue n ≤ Φ.blr.powValue n ∧
      IsEmpty (CommutingEmbedding Φ.blr ℂ) ∧
      ∃ N : ℕ, Nonempty (OrderedContradiction Φ.blr N) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro Φ
  have hlt : Φ.value < 1 := by
    rw [GeneralizedXORGame.value_lt_one_iff]
    intro f
    refine ⟨(fun _ => (), f () () + 1), by simp [Φ], ?_⟩
    simp
  have hmem : (GeneralizedXORGame.blrChallenge (fun _ => ()) 1 (fun _ => 0), (1 : ZMod 2)) ∈
      Φ.blr.dist.support :=
    (Φ.mem_support_blr_iff _).mpr ⟨(fun _ => (), 1), by simp [Φ], 1, fun _ => 0, by simp⟩
  exact ⟨hmem, Φ.powValue_le_powValue_blr n,
    Φ.no_commutingEmbedding_blr_of_value_lt_one hlt,
    Φ.blr.exists_orderedContradiction_of_no_commutingEmbedding fun _ _ _ =>
      Φ.no_commutingEmbedding_blr_of_value_lt_one hlt⟩

end CslibFrontierTests.Computability.PCP.KPlayerXOR.CommutingEmbedding
