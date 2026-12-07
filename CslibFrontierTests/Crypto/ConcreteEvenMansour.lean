/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.EvenMansour.Concrete
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.UniformPoint

set_option linter.privateModule false

/-!
# Concrete security tests for Even–Mansour

Exercises `CslibFrontier/Crypto/Computational/EvenMansour/Concrete.lean` as an ordinary `module`
test client with private declarations only:

1. **Zero-budget boundaries (`em_zero_query_boundaries`)**: checks that `(0, p)` cipher queries or
   `(q, 0)` primitive queries yield exact `0` distinguishing advantage across both word-oracle and
   typed `ProbOracleComp` single-key and two-key games.
2. **Concrete `(1, 1)`-query `n = 1` separation (`em_nonvacuity_one_bit_separation`)**: constructs
   the `(1, 1)`-query distinguisher `singleKeyOneBitProbDistinguisher` (`advantage = 1 / 2`)
   via `RandomPermutation.uniformPerm_map_apply_eq_uniform` and refutes `< 1 / 2` directly under
   both `WithinProbCallBudgets` and an arbitrary resource predicate.
-/

namespace CslibFrontierTests.Crypto.ConcreteEvenMansour

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.EvenMansour
open scoped NNReal ENNReal

/-- Zero-query boundaries for Even–Mansour: `0` cipher queries or `0` primitive queries yield
exact `0` distinguishing advantage directly from `indistinguishableWithin_*_callBudgets` for both
word-oracle and typed `ProbOracleComp` distinguishers. -/
private theorem em_zero_query_boundaries (adv₁ adv₂ : EvenMansourDistinguisher)
    (prog₁ prog₂ : (m : ℕ) → ProbOracleComp (EvenMansourSpec (BitString m)) Bool) (n p q : ℕ)
    (hc : IsWordCallBounded (adv₁ n []) 0 p) (hp : IsWordCallBounded (adv₂ n []) q 0)
    (hpc : IsProbCallBounded (prog₁ n) 0 p) (hpp : IsProbCallBounded (prog₂ n) q 0) :
    Game.advantage (ProbComp.eval (singleKeyEvenMansourWordRealGame adv₁ n))
      (ProbComp.eval (evenMansourWordIdealGame adv₁ n)) = 0 ∧
    Game.advantage (ProbComp.eval (evenMansourWordRealGame adv₂ n))
      (ProbComp.eval (evenMansourWordIdealGame adv₂ n)) = 0 ∧
    Game.advantage (singleKeyEvenMansourProbRealGame (prog₁ n))
      (evenMansourProbIdealGame (prog₁ n)) = 0 ∧
    Game.advantage (evenMansourProbRealGame (prog₂ n))
      (evenMansourProbIdealGame (prog₂ n)) = 0 := by
  refine ⟨le_antisymm ?_ zero_le, le_antisymm ?_ zero_le,
    le_antisymm ?_ zero_le, le_antisymm ?_ zero_le⟩
  · simpa only [evenMansourBound_zero_left] using
      indistinguishableWithin_singleKey_callBudgets n (0, p) adv₁ hc
  · simpa only [evenMansourBound_zero_right] using
      indistinguishableWithin_twoKey_callBudgets n (q, 0) adv₂ hp
  · simpa only [evenMansourBound_zero_left] using
      indistinguishableWithin_singleKeyProb_callBudgets n (0, p) prog₁ hpc
  · simpa only [evenMansourBound_zero_right] using
      indistinguishableWithin_twoKeyProb_callBudgets n (q, 0) prog₂ hpp

/-- On 1-bit blocks (`BitString 1`), every permutation commutes with XOR, so single-key
Even–Mansour collapses to the underlying permutation `π`. -/
private theorem singleKeyEvenMansourEquiv_bitString_one (π : Equiv.Perm (BitString 1))
    (k x : BitString 1) :
    singleKeyEvenMansourEquiv π k x = π x := by
  funext i
  rw [Subsingleton.elim i 0]
  simp only [singleKeyEvenMansourEquiv, evenMansourEquiv_apply, Pi.add_apply, Bool.add_eq_xor]
  by_cases hk : k 0 = false
  · have hkx : x + k = x := by
      funext j
      rw [Subsingleton.elim j 0]
      simp [hk, Bool.add_eq_xor]
    simp [hk, hkx]
  · have hne : x + k ≠ x := by
      intro heq
      have h0 := congrFun heq 0
      cases hx : x 0 <;> simp_all [Pi.add_apply]
    have hπne : π (x + k) 0 ≠ π x 0 := by
      intro h0
      apply π.injective.ne hne
      funext j
      rw [Subsingleton.elim j 0]
      exact h0
    have hkt : k 0 = true := Bool.eq_true_of_not_eq_false hk
    cases h1 : π (x + k) 0 <;> cases h2 : π x 0 <;> simp_all

/-- Explicit `(1, 1)`-query typed randomized distinguisher comparing `E(0)` and `π(0)`. -/
private noncomputable def singleKeyOneBitProbDistinguisher (n : ℕ) :
    ProbOracleComp (EvenMansourSpec (BitString n)) Bool := do
  let yE ← ProbOracleComp.query (spec := EvenMansourSpec (BitString n)) (Sum.inl (.forward 0))
  let yP ← ProbOracleComp.query (spec := EvenMansourSpec (BitString n)) (Sum.inr (.forward 0))
  pure (decide (yE = yP))

/-- `singleKeyOneBitProbDistinguisher` makes at most `1` cipher query and `1` primitive
permutation query at every parameter `n`. -/
private theorem isProbCallBounded_singleKeyOneBitProbDistinguisher (n : ℕ) :
    IsProbCallBounded (singleKeyOneBitProbDistinguisher n) 1 1 := by
  have hcost (c : RandomPermutation.PermQuery (BitString n) ⊕
      RandomPermutation.PermQuery (BitString n) → ℕ) :
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) c) (singleKeyOneBitProbDistinguisher n)
        (c (Sum.inl (.forward 0)) + c (Sum.inr (.forward 0))) := by
    unfold singleKeyOneBitProbDistinguisher
    refine (ProbOracleComp.isCostBounded_query (spec := EvenMansourSpec (BitString n)) c
      (Sum.inl (.forward 0))).bind fun yE => ?_
    simpa only [Nat.add_zero] using
      (ProbOracleComp.isCostBounded_query (spec := EvenMansourSpec (BitString n)) c
        (Sum.inr (.forward 0))).bind fun yP => .pure (decide (yE = yP)) 0
  exact ⟨by simpa [cipherCost] using hcost cipherCost,
    by simpa [permCost] using hcost permCost⟩

private theorem eval_singleKeyOneBitProbDistinguisher_real_one :
    singleKeyEvenMansourProbRealGame (singleKeyOneBitProbDistinguisher 1) = PMF.pure true := by
  simp only [pmf_norm, singleKeyEvenMansourProbRealGame, singleKeyOneBitProbDistinguisher,
    evalProbTwoPerms, OracleComp.interpret_bind, OracleComp.interpret_pure,
    ProbOracleComp.interpret_query, evalTwoPermsQuery, RandomPermutation.evalPerm,
    singleKeyEvenMansourEquiv_bitString_one, decide_true, PMF.bind_const]

private theorem eval_singleKeyOneBitProbDistinguisher_ideal_one :
    (evenMansourProbIdealGame (singleKeyOneBitProbDistinguisher 1)) true = 2⁻¹ := by
  have hstep : evenMansourProbIdealGame (singleKeyOneBitProbDistinguisher 1) =
      (PMF.uniformOfFintype (BitString 1)).bind fun a =>
        (PMF.uniformOfFintype (BitString 1)).bind fun b =>
          PMF.pure (decide (a = b)) := by
    simp only [pmf_norm, evenMansourProbIdealGame, singleKeyOneBitProbDistinguisher,
      evalProbTwoPerms, OracleComp.interpret_bind, OracleComp.interpret_pure,
      ProbOracleComp.interpret_query, evalTwoPermsQuery, RandomPermutation.evalPerm]
    rw [← RandomPermutation.uniformPerm_map_apply_eq_uniform (0 : BitString 1), PMF.bind_map]
    congr 1 with E : 1
    simp only [Function.comp_apply, PMF.bind_map]
    rfl
  rw [hstep, PMF.bind_apply]
  have hinner (a : BitString 1) :
      ((PMF.uniformOfFintype (BitString 1)).bind fun b => PMF.pure (decide (a = b))) true =
        (2 : ℝ≥0∞)⁻¹ := by
    rw [PMF.uniformOfFintype_bind_decide_eq_apply_true (α := BitString 1) a]
    simp [BitString]
  simp only [hinner]
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- At `n = 1`, `singleKeyOneBitProbDistinguisher` achieves exact distinguishing advantage `1 / 2`
between `singleKeyEvenMansourProbRealGame` and `evenMansourProbIdealGame`. -/
private theorem advantage_singleKeyOneBitProbDistinguisher_one :
    Game.advantage (singleKeyEvenMansourProbRealGame (singleKeyOneBitProbDistinguisher 1))
      (evenMansourProbIdealGame (singleKeyOneBitProbDistinguisher 1)) = 1 / 2 := by
  apply NNReal.eq
  rw [Game.coe_advantage]
  unfold Game.succProbability
  rw [eval_singleKeyOneBitProbDistinguisher_real_one, PMF.pure_apply_self, ENNReal.toNNReal_one,
    eval_singleKeyOneBitProbDistinguisher_ideal_one, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat]
  norm_num

/-- **Non-vacuity (`n = 1`, `(1, 1)`-query exact `1 / 2` separation)**: checks exact `1 / 2`
advantage and refutes `< 1 / 2` under both `WithinProbCallBudgets` and an arbitrary caller-supplied
resource predicate via `Game.IndistinguishableWithin.not_of_lt`. -/
private theorem em_nonvacuity_one_bit_separation :
    Game.advantage
      (singleKeyEvenMansourProbRealGame (singleKeyOneBitProbDistinguisher 1))
      (evenMansourProbIdealGame (singleKeyOneBitProbDistinguisher 1)) = 1 / 2 ∧
    ¬ Game.IndistinguishableWithin
      (fun p n => singleKeyEvenMansourProbRealGame (p n))
      (fun p n => evenMansourProbIdealGame (p n))
      WithinProbCallBudgets (fun _ _ => 1 / 4) ∧
    ¬ Game.IndistinguishableWithin
      (fun (prog : (m : ℕ) → ProbOracleComp (EvenMansourSpec (BitString m)) Bool) n =>
        singleKeyEvenMansourProbRealGame (prog n))
      (fun (prog : (m : ℕ) → ProbOracleComp (EvenMansourSpec (BitString m)) Bool) n =>
        evenMansourProbIdealGame (prog n))
      (fun n (q : ℕ) (prog : (m : ℕ) → ProbOracleComp (EvenMansourSpec (BitString m)) Bool) =>
        IsProbCallBounded (prog n) q q)
      (fun _ (_ : ℕ) => (1 / 3 : ℝ≥0)) :=
  ⟨advantage_singleKeyOneBitProbDistinguisher_one,
    Game.IndistinguishableWithin.not_of_lt 1 (1, 1) singleKeyOneBitProbDistinguisher
      (isProbCallBounded_singleKeyOneBitProbDistinguisher 1)
      (by simp only [advantage_singleKeyOneBitProbDistinguisher_one]; norm_num),
    Game.IndistinguishableWithin.not_of_lt 1 (1 : ℕ) singleKeyOneBitProbDistinguisher
      (isProbCallBounded_singleKeyOneBitProbDistinguisher 1)
      (by simp only [advantage_singleKeyOneBitProbDistinguisher_one]; norm_num)⟩

end CslibFrontierTests.Crypto.ConcreteEvenMansour
