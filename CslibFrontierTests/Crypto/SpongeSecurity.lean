/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

import CslibFrontier.Crypto.Primitives.Hash.SpongeSecurity

/-!
# Tests for ideal-permutation collision resistance of the sponge construction

Concrete evaluations of `prefixBits`, `stepBad`, and `isGoodHist` for both forward and inverse
queries, concrete instantiations of Theorem 7.7 (`succProbability_spongeBlockCollisionExp_le_exact`,
`succProbability_spongeHashCollisionExp_prefixBits_le`) and its asymptotic `Negligible` corollary,
and exact `succProbability = 1` boundary witnesses showing that both the `1 / 2 ^ c` capacity term
and the `1 / 2 ^ v` output-length term are necessary.
-/

namespace CslibFrontierTests.Crypto.SpongeSecurity

open Cslib Cslib.BitString Cslib.Crypto Cslib.Crypto.Sponge Cslib.OracleComp
  Cslib.RandomPermutation
open scoped NNReal

/-! ### Prefix output projection and bidirectional bad-event predicate -/

private def sampleState : BitString 2 × BitString 2 :=
  (![true, false], ![false, true])

example : prefixBits 2 (by decide) sampleState = ![true, false] := by decide

example : prefixBits 3 (by decide) sampleState = ![true, false, false] := by decide

example : prefixBits 4 (by decide) sampleState = ![true, false, false, true] := by decide

example :
    (Finset.univ.filter fun y : BitString 2 × BitString 2 =>
      prefixBits 3 (by decide) y = ![true, false, false]).card = 2 := by
  simpa using card_filter_prefixBits (r := 2) (c := 2) (v := 3) (by decide) ![true, false, false]

private def rateOnly (y : BitString 1 × BitString 1) : BitString 1 := y.1

-- Forward query hitting zero capacity triggers `stepBad`.
example : stepBad rateOnly ([] : Hist (BitString 1) (BitString 1))
    ⟨true, (![true], ![true]), (![true], ![false])⟩ = true := by decide

-- Inverse query hitting zero capacity also triggers `stepBad`, preventing `P⁻¹` from sneaking a
-- zero-capacity input into a good history.
example : stepBad rateOnly ([] : Hist (BitString 1) (BitString 1))
    ⟨false, (![true], ![false]), (![true], ![true])⟩ = true := by decide

-- Forward output capacity matching an earlier inverse query's input capacity triggers `stepBad`.
example : stepBad rateOnly
    ([⟨false, (![false], ![true]), (![true], ![false])⟩] : Hist (BitString 1) (BitString 1))
    ⟨true, (![true], ![true]), (![false], ![true])⟩ = true := by decide

-- A clean two-step bidirectional history avoids all bad events.
example : isGoodHist (prefixBits 2 (by decide))
    ([⟨false, (![false, true], ![true, false]), (![true, false], ![false, true])⟩,
      ⟨true, (![true, false], ![false, false]), (![false, false], ![true, true])⟩] :
      Hist (BitString 2) (BitString 2)) = true := by decide

/-! ### Exact `succProbability = 1` boundary witnesses for `c = 0` and `v = 0` -/

/-- Two-query adaptive adversary over `BitString 2 × BitString 0` (`c = 0`, `v = 2`): queries
`P(00, ())` and `P(11, ())` and applies `hash_eq_of_capacity_eq` to produce a deterministic
collision against every permutation `π`. -/
private def zeroCapAdversary :
    OracleComp (PermOracleSpec (BitString 2 × BitString 0)) (List Bool × List Bool) := do
  let b₀ : BitString 2 := fun _ => false
  let b₁ : BitString 2 := fun _ => true
  let y₀ ← OracleComp.query (spec := PermOracleSpec (BitString 2 × BitString 0)) (.forward (b₀, 0))
  let y₁ ← OracleComp.query (spec := PermOracleSpec (BitString 2 × BitString 0)) (.forward (b₁, 0))
  pure (List.ofFn b₀ ++ List.ofFn b₀, List.ofFn b₁ ++ List.ofFn (-y₁.1 + (y₀.1 + b₀)))

-- `withHashAbsorbEval 2 0 zeroCapAdversary` uses at most 8 queries (2 adaptive + 3 + 3 blocks).
example : IsQueryBounded (withHashAbsorbEval 2 0 zeroCapAdversary) 8 := by
  have hlen : ∀ a b : BitString 2,
      (toBlocks 2 (pad10star 2 (List.ofFn a ++ List.ofFn b))).length = 3 := by
    intro a b
    rw [length_toBlocks, length_pad10star two_pos]
    simp
  unfold withHashAbsorbEval withAbsorbEval zeroCapAdversary
  simp only [bind_assoc, pure_bind]
  have hq : IsQueryBounded
      (do
        let y₀ ← OracleComp.query (spec := PermOracleSpec (BitString 2 × BitString 0))
          (.forward (fun _ => false, 0))
        let y₁ ← OracleComp.query (spec := PermOracleSpec (BitString 2 × BitString 0))
          (.forward (fun _ => true, 0))
        let _ ← absorbQuery (R := BitString 2) (C := BitString 0)
          (toBlocks 2 (pad10star 2 (List.ofFn (fun _ : Fin 2 => false) ++
            List.ofFn (fun _ : Fin 2 => false))))
        let _ ← absorbQuery (R := BitString 2) (C := BitString 0)
          (toBlocks 2 (pad10star 2 (List.ofFn (fun _ : Fin 2 => true) ++
            List.ofFn (-y₁.1 + (y₀.1 + (fun _ : Fin 2 => false))))))
        pure (toBlocks 2 (pad10star 2 (List.ofFn (fun _ : Fin 2 => false) ++
            List.ofFn (fun _ : Fin 2 => false))),
          toBlocks 2 (pad10star 2 (List.ofFn (fun _ : Fin 2 => true) ++
            List.ofFn (-y₁.1 + (y₀.1 + (fun _ : Fin 2 => false)))))))
      (1 + (1 + 6)) := by
    refine (IsCostBounded.query (spec := PermOracleSpec (BitString 2 × BitString 0))
      (.forward (fun _ => false, 0))).bind fun y₀ =>
      (IsCostBounded.query (spec := PermOracleSpec (BitString 2 × BitString 0))
        (.forward (fun _ => true, 0))).bind fun y₁ => ?_
    have hq₁ := isQueryBounded_absorbQuery (R := BitString 2) (C := BitString 0)
      (toBlocks 2 (pad10star 2 (List.ofFn (fun _ : Fin 2 => false) ++
        List.ofFn (fun _ : Fin 2 => false))))
    have hq₂ := isQueryBounded_absorbQuery (R := BitString 2) (C := BitString 0)
      (toBlocks 2 (pad10star 2 (List.ofFn (fun _ : Fin 2 => true) ++
        List.ofFn (-y₁.1 + (y₀.1 + (fun _ : Fin 2 => false))))))
    have h1 := hlen (fun _ => false) (fun _ => false)
    have h2 := hlen (fun _ => true) (-y₁.1 + (y₀.1 + (fun _ => false)))
    exact (hq₁.bind fun _ => hq₂.bind fun _ => IsCostBounded.pure _ 0).mono (by omega)
  exact hq

-- With zero capacity (`c = 0`) and nontrivial output length (`v = 2`), `zeroCapAdversary` finds a
-- sponge hash collision with probability `1` for every `k`, demonstrating that the `1 / 2 ^ c`
-- term in Theorem 7.7 is essential.
example (k : ℕ) :
    Game.succProbability
      (spongeHashCollisionExp 2 0 (prefixBits 2 (by decide)) k zeroCapAdversary) = 1 := by
  have hcoll : ∀ π : Equiv.Perm (BitString 2 × BitString 0),
      let b₀ : BitString 2 := fun _ => false
      let b₁ : BitString 2 := fun _ => true
      let y₀ := π (b₀, 0)
      let y₁ := π (b₁, 0)
      let m₁ := List.ofFn b₀ ++ List.ofFn b₀
      let m₂ := List.ofFn b₁ ++ List.ofFn (-y₁.1 + (y₀.1 + b₀))
      m₁ ≠ m₂ ∧ hash π (prefixBits 2 (by decide)) (k + 1) m₁ =
        hash π (prefixBits 2 (by decide)) (k + 1) m₂ := by
    intro π
    dsimp only
    have hne : List.ofFn (fun _ : Fin 2 => false) ≠ List.ofFn (fun _ : Fin 2 => true) := by decide
    have habs : ∀ x : BitString 2, absorb π (toBlocks 2 (List.ofFn x)) = π (x, 0) := by
      intro x
      rw [toBlocks_ofFn two_pos]
      simp [absorb, absorbStep]
    have h := hash_eq_of_capacity_eq two_pos π (u := List.ofFn (fun _ : Fin 2 => false))
      (u' := List.ofFn (fun _ : Fin 2 => true)) (by simp) (by simp) hne
      (Subsingleton.elim _ _) (fun _ : Fin 2 => false) (prefixBits 2 (by decide)) (k + 1)
    rwa [habs, habs] at h
  have htrue :
      spongeHashCollisionExp 2 0 (prefixBits 2 (by decide)) k zeroCapAdversary true = 1 := by
    unfold spongeHashCollisionExp zeroCapAdversary
    simp only [OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.interpret_pure,
      Probability.PMF.monad_bind_eq_bind, Probability.PMF.monad_pure_eq_pure, PMF.map,
      Function.comp_apply, PMF.pure_bind, evalPerm]
    have hconst : (fun π : Equiv.Perm (BitString 2 × BitString 0) =>
        PMF.pure (decide (
          List.ofFn (fun _ : Fin 2 => false) ++ List.ofFn (fun _ : Fin 2 => false) ≠
            List.ofFn (fun _ : Fin 2 => true) ++
              List.ofFn (-(π (fun _ => true, 0)).1 +
                ((π (fun _ => false, 0)).1 + fun _ => false)) ∧
          hash π (prefixBits 2 (by decide)) (k + 1)
              (List.ofFn (fun _ : Fin 2 => false) ++ List.ofFn (fun _ : Fin 2 => false)) =
            hash π (prefixBits 2 (by decide)) (k + 1)
              (List.ofFn (fun _ : Fin 2 => true) ++
                List.ofFn (-(π (fun _ => true, 0)).1 +
                  ((π (fun _ => false, 0)).1 + fun _ => false)))))) =
        fun _ => PMF.pure true := by
      funext π
      exact congrArg PMF.pure (decide_eq_true (hcoll π))
    rw [hconst, PMF.bind_const, PMF.pure_apply_self]
  simp [Game.succProbability, htrue]

/-- Zero-query adversary over `BitString 2 × BitString 4` (`c = 4`, `v = 0`). -/
private def zeroOutAdversary :
    OracleComp (PermOracleSpec (BitString 2 × BitString 4)) (List Bool × List Bool) :=
  pure ([false], [true])

-- With zero output bits (`v = 0`) and nontrivial capacity (`c = 4`), `zeroOutAdversary` collides
-- with probability `1`, demonstrating that the `1 / 2 ^ v` term in Theorem 7.7 is essential.
example (k : ℕ) :
    Game.succProbability
      (spongeHashCollisionExp 2 4 (prefixBits 0 (by decide)) k zeroOutAdversary) = 1 := by
  have hcoll : ∀ π : Equiv.Perm (BitString 2 × BitString 4),
      ([false] : List Bool) ≠ [true] ∧
      hash π (prefixBits 0 (by decide)) (k + 1) [false] =
        hash π (prefixBits 0 (by decide)) (k + 1) [true] := by
    intro π
    refine ⟨by decide, ?_⟩
    apply List.ext_getElem
    · simp [Sponge.hash, hashBlocks, length_squeeze]
    · intro i _ _
      exact Subsingleton.elim _ _
  have htrue :
      spongeHashCollisionExp 2 4 (prefixBits 0 (by decide)) k zeroOutAdversary true = 1 := by
    unfold spongeHashCollisionExp zeroOutAdversary
    simp only [OracleComp.interpret_pure, Probability.PMF.monad_pure_eq_pure, PMF.map,
      Function.comp_apply, PMF.pure_bind]
    have hconst : (fun π : Equiv.Perm (BitString 2 × BitString 4) =>
        PMF.pure (decide (([false] : List Bool) ≠ [true] ∧
          hash π (prefixBits 0 (by decide)) (k + 1) [false] =
            hash π (prefixBits 0 (by decide)) (k + 1) [true]))) =
        fun _ => PMF.pure true := by
      funext π
      exact congrArg PMF.pure (decide_eq_true (hcoll π))
    rw [hconst, PMF.bind_const, PMF.pure_apply_self]
  simp [Game.succProbability, htrue]

/-! ### Non-vacuous concrete and asymptotic instantiations of Theorem 7.7 -/

/-- A trivial 0-query adversary outputting `([], [false])`. -/
private def constHashAdv (r c : ℕ) :
    OracleComp (PermOracleSpec (BitString r × BitString c)) (List Bool × List Bool) :=
  pure ([], [false])

private lemma constHashAdv_queryBounded {r c : ℕ} (hr : 0 < r) :
    IsQueryBounded (withHashAbsorbEval r c (constHashAdv r c)) 3 := by
  unfold withHashAbsorbEval withAbsorbEval constHashAdv
  simp only [pure_bind]
  have h1 := isQueryBounded_absorbQuery (R := BitString r) (C := BitString c)
    (toBlocks r (pad10star r []))
  have h2 := isQueryBounded_absorbQuery (R := BitString r) (C := BitString c)
    (toBlocks r (pad10star r [false]))
  have hlen1 : (toBlocks r (pad10star r [])).length = 1 := by
    rw [length_toBlocks, length_pad10star hr]
    simp [Nat.div_self hr]
  have hlen2 : (toBlocks r (pad10star r [false])).length ≤ 2 := by
    rw [length_toBlocks, length_pad10star hr, List.length_singleton, Nat.mul_div_cancel _ hr]
    have : 1 / r ≤ 1 := Nat.div_le_self 1 r
    omega
  exact (h1.bind fun _ => h2.bind fun _ => IsCostBounded.pure _ 0).mono (by omega)

-- Concrete non-vacuous Theorem 7.7 instantiation (`r = 2, c = 8, v = 8, Q = 3`):
-- bound is `24 / 256 < 1`.
example (k : ℕ) :
    Game.succProbability
      (spongeHashCollisionExp 2 8 (prefixBits 8 (by decide)) k (constHashAdv 2 8)) < 1 := by
  have hle := succProbability_spongeHashCollisionExp_prefixBits_le
    (r := 2) (c := 8) (v := 8) two_pos (by decide) k (constHashAdv_queryBounded two_pos)
  refine lt_of_le_of_lt hle ?_
  norm_num

-- Concrete exact-denominator block-level bound instantiation (`r = 2, c = 4, Q = 2 < 64`).
example :
    Game.succProbability
      (spongeBlockCollisionExp (prefixBits 4 (by decide))
        (pure ([0], [![true, false]]) :
          OracleComp (PermOracleSpec (BitString 2 × BitString 4))
            (List (BitString 2) × List (BitString 2)))) ≤
      ((2 ^ 2 * Fintype.card (BitString 2) + (2 : ℕ).choose 2 * 4 : ℕ) : ℝ≥0) /
        ((Fintype.card (BitString 2) * Fintype.card (BitString 4) - 2 : ℕ) : ℝ≥0) := by
  have hqb : IsQueryBounded (withAbsorbEval
      (pure ([0], [![true, false]]) :
        OracleComp (PermOracleSpec (BitString 2 × BitString 4))
          (List (BitString 2) × List (BitString 2)))) 2 := by
    unfold withAbsorbEval
    simp only [pure_bind]
    have h1 := isQueryBounded_absorbQuery (R := BitString 2) (C := BitString 4) [0]
    have h2 := isQueryBounded_absorbQuery (R := BitString 2) (C := BitString 4) [![true, false]]
    exact h1.bind fun _ => h2.bind fun _ => IsCostBounded.pure _ 0
  have hQ : 2 < Fintype.card (BitString 2) * Fintype.card (BitString 4) := by decide
  exact succProbability_spongeBlockCollisionExp_le_exact (prefixBits 4 (by decide))
    (fun o => (card_filter_prefixBits (r := 2) (c := 4) (v := 4) (by decide) o).le) hQ hqb

-- Concrete asymptotic instantiation of `negligible_spongeHashCollisionExp_prefixBits_of_linear`:
-- linear capacity `c n = n`, output length `v n = n`, rate `r n = n + 1`, query budget `3`.
example :
    Negligible fun n =>
      Game.succProbability (spongeHashCollisionExp (n + 1) n
        (prefixBits n (by omega)) 1 (constHashAdv (n + 1) n)) :=
  negligible_spongeHashCollisionExp_prefixBits_of_linear
    (r := fun n => n + 1) (c := fun n => n) (v := fun n => n) (k := fun _ => 1) (Q := fun _ => 3)
    (fun _ => Nat.succ_pos _) (fun _ => by omega) (fun _ => le_rfl) (fun _ => le_rfl)
    (by fun_prop) (fun n => constHashAdv (n + 1) n)
    (fun n => constHashAdv_queryBounded (Nat.succ_pos n))

end CslibFrontierTests.Crypto.SpongeSecurity
