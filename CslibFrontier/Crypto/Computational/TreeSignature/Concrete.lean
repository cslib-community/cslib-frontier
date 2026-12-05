/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.TreeSignature.Security
public import CslibFrontier.Crypto.Game.Concrete

/-!
# Concrete `(t, q, ε)` security steps for stateless tree signatures

This module lifts the one-parameter bound of
`CslibFrontier.Crypto.Computational.TreeSignature.Security`
(`TreeSignature.succProbability_eufCmaGame_scheme_le`) for `TreeSignature.scheme` with coins
`prfCoins family` into the concrete `Game.IndistinguishableWithin` / `Game.SuccWithin` framework of
`CslibFrontier.Crypto.Game.Concrete`, without modifying existing source files or introducing new
hardness assumption predicates.

The PRF is assumed concretely `(Game.WithinTimeAndQueries encBool, ε_prf)`-secure, and the indexed
scheme `S` concretely `(Game.WithinOracleTimeUpTo encIndexedSignedMessage pkLen, ε_sig)`-unforgeable
against indexed forgers running within `t` oracle steps on verification keys of length at most
`pkLen n`. A `Q`-query forger against the binary tree of depth `depth n` then forges with
probability at most `ε_prf (N n) r_prf + dyadicSize (slotBound n) * ε_sig n t_sig +
Q ^ 2 / 2 ^ (depth n + 1)`, where `r_prf` and `t_sig` are the resources of the two explicit
reductions `coinDistinguisher (treeCoinAdversary …)` and `indexedForger …`. This is a step toward
[BonehShoup2023], Section 14.6.3, Theorem 14.6, p. 600, in the binary case `q = 2`; like the
asymptotic statements it lifts, it uses a PRF premise on every key length and query, which is
stronger than the source's (see `CslibFrontier.Crypto.Computational.TreeSignature.Security`; the
cited theorem itself is open, #5293).

## Main results

* `Cslib.Crypto.TreeSignature.succProbability_eufCmaGame_scheme_le_of_concrete`: per-forger concrete
  bound from the resources of the two reductions.
* `Cslib.Crypto.TreeSignature.succWithin_eufCmaGame_scheme`: the concrete `Game.SuccWithin` form
  indexed by the forger's query budget `Q`, with the reduction schedules `prfRes` and `sigTime`
  explicit.
* `Cslib.Crypto.TreeSignature.eufCMA_scheme_of_indexedEUFCMA_of_concretePRF`: asymptotic stateless
  EUF-CMA security of `TreeSignature.scheme` from `IndexedEUFCMA` and concrete PRF security whose
  error is negligible along every polynomial `(t, q)` schedule.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023],
  Sections 14.6.2 and 14.6.3, Theorem 14.6.
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal

namespace TreeSignature

/-- Concrete bound for `TreeSignature.scheme` at one parameter `n`, a step toward
[BonehShoup2023], Section 14.6.3, Theorem 14.6, p. 600, in the binary case `q = 2`, not the cited
result: if the PRF is `(Game.WithinTimeAndQueries encBool, ε_prf)`-secure, the indexed scheme is
`(Game.WithinOracleTimeUpTo encIndexedSignedMessage pkLen, ε_sig)`-unforgeable, the coin
distinguisher of `adversary` runs within `r_prf` at `N n`, and the planted-node indexed forger runs
within `t_sig` oracle steps at `n` on verification keys of length at most `pkLen n`, then a
`Q`-query forger forges with probability at most
`ε_prf (N n) r_prf + dyadicSize (slotBound n) * ε_sig n t_sig + Q ^ 2 / 2 ^ (depth n + 1)`. -/
theorem succProbability_eufCmaGame_scheme_le_of_concrete (S : IndexedSignatureScheme)
    (T : S.Seeded) (family : List Bool → List Bool → List Bool)
    (depth N inv slotBound sigCap : ℕ → ℕ)
    (hcoins : ComputableInPolyTime
      (fun ((k, input, length) : List Bool × List Bool × ℕ) => prfCoins family k input length)
      (encProd encBits (encProd encBits encUnary)) encBits)
    (hN : ComputableInPolyTime N encUnary encUnary)
    (hdepth : ComputableInPolyTime depth encUnary encUnary)
    (hcap : ∀ n, 2 ≤ S.capacity n) (hdepth_pos : ∀ n, 1 ≤ depth n)
    (hinv : ∀ n, inv (N n) = n)
    {ε_prf : ℕ → ℕ × ℕ → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun B m => ProbComp.eval (prfRealGame id family B m))
      (fun B m => ProbComp.eval (prfIdealGame id id B m))
      (Game.WithinTimeAndQueries encBool) ε_prf)
    {pkLen : ℕ → ℕ} {ε_sig : ℕ → ℕ → ℝ≥0}
    (hsig : Game.SuccWithin (fun B n => ProbComp.eval (S.indexedEufCmaGame B n))
      (Game.WithinOracleTimeUpTo encIndexedSignedMessage pkLen) ε_sig)
    {n Q : ℕ} (hwidth : 2 * depth n + 4 ≤ N n) (hkgBudget : T.keyGenBudget n ≤ N n)
    (hsgBudget : ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support, ∀ u ≤ 1, ∀ msg,
      TreeMsg S n msg → T.signBudget keys.2 u msg ≤ N n)
    (hslot : Q * depth n ≤ slotBound n)
    (hsigCap : ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support, ∀ u ≤ 1, ∀ msg,
      TreeMsg S n msg →
      ∀ σ ∈ (ProbComp.eval (S.sign keys.2 u msg)).support, σ.length ≤ sigCap n)
    (adversary : Forger)
    (hq : ∀ root ∈ (ProbComp.eval (S.keyGen n)).support,
      (adversary n (encProd encUnary encBits (n, root.1))).IsQueryBounded Q)
    {r_prf : ℕ × ℕ} {t_sig : ℕ}
    (hprfRed : Game.WithinTimeAndQueries encBool (N n) r_prf
      (coinDistinguisher (treeCoinAdversary S T depth N inv adversary)))
    (hsigRed : Game.WithinOracleTimeUpTo encIndexedSignedMessage pkLen n t_sig
      (indexedForger S depth slotBound sigCap adversary)) :
    Game.succProbability (ProbComp.eval
        ((scheme S T (prfCoins family) N depth hcoins hN hdepth hcap hdepth_pos).eufCmaGame
          adversary n)) ≤
      ε_prf (N n) r_prf + dyadicSize (slotBound n) * ε_sig n t_sig +
        (Q ^ 2 : ℝ≥0) / 2 ^ (depth n + 1) := by
  refine (succProbability_eufCmaGame_scheme_le S T family depth N inv slotBound sigCap hcoins hN
    hdepth hcap hdepth_pos hinv hwidth hkgBudget hsgBudget hslot hsigCap adversary hq).trans ?_
  refine add_le_add (add_le_add (hprf _ _ _ hprfRed) ?_) le_rfl
  exact mul_le_mul_of_nonneg_left (hsig _ _ _ hsigRed) zero_le

/-- Concrete `Game.SuccWithin` form of `succProbability_eufCmaGame_scheme_le_of_concrete`, a step
toward [BonehShoup2023], Section 14.6.3, Theorem 14.6, p. 600, in the binary case `q = 2`, not the
cited result. The resource is the forger's query budget `Q`: a forger is within `Q` at `n` when it
makes at most `Q` queries on every honest public key, the slot budget covers `Q * depth n`, and the
two reductions run within `prfRes n Q` and `sigTime n Q`. -/
theorem succWithin_eufCmaGame_scheme (S : IndexedSignatureScheme)
    (T : S.Seeded) (family : List Bool → List Bool → List Bool)
    (depth N inv slotBound sigCap : ℕ → ℕ)
    (hcoins : ComputableInPolyTime
      (fun ((k, input, length) : List Bool × List Bool × ℕ) => prfCoins family k input length)
      (encProd encBits (encProd encBits encUnary)) encBits)
    (hN : ComputableInPolyTime N encUnary encUnary)
    (hdepth : ComputableInPolyTime depth encUnary encUnary)
    (hcap : ∀ n, 2 ≤ S.capacity n) (hdepth_pos : ∀ n, 1 ≤ depth n)
    (hinv : ∀ n, inv (N n) = n)
    {ε_prf : ℕ → ℕ × ℕ → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun B m => ProbComp.eval (prfRealGame id family B m))
      (fun B m => ProbComp.eval (prfIdealGame id id B m))
      (Game.WithinTimeAndQueries encBool) ε_prf)
    {pkLen : ℕ → ℕ} {ε_sig : ℕ → ℕ → ℝ≥0}
    (hsig : Game.SuccWithin (fun B n => ProbComp.eval (S.indexedEufCmaGame B n))
      (Game.WithinOracleTimeUpTo encIndexedSignedMessage pkLen) ε_sig)
    (hwidth : ∀ n, 2 * depth n + 4 ≤ N n) (hkgBudget : ∀ n, T.keyGenBudget n ≤ N n)
    (hsgBudget : ∀ n, ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support, ∀ u ≤ 1, ∀ msg,
      TreeMsg S n msg → T.signBudget keys.2 u msg ≤ N n)
    (hsigCap : ∀ n, ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support, ∀ u ≤ 1, ∀ msg,
      TreeMsg S n msg →
      ∀ σ ∈ (ProbComp.eval (S.sign keys.2 u msg)).support, σ.length ≤ sigCap n)
    (prfRes : ℕ → ℕ → ℕ × ℕ) (sigTime : ℕ → ℕ → ℕ) :
    Game.SuccWithin
      (fun A n => ProbComp.eval
        ((scheme S T (prfCoins family) N depth hcoins hN hdepth hcap hdepth_pos).eufCmaGame A n))
      (fun n Q A => (∀ root ∈ (ProbComp.eval (S.keyGen n)).support,
          (A n (encProd encUnary encBits (n, root.1))).IsQueryBounded Q) ∧
        Q * depth n ≤ slotBound n ∧
        Game.WithinTimeAndQueries encBool (N n) (prfRes n Q)
          (coinDistinguisher (treeCoinAdversary S T depth N inv A)) ∧
        Game.WithinOracleTimeUpTo encIndexedSignedMessage pkLen n (sigTime n Q)
          (indexedForger S depth slotBound sigCap A))
      (fun n Q => ε_prf (N n) (prfRes n Q) + dyadicSize (slotBound n) * ε_sig n (sigTime n Q) +
        (Q ^ 2 : ℝ≥0) / 2 ^ (depth n + 1)) :=
  fun n _ adversary ⟨hq, hslot, hprfRed, hsigRed⟩ =>
    succProbability_eufCmaGame_scheme_le_of_concrete S T family depth N inv slotBound sigCap hcoins
      hN hdepth hcap hdepth_pos hinv hprf hsig (hwidth n) (hkgBudget n) (hsgBudget n) hslot
      (hsigCap n) adversary hq hprfRed hsigRed

/-- Corollary of the step `eufCMA_scheme_of_prf` toward [BonehShoup2023], Section 14.6.3,
Theorem 14.6, p. 600, with `q = 2`, not the cited result: an indexed EUF-CMA secure scheme of
capacity at least `2` and a polynomial-time length-preserving family that is concretely
`(Game.WithinTimeAndQueries encBool, ε_prf)`-secure, with error negligible along every polynomial
`(t, q)` schedule, give stateless EUF-CMA security of `TreeSignature.scheme` with coins
`prfCoins family`. -/
theorem eufCMA_scheme_of_indexedEUFCMA_of_concretePRF (S : IndexedSignatureScheme)
    (hS : S.IndexedEUFCMA) (T : S.Seeded) {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {ε_prf : ℕ → ℕ × ℕ → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun B m => ProbComp.eval (prfRealGame id family B m))
      (fun B m => ProbComp.eval (prfIdealGame id id B m))
      (Game.WithinTimeAndQueries encBool) ε_prf)
    (hneg : ∀ T Q : ℕ → ℕ, PolynomiallyBounded T → PolynomiallyBounded Q →
      Negligible (fun n => ε_prf n (T n, Q n)))
    {depth budget : ℕ → ℕ}
    (hdepth : ComputableInPolyTime depth encUnary encUnary)
    (hbudget : ComputableInPolyTime budget encUnary encUnary)
    (hcap : ∀ n, 2 ≤ S.capacity n) (hdepth_pos : ∀ n, 1 ≤ depth n)
    (hwidth : ∀ n, 2 * depth n + 4 ≤ budget n) (hkgBudget : ∀ n, T.keyGenBudget n ≤ budget n)
    (hsgBudget : ∀ n, ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support, ∀ u ≤ 1, ∀ msg,
      TreeMsg S n msg → T.signBudget keys.2 u msg ≤ budget n)
    (hdepthNeg : Negligible (fun n => (1 : ℝ≥0) / 2 ^ depth n)) :
    (scheme S T (prfCoins family) (coinParam budget) depth
      (computableInPolyTime_prfCoins hpoly)
      (computableInPolyTime_coinParam hbudget) hdepth hcap hdepth_pos).EUFCMA :=
  eufCMA_scheme_of_prf S hS T
    { polyTime := hpoly
      length_eq := hlen
      secure := Game.Indistinguishable.of_timeAndQueryBounded _ hprf hneg }
    hdepth hbudget hcap hdepth_pos hwidth hkgBudget hsgBudget hdepthNeg

end TreeSignature

end Cslib.Crypto
