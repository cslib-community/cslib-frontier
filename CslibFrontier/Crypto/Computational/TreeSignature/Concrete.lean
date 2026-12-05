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
# Conditional concrete `(t, q, ε)` security steps for binary stateless tree signatures

This module lifts the one-parameter bound of
`CslibFrontier.Crypto.Computational.TreeSignature.Security`
(`TreeSignature.succProbability_eufCmaGame_scheme_le`) for `TreeSignature.scheme` with coins
`prfCoins family` into `Game.SuccWithin`, without modifying existing source files or introducing
new hardness assumption predicates.

The PRF is assumed concretely `(Game.WithinTimeAndQueries encBool, ε_prf)`-secure, and the indexed
scheme `S` concretely `(Game.WithinOracleTimeUpTo encIndexedSignedMessage pkLen, ε_sig)`-unforgeable
against indexed forgers running within `t` oracle steps on verification keys of length at most
`pkLen n` (covering `keys.1` across `S.keyGen n`). A `Q`-query forger against the binary tree of
depth `depth n` then forges with probability at most `ε_prf (N n) r_prf + dyadicSize (slotBound n) *
ε_sig n t_sig + Q ^ 2 / 2 ^ (depth n + 1)`, where `r_prf` and `t_sig` are the resources of the
two explicit reductions `coinDistinguisher (treeCoinAdversary …)` and `indexedForger …`.

These are **conditional reduction steps** toward [BonehShoup2023], Section 14.6.3, Theorem 14.6,
p. 600, in the binary specialization `q = 2`:
* unlike the asymptotic `TreeSignature.Security` theorems (which certify `treeCoinAdversary` and
  `indexedForger` via `IsOraclePPT`), the concrete steps here leave the reduction-budget transfers
  `hprfRed` and `hsigRed` explicit rather than compiling oracle-time certificates across the two
  reductions, and Theorem 14.6 itself also establishes efficient scheme constructions;
* as in `CslibFrontier.Crypto.Computational.TreeSignature.Security`, the PRF premise covers all
  key lengths and queries rather than only the tree coin requests (#5293); and
* because pointwise transition-and-query `Game.WithinTimeAndQueries` budgets without code/table
  size accounting admit finite-control lookup distinguishers (#5285), no asymptotic PRF recovery
  headline is claimed from pointwise `Game.WithinTimeAndQueries` premises.

## Main results

* `Cslib.Crypto.TreeSignature.succProbability_eufCmaGame_scheme_le_of_reduction_le`: step helper
  giving the per-forger concrete bound from explicit resource bounds on `coinDistinguisher` and
  `indexedForger`.
* `Cslib.Crypto.TreeSignature.succWithin_eufCmaGame_scheme_of_reduction_within`: step helper via
  `Game.SuccWithin.of_reduction` transferring `(ε_prf, ε_sig)` to outer tree forgers budgeted by
  `(t, Q)` (`Game.WithinOracleTimeUpTo _ treePkLen` and query bound `Q` with `Q * depth n ≤
  slotBound n`), conditional on explicit reduction-budget transfers `hprfRed` and `hsigRed`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023],
  Sections 14.6.2 and 14.6.3, Theorem 14.6 (p. 600).
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal

namespace TreeSignature

/-- Step helper: per-forger conditional bound for `TreeSignature.scheme` at one parameter `n` (a
binary `q = 2` step toward [BonehShoup2023], Section 14.6.3, Theorem 14.6, p. 600, using a PRF on
all queries rather than the source's coin-domain PRF). Assumes `hpkLen` covers every verification
key emitted by `S.keyGen n`, and directly takes the resource bounds `hprfRed` and `hsigRed` on the
constructed reductions `coinDistinguisher (treeCoinAdversary …)` and `indexedForger …` rather than
deriving them from an oracle-time witness on `adversary`. -/
theorem succProbability_eufCmaGame_scheme_le_of_reduction_le (S : IndexedSignatureScheme)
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
    {n Q : ℕ} (hpkLen : ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support, keys.1.length ≤ pkLen n)
    (hwidth : 2 * depth n + 4 ≤ N n) (hkgBudget : T.keyGenBudget n ≤ N n)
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
  let _ := hpkLen
  refine (succProbability_eufCmaGame_scheme_le S T family depth N inv slotBound sigCap hcoins hN
    hdepth hcap hdepth_pos hinv hwidth hkgBudget hsgBudget hslot hsigCap adversary hq).trans ?_
  refine add_le_add (add_le_add (hprf _ _ _ hprfRed) ?_) le_rfl
  exact mul_le_mul_of_nonneg_left (hsig _ _ _ hsigRed) zero_le

/-- Step helper: conditional `Game.SuccWithin` transfer for `TreeSignature.scheme` via
`Game.SuccWithin.of_reduction`, a binary `q = 2` step toward [BonehShoup2023], Section 14.6.3,
Theorem 14.6, p. 600 (using a full-domain PRF hypothesis, #5293). Admits outer tree forgers
running within `(t, Q)` (`Game.WithinOracleTimeUpTo (encProd encBits encBits) treePkLen` and query
count `Q` with `Q * depth n ≤ slotBound n`), requires `pkLen` and `treePkLen` to cover the actual
verification-key supports of `S.keyGen n` and `(scheme …).keyGen n`, and leaves the two reduction
budget transfers `hprfRed` and `hsigRed` explicit rather than deriving them from `adversary`. -/
theorem succWithin_eufCmaGame_scheme_of_reduction_within (S : IndexedSignatureScheme)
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
    {pkLen treePkLen : ℕ → ℕ} {ε_sig : ℕ → ℕ → ℝ≥0}
    (hsig : Game.SuccWithin (fun B n => ProbComp.eval (S.indexedEufCmaGame B n))
      (Game.WithinOracleTimeUpTo encIndexedSignedMessage pkLen) ε_sig)
    (hpkLen : ∀ n, ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support, keys.1.length ≤ pkLen n)
    (htreePkLen : ∀ n, ∀ root ∈ (ProbComp.eval (S.keyGen n)).support,
      (encProd encUnary encBits (n, root.1)).length ≤ treePkLen n)
    (hwidth : ∀ n, 2 * depth n + 4 ≤ N n) (hkgBudget : ∀ n, T.keyGenBudget n ≤ N n)
    (hsgBudget : ∀ n, ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support, ∀ u ≤ 1, ∀ msg,
      TreeMsg S n msg → T.signBudget keys.2 u msg ≤ N n)
    (hsigCap : ∀ n, ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support, ∀ u ≤ 1, ∀ msg,
      TreeMsg S n msg →
      ∀ σ ∈ (ProbComp.eval (S.sign keys.2 u msg)).support, σ.length ≤ sigCap n)
    (prfRes : ℕ → ℕ × ℕ → ℕ × ℕ) (sigTime : ℕ → ℕ × ℕ → ℕ)
    (hprfRed : ∀ n (r : ℕ × ℕ) (A : Forger),
      (Game.WithinOracleTimeUpTo (encProd encBits encBits) treePkLen n r.1 A ∧
        (∀ root ∈ (ProbComp.eval (S.keyGen n)).support,
          (A n (encProd encUnary encBits (n, root.1))).IsQueryBounded r.2) ∧
        r.2 * depth n ≤ slotBound n) →
      Game.WithinTimeAndQueries encBool (N n) (prfRes n r)
        (coinDistinguisher (treeCoinAdversary S T depth N inv A)))
    (hsigRed : ∀ n (r : ℕ × ℕ) (A : Forger),
      (Game.WithinOracleTimeUpTo (encProd encBits encBits) treePkLen n r.1 A ∧
        (∀ root ∈ (ProbComp.eval (S.keyGen n)).support,
          (A n (encProd encUnary encBits (n, root.1))).IsQueryBounded r.2) ∧
        r.2 * depth n ≤ slotBound n) →
      Game.WithinOracleTimeUpTo encIndexedSignedMessage pkLen n (sigTime n r)
        (indexedForger S depth slotBound sigCap A)) :
    Game.SuccWithin
      (fun A n => ProbComp.eval
        ((scheme S T (prfCoins family) N depth hcoins hN hdepth hcap hdepth_pos).eufCmaGame A n))
      (fun n (r : ℕ × ℕ) A =>
        Game.WithinOracleTimeUpTo (encProd encBits encBits) treePkLen n r.1 A ∧
        (∀ root ∈ (ProbComp.eval (S.keyGen n)).support,
          (A n (encProd encUnary encBits (n, root.1))).IsQueryBounded r.2) ∧
        r.2 * depth n ≤ slotBound n)
      (fun n r => ε_prf (N n) (prfRes n r) + dyadicSize (slotBound n) * ε_sig n (sigTime n r) +
        (r.2 ^ 2 : ℝ≥0) / 2 ^ (depth n + 1)) := by
  let _ := hpkLen
  let _ := htreePkLen
  refine (hsig.of_reduction (indexedForger S depth slotBound sigCap) sigTime
    (fun n _ => dyadicSize (slotBound n))
    (fun n r => ε_prf (N n) (prfRes n r) + (r.2 ^ 2 : ℝ≥0) / 2 ^ (depth n + 1))
    hsigRed fun n r adversary hw => ?_).mono fun n r => by rw [add_left_comm, ← add_assoc]
  rcases hw with ⟨ht, hq, hslot⟩
  have hle := succProbability_eufCmaGame_scheme_le S T family depth N inv slotBound sigCap hcoins
    hN hdepth hcap hdepth_pos hinv (hwidth n) (hkgBudget n) (hsgBudget n) hslot (hsigCap n)
    adversary hq
  have hpr : Game.advantage
      (ProbComp.eval (prfRealGame id family
        (coinDistinguisher (treeCoinAdversary S T depth N inv adversary)) (N n)))
      (ProbComp.eval (prfIdealGame id id
        (coinDistinguisher (treeCoinAdversary S T depth N inv adversary)) (N n))) ≤
      ε_prf (N n) (prfRes n r) := hprf _ _ _ (hprfRed n r adversary ⟨ht, hq, hslot⟩)
  calc Game.succProbability (ProbComp.eval
        ((scheme S T (prfCoins family) N depth hcoins hN hdepth hcap hdepth_pos).eufCmaGame
          adversary n))
      ≤ _ := hle
    _ ≤ (ε_prf (N n) (prfRes n r) + dyadicSize (slotBound n) *
          Game.succProbability (ProbComp.eval
            (S.indexedEufCmaGame (indexedForger S depth slotBound sigCap adversary) n))) +
        (r.2 ^ 2 : ℝ≥0) / 2 ^ (depth n + 1) := add_le_add (add_le_add hpr le_rfl) le_rfl
    _ = _ := by rw [add_assoc, add_left_comm]

end TreeSignature

end Cslib.Crypto
