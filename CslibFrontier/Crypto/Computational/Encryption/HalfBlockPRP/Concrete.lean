/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.HalfBlockPRP.CCA
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Probability.BitString
import CslibFrontier.Tactic.PPT

/-!
# Concrete Security and Tightness of the Half-Block PRP Encryption Scheme

This module lifts the security and impossibility results of
`CslibFrontier/Crypto/Computational/Encryption/HalfBlockPRP.lean` and
`CslibFrontier/Crypto/Computational/Encryption/HalfBlockPRP/CCA.lean` to concrete
`Game.IndistinguishableWithin` and `Game.SuccWithin` statements:

* **Unconditional ideal Strong-PRP CCA bound (`halfBlockCipher_ideal_indistinguishableWithin`):**
  every `Q`-query CCA adversary sees an ideal strong PRP bound of
  `Q.choose 2 * 2⁻ⁿ + 2 * Q.choose 2 * 2⁻²ⁿ` under `Game.WithinQueries`.
* **Conditional Strong-PRP → IND-CCA2 step helpers (`#5285`, `#11120`):**
  `halfBlockCipher_cca_indistinguishableWithin_of_reduction_le`,
  `halfBlockCipher_cca_indistinguishableWithin_queries_of_reduction_le`, and
  `halfBlockCipher_cca_indistinguishableWithin_pptQueries_of_reduction_le` are **conditional
  reduction step helpers** taking an explicit Strong-PRP `Game.IndistinguishableWithin` hypothesis
  without making hidden runtime or description-size assumptions.
* **Unconditional `0`-query ciphertext-unforgeability break
  (`not_halfBlockCipher_encForge_succWithin`):**
  `F.allOnesForger` makes `0` queries (`IsQueryBounded ... 0`) and breaks `encForgeGame` with
  probability `1`.
* **Unconditional `q`-query nonce-collision CCA2 attack (`halfBlockRepeatNonceAdv`):**
  a uniform oracle-PPT (`IsOraclePPT encBool`) `q`-query chosen-ciphertext distinguisher (using
  only `q n` encryption queries) achieves exact CCA advantage `1 - (1 - 2⁻ⁿ) ^ (q n - 1)` for
  every block cipher `F` (`1 ≤ n`, `1 ≤ q n`). At `q n = 2`, its advantage equals `2⁻ⁿ`,
  matching the leading `Q.choose 2 * 2⁻ⁿ` term of `halfBlockCipher_ideal_indistinguishableWithin`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 9.5, Exercise 9.5 (CCA2 security and ciphertext-integrity failure of `halfBlockCipher`).
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

section IdealAndConditional

/-- **Unconditional ideal Strong-PRP CCA bound:** against an ideal random permutation on `2 * n`-bit
blocks, any CCA adversary making at most `Q` oracle queries has distinguishing advantage at most
`Q.choose 2 * 2⁻ⁿ + 2 * Q.choose 2 * 2⁻²ⁿ`. -/
theorem halfBlockCipher_ideal_indistinguishableWithin :
    Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval
        (strongPRPIdealGame (fun m => 2 * m) (ccaToStrongPRPAdversary false adv) n))
      (fun adv n => ProbComp.eval
        (strongPRPIdealGame (fun m => 2 * m) (ccaToStrongPRPAdversary true adv) n))
      Game.WithinQueries
      (fun n Q =>
        (Q.choose 2 : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹ +
          2 * (Q.choose 2 : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹ ^ 2) := by
  intro n Q adv hw
  apply NNReal.coe_le_coe.mp
  have h := advantage_strongPRPIdealGame_ccaToStrongPRPAdversary_le adv n Q hw
  push_cast
  exact h

/-- **Conditional Strong-PRP → IND-CCA2 step helper (`#5285`, `#11120`):** given a concrete
Strong-PRP bound `(WithinPRP, ε)` for `F`, a query budget `qBound n r`, and a resource map `mapRes`
embedding `ccaToStrongPRPAdversary bit adv` into `WithinPRP`, `(F.halfBlockCipher hblock).ccaGame`
is concretely `Within`-indistinguishable with loss
`2 * ε n (mapRes n r) + q.choose 2 * 2⁻ⁿ + 2 * q.choose 2 * 2⁻²ⁿ`. -/
theorem halfBlockCipher_cca_indistinguishableWithin_of_reduction_le
    (F : BlockCipher) (hblock : ∀ n, F.blockLen n = 2 * n)
    {Resource ResourcePRP : Type*}
    (Within : ℕ → Resource → CCAAdversary → Prop)
    (qBound : ℕ → Resource → ℕ)
    {WithinPRP : ℕ → ResourcePRP → StrongPRPDistinguisher → Prop}
    (mapRes : ℕ → Resource → ResourcePRP)
    {ε : ℕ → ResourcePRP → ℝ≥0}
    (hq : ∀ n r adv, Within n r adv → Game.WithinQueries n (qBound n r) adv)
    (hred : ∀ n r adv bit, Within n r adv →
      WithinPRP n (mapRes n r) (ccaToStrongPRPAdversary bit adv))
    (hprp : Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (F.strongPRPRealGame adv n))
      (fun adv n => ProbComp.eval (strongPRPIdealGame F.blockLen adv n))
      WithinPRP ε) :
    Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval ((F.halfBlockCipher hblock).ccaGame adv false n))
      (fun adv n => ProbComp.eval ((F.halfBlockCipher hblock).ccaGame adv true n))
      Within
      (fun n r =>
        2 * ε n (mapRes n r) + ((qBound n r).choose 2 : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹ +
          2 * ((qBound n r).choose 2 : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹ ^ 2) := by
  intro n r adv hw
  have hcca := F.advantage_ccaGame_halfBlockCipher_le hblock adv n (qBound n r) (hq n r adv hw)
  have h0 : (Game.advantage
      (ProbComp.eval (F.strongPRPRealGame (ccaToStrongPRPAdversary false adv) n))
      (ProbComp.eval (strongPRPIdealGame F.blockLen (ccaToStrongPRPAdversary false adv) n)) :
        ℝ) ≤ ε n (mapRes n r) :=
    NNReal.coe_le_coe.mpr (hprp n (mapRes n r) (ccaToStrongPRPAdversary false adv)
      (hred n r adv false hw))
  have h1 : (Game.advantage
      (ProbComp.eval (F.strongPRPRealGame (ccaToStrongPRPAdversary true adv) n))
      (ProbComp.eval (strongPRPIdealGame F.blockLen (ccaToStrongPRPAdversary true adv) n)) :
        ℝ) ≤ ε n (mapRes n r) :=
    NNReal.coe_le_coe.mpr (hprp n (mapRes n r) (ccaToStrongPRPAdversary true adv)
      (hred n r adv true hw))
  apply NNReal.coe_le_coe.mp
  calc (Game.advantage ((F.halfBlockCipher hblock).ccaGame adv false n).eval
          ((F.halfBlockCipher hblock).ccaGame adv true n).eval : ℝ)
      ≤ (Game.advantage (F.strongPRPRealGame (ccaToStrongPRPAdversary false adv) n).eval
            (strongPRPIdealGame F.blockLen (ccaToStrongPRPAdversary false adv) n).eval : ℝ) +
          (Game.advantage (F.strongPRPRealGame (ccaToStrongPRPAdversary true adv) n).eval
            (strongPRPIdealGame F.blockLen (ccaToStrongPRPAdversary true adv) n).eval : ℝ) +
          (↑((qBound n r).choose 2) * (2 ^ n)⁻¹ +
            2 * ↑((qBound n r).choose 2) * (2 ^ n)⁻¹ ^ 2) := hcca
    _ ≤ (ε n (mapRes n r) : ℝ) + (ε n (mapRes n r) : ℝ) +
          (↑((qBound n r).choose 2) * (2 ^ n)⁻¹ +
            2 * ↑((qBound n r).choose 2) * (2 ^ n)⁻¹ ^ 2) := by gcongr
    _ = ((2 * ε n (mapRes n r) + ((qBound n r).choose 2 : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹ +
          2 * ((qBound n r).choose 2 : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹ ^ 2 : ℝ≥0) : ℝ) := by
        push_cast
        ring

/-- Conditional Strong-PRP → IND-CCA2 step helper under pure query budgets
(`Game.WithinQueries`). -/
theorem halfBlockCipher_cca_indistinguishableWithin_queries_of_reduction_le
    (F : BlockCipher) (hblock : ∀ n, F.blockLen n = 2 * n)
    {ResourcePRP : Type*}
    {WithinPRP : ℕ → ResourcePRP → StrongPRPDistinguisher → Prop}
    (mapRes : ℕ → ℕ → ResourcePRP)
    {ε : ℕ → ResourcePRP → ℝ≥0}
    (hred : ∀ n Q adv bit, Game.WithinQueries n Q adv →
      WithinPRP n (mapRes n Q) (ccaToStrongPRPAdversary bit adv))
    (hprp : Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (F.strongPRPRealGame adv n))
      (fun adv n => ProbComp.eval (strongPRPIdealGame F.blockLen adv n))
      WithinPRP ε) :
    Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval ((F.halfBlockCipher hblock).ccaGame adv false n))
      (fun adv n => ProbComp.eval ((F.halfBlockCipher hblock).ccaGame adv true n))
      Game.WithinQueries
      (fun n Q =>
        2 * ε n (mapRes n Q) + (Q.choose 2 : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹ +
          2 * (Q.choose 2 : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹ ^ 2) :=
  halfBlockCipher_cca_indistinguishableWithin_of_reduction_le F hblock
    Game.WithinQueries (fun _ Q => Q) mapRes (fun _ _ _ hw => hw) hred hprp

/-- Conditional Strong-PRP → IND-CCA2 step helper preserving both query budgets
(`isQueryBounded_ccaToStrongPRPAdversary`) and uniform strict oracle-PPT
(`isOraclePPT_ccaToStrongPRPAdversary`). -/
theorem halfBlockCipher_cca_indistinguishableWithin_pptQueries_of_reduction_le
    (F : BlockCipher) (hblock : ∀ n, F.blockLen n = 2 * n)
    {ε : ℕ → ℕ → ℝ≥0}
    (hprp : Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (F.strongPRPRealGame adv n))
      (fun adv n => ProbComp.eval (strongPRPIdealGame F.blockLen adv n))
      (fun n Q adv => Game.WithinQueries n Q adv ∧ IsOraclePPT encBool adv) ε) :
    Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval ((F.halfBlockCipher hblock).ccaGame adv false n))
      (fun adv n => ProbComp.eval ((F.halfBlockCipher hblock).ccaGame adv true n))
      (fun n Q adv => Game.WithinQueries n Q adv ∧ IsOraclePPT encBool adv)
      (fun n Q =>
        2 * ε n Q + (Q.choose 2 : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹ +
          2 * (Q.choose 2 : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹ ^ 2) :=
  halfBlockCipher_cca_indistinguishableWithin_of_reduction_le F hblock
    (fun n Q adv => Game.WithinQueries n Q adv ∧ IsOraclePPT encBool adv)
    (fun _ Q => Q) (fun _ Q => Q) (fun _ _ _ hw => hw.1)
    (fun n _ adv bit hw =>
      ⟨isQueryBounded_ccaToStrongPRPAdversary bit adv n [] hw.1,
        isOraclePPT_ccaToStrongPRPAdversary hw.2 bit⟩)
    hprp

end IdealAndConditional

section ZeroQueryEncForge

/-- `F.allOnesForger` issues `0` external encryption queries. -/
theorem isQueryBounded_allOnesForger (F : BlockCipher) (n : ℕ) (aux : List Bool) :
    (F.allOnesForger n aux).IsQueryBounded 0 :=
  OracleComp.IsCostBounded.pure _ 0

/-- **Unconditional `0`-query ciphertext-unforgeability break (`encForgeGame`):** every admissible
`Within` class containing `F.allOnesForger` fails any bound `ε n r < 1`. -/
theorem not_halfBlockCipher_encForge_succWithin_zeroQuery
    (F : BlockCipher) (hblock : ∀ n, F.blockLen n = 2 * n)
    {Resource : Type*} (Within : ℕ → Resource → CIAdversary → Prop)
    (ε : ℕ → Resource → ℝ≥0) (n : ℕ) (r : Resource)
    (hw : Within n r F.allOnesForger) (hlt : ε n r < 1) :
    ¬ Game.SuccWithin
      (fun adv m => ProbComp.eval ((F.halfBlockCipher hblock).encForgeGame adv m))
      Within ε := by
  intro hs
  have hle := hs n r F.allOnesForger hw
  dsimp only at hle
  rw [F.eval_encForgeGame_halfBlockCipher_allOnesForger hblock n] at hle
  simp only [Game.succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one] at hle
  exact not_lt_of_ge hle hlt

/-- **Unconditional oracle-PPT and query-bounded `encForgeGame` refutation:** for every query
budget `Q : ℕ` (including `Q = 0`) and security parameter `n`,
`(F.halfBlockCipher hblock).encForgeGame` breaks any `(Game.WithinQueries ∧ IsOraclePPT encBits)`
bound `ε n Q < 1`. -/
theorem not_halfBlockCipher_encForge_succWithin_pptQueries
    (F : BlockCipher) (hblock : ∀ n, F.blockLen n = 2 * n)
    (ε : ℕ → ℕ → ℝ≥0) (n Q : ℕ) (hlt : ε n Q < 1) :
    ¬ Game.SuccWithin
      (fun adv m => ProbComp.eval ((F.halfBlockCipher hblock).encForgeGame adv m))
      (fun m Q' adv => Game.WithinQueries m Q' adv ∧ IsOraclePPT encBits adv) ε :=
  not_halfBlockCipher_encForge_succWithin_zeroQuery F hblock _ ε n Q
    ⟨(isQueryBounded_allOnesForger F n []).mono (Nat.zero_le Q), F.isOraclePPT_allOnesForger⟩ hlt

end ZeroQueryEncForge

section RepeatNonceAttack

private def repeatNoncePair (n : ℕ) (diffSecond : Bool) : List Bool :=
  encProd encBits encBits
    (List.replicate n false, if diffSecond then List.replicate n true else List.replicate n false)

private def repeatNonceLoop (n : ℕ) (c0 : List Bool) (m : ℕ) (hit : Bool) :
    WordOracleComp Bool Bool :=
  OracleComp.iterate m
    (fun acc => do
      let c ← List.take (2 * n) <$> ProbOracleComp.query (false, repeatNoncePair n true)
      return acc || (c == c0))
    hit

/-- Explicit `q n`-query CCA distinguisher against `BlockCipher.halfBlockCipher`: when `1 ≤ q n`,
it encrypts `(0ⁿ, 0ⁿ)` once to record `c0` and then queries `(0ⁿ, 1ⁿ)` `q n - 1` times, outputting
`true` iff any subsequent reply collides with `c0` (making `0` decryption queries). -/
def halfBlockRepeatNonceAdv (q : ℕ → ℕ) : CCAAdversary :=
  fun n _ =>
    match q n with
    | 0 => pure false
    | m + 1 => do
      let c0 ← List.take (2 * n) <$> ProbOracleComp.query (false, repeatNoncePair n false)
      repeatNonceLoop n c0 m false

private theorem isQueryBounded_repeatNonceLoop (n : ℕ) (c0 : List Bool) (m : ℕ) (hit : Bool) :
    (repeatNonceLoop n c0 m hit).IsQueryBounded m := by
  induction m generalizing hit with
  | zero => exact OracleComp.IsCostBounded.pure hit 0
  | succ m ih =>
    unfold repeatNonceLoop
    rw [OracleComp.iterate_succ_bind]
    have hq : (List.take (2 * n) <$> (ProbOracleComp.query (false, repeatNoncePair n true) :
        WordOracleComp Bool (List Bool))).IsQueryBounded 1 :=
      (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.isCostBounded_query _ _)
    have hstep : (do
        let c ← List.take (2 * n) <$> (ProbOracleComp.query (false, repeatNoncePair n true) :
          WordOracleComp Bool (List Bool))
        return hit || (c == c0)).IsQueryBounded 1 := by
      simpa using hq.bind fun c => OracleComp.IsCostBounded.pure (hit || (c == c0)) 0
    unfold repeatNonceLoop at ih
    simpa only [Nat.add_comm] using hstep.bind fun next => ih next

/-- `halfBlockRepeatNonceAdv q` issues at most `q n` oracle queries on every input `(n, aux)`. -/
theorem isQueryBounded_halfBlockRepeatNonceAdv (q : ℕ → ℕ) (n : ℕ) (aux : List Bool) :
    (halfBlockRepeatNonceAdv q n aux).IsQueryBounded (q n) := by
  unfold halfBlockRepeatNonceAdv
  cases hqn : q n with
  | zero => exact OracleComp.IsCostBounded.pure false 0
  | succ m =>
    have hq : (List.take (2 * n) <$> (ProbOracleComp.query (false, repeatNoncePair n false) :
        WordOracleComp Bool (List Bool))).IsQueryBounded 1 :=
      (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.isCostBounded_query _ _)
    simpa [Nat.add_comm] using hq.bind fun c0 => isQueryBounded_repeatNonceLoop n c0 m false

/-- Whenever `q : ℕ → ℕ` is computable in polynomial time, `halfBlockRepeatNonceAdv q` is a
uniform strict oracle-PPT adversary (`IsOraclePPT encBool`). -/
theorem isOraclePPT_halfBlockRepeatNonceAdv {q : ℕ → ℕ}
    (hq : ComputableInPolyTime q encUnary encUnary) :
    IsOraclePPT encBool (halfBlockRepeatNonceAdv q) := by
  have hcount : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => q p.1.1 - 1)
      (encProd (encProd encUnary encBits) encBits) encUnary := by
    fun_prop
  have hstep : IsOraclePPTOn (encProd (encProd (encProd encUnary encBits) encBits) encBool) encBool
      (fun pair => do
        let c ← List.take (2 * pair.1.1.1) <$>
          ProbOracleComp.query (false, repeatNoncePair pair.1.1.1 true)
        return pair.2 || (c == pair.1.2)) := by
    dsimp only [repeatNoncePair]
    ppt
  have hloop : IsOraclePPTOn (encProd (encProd encUnary encBits) encBits) encBool
      (fun pair => repeatNonceLoop pair.1.1 pair.2 (q pair.1.1 - 1) false) := by
    simpa only [repeatNonceLoop] using
      IsOraclePPTOn.iterateWith_of_bounded_growth hcount (by fun_prop) hstep
        (growth := fun _ => 2) (PolyBounded.const 2) fun _ state next _ => by
          simp only [encBool]
          cases next <;> cases state <;> decide
  have hmain : IsOraclePPTOn (encProd encUnary encBits) encBool
      (fun inp : ℕ × List Bool => halfBlockRepeatNonceAdv q inp.1 inp.2) := by
    have hfirst : IsOraclePPTOn (encProd encUnary encBits) encBits
        (fun inp : ℕ × List Bool => List.take (2 * inp.1) <$>
          ProbOracleComp.query (false, repeatNoncePair inp.1 false)) := by
      dsimp only [repeatNoncePair]
      ppt
    have hcond : IsOraclePPTOn (encProd encUnary encBits) encBool
        (fun inp : ℕ × List Bool =>
          if decide (0 < q inp.1) = true then
            (List.take (2 * inp.1) <$>
              ProbOracleComp.query (false, repeatNoncePair inp.1 false)) >>= fun c0 =>
              repeatNonceLoop inp.1 c0 (q inp.1 - 1) false
          else pure false) :=
      IsOraclePPTOn.cond (by fun_prop) (hfirst.bind_with hloop) (by ppt)
    refine hcond.congr fun inp => ?_
    unfold halfBlockRepeatNonceAdv
    cases q inp.1 with
    | zero => simp
    | succ m => simp
  exact hmain.isOraclePPT

private theorem repeatNoncePair_components (n : ℕ) (diffSecond : Bool) :
    undelimit (repeatNoncePair n diffSecond) = List.replicate n false ∧
      dropDelimited (repeatNoncePair n diffSecond) =
        (if diffSecond then List.replicate n true else List.replicate n false) := by
  refine ⟨?_, ?_⟩
  · simp [repeatNoncePair]
  · simp [repeatNoncePair]

private theorem halfBlock_encrypt_false_ne_true (F : BlockCipher)
    (hblock : ∀ n, F.blockLen n = 2 * n) {n : ℕ} (hn : 1 ≤ n)
    {k r r0 : List Bool} (hk : k.length = F.keyLen n) (hr : r.length = n) (hr0 : r0.length = n) :
    F.encrypt n k (r ++ List.replicate n true) ≠ F.encrypt n k (r0 ++ List.replicate n false) := by
  intro heq
  have hx : (r ++ List.replicate n true).length = F.blockLen n := by simp [hblock n, hr]; omega
  have hy : (r0 ++ List.replicate n false).length = F.blockLen n := by simp [hblock n, hr0]; omega
  have hdec := congrArg (F.decrypt n k) heq
  rw [F.decrypt_encrypt n k _ hk hx, F.decrypt_encrypt n k _ hk hy] at hdec
  have hdrop := congrArg (List.drop n) hdec
  rw [List.drop_append_of_le_length hr.symm.le, List.drop_append_of_le_length hr0.symm.le,
    List.drop_eq_nil_of_le hr.le, List.drop_eq_nil_of_le hr0.le,
    List.nil_append, List.nil_append] at hdrop
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hhead := congrArg List.head? hdrop
  rw [List.replicate_succ, List.replicate_succ] at hhead
  simp only [List.head?_cons, Option.some.injEq, Bool.true_eq_false] at hhead

private theorem halfBlock_take_encrypt (F : BlockCipher) (hblock : ∀ n, F.blockLen n = 2 * n)
    {n : ℕ} {k r msg : List Bool} (hk : k.length = F.keyLen n) (hr : r.length = n)
    (hmsg : msg.length = n) :
    List.take (2 * n) (F.encrypt n k (r ++ msg)) = F.encrypt n k (r ++ msg) :=
  List.take_of_length_le (by
    rw [F.length_encrypt n k _ hk (by simp [hblock n, hr, hmsg]; omega), hblock n])

private theorem halfBlock_encrypt_eq_iff (F : BlockCipher)
    (hblock : ∀ n, F.blockLen n = 2 * n) {n : ℕ}
    {k r r0 : List Bool} (hk : k.length = F.keyLen n) (hr : r.length = n) (hr0 : r0.length = n) :
    F.encrypt n k (r ++ List.replicate n false) = F.encrypt n k (r0 ++ List.replicate n false) ↔
      r = r0 := by
  constructor
  · intro heq
    have hx : (r ++ List.replicate n false).length = F.blockLen n := by simp [hblock n, hr]; omega
    have hy : (r0 ++ List.replicate n false).length = F.blockLen n := by
      simp [hblock n, hr0]; omega
    have hdec := congrArg (F.decrypt n k) heq
    rw [F.decrypt_encrypt n k _ hk hx, F.decrypt_encrypt n k _ hk hy] at hdec
    exact List.append_cancel_right hdec
  · intro h
    subst h
    rfl

private theorem runWith_repeatNonce_ccaTrue_false (F : BlockCipher)
    (hblock : ∀ n, F.blockLen n = 2 * n) {n : ℕ} (hn : 1 ≤ n)
    {k r0 : List Bool} (hk : k.length = F.keyLen n) (hr0 : r0.length = n)
    (m : ℕ) (qs : List (List Bool)) :
    ∀ p ∈ (ProbOracleComp.runWith
        (fun q s => ProbComp.eval ((F.halfBlockCipher hblock).ccaOracle n k true q s))
        (repeatNonceLoop n (F.encrypt n k (r0 ++ List.replicate n false)) m false) qs).support,
      p.1 = false := by
  induction m generalizing qs with
  | zero =>
    intro p hp
    simp only [repeatNonceLoop, OracleComp.iterate_zero, ProbOracleComp.runWith_pure,
      PMF.mem_support_pure_iff] at hp
    subst hp
    rfl
  | succ m ih =>
    intro p hp
    unfold repeatNonceLoop at hp
    rw [OracleComp.iterate_succ_bind] at hp
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, BlockCipher.halfBlockCipher,
      SymmetricCipher.ccaOracle, (repeatNoncePair_components n true).1,
      (repeatNoncePair_components n true).2, ↓reduceIte, List.length_replicate,
      beq_self_eq_true, Bool.and_self, Bool.false_eq_true, ProbComp.eval_bind, ProbComp.eval_pure,
      BitString.eval_sampleList, BitString.uniformList, PMF.map, Function.comp_def, PMF.bind_bind,
      PMF.pure_bind, Prod.map_apply, id_eq] at hp
    rw [PMF.mem_support_bind_iff] at hp
    obtain ⟨f, -, hp'⟩ := hp
    rw [halfBlock_take_encrypt F hblock hk List.length_ofFn List.length_replicate] at hp'
    have hne : F.encrypt n k (List.ofFn f ++ List.replicate n true) ≠
        F.encrypt n k (r0 ++ List.replicate n false) :=
      halfBlock_encrypt_false_ne_true F hblock hn hk List.length_ofFn hr0
    have hbeq : (F.encrypt n k (List.ofFn f ++ List.replicate n true) ==
        F.encrypt n k (r0 ++ List.replicate n false)) = false := beq_false_of_ne hne
    simp only [hbeq, Bool.or_false] at hp'
    exact ih _ _ hp'

private theorem eval_ccaGame_halfBlockCipher_repeatNonceAdv_true
    (F : BlockCipher) (hblock : ∀ n, F.blockLen n = 2 * n) (q : ℕ → ℕ)
    {n : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ q n) :
    ProbComp.eval ((F.halfBlockCipher hblock).ccaGame (halfBlockRepeatNonceAdv q) true n) true =
      0 := by
  rw [PMF.apply_eq_zero_iff]
  intro hmem
  cases hqm : q n with
  | zero => omega
  | succ m =>
    simp only [SymmetricCipher.ccaGame, halfBlockRepeatNonceAdv, hqm,
      ProbOracleComp.eval_run_interpret_eq_runWith, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, BlockCipher.halfBlockCipher,
      SymmetricCipher.ccaOracle, (repeatNoncePair_components n false).1,
      (repeatNoncePair_components n false).2, ↓reduceIte, List.length_replicate,
      beq_self_eq_true, Bool.and_self, Bool.false_eq_true, ProbComp.eval_bind, ProbComp.eval_pure,
      BitString.eval_sampleList, BitString.uniformList, PMF.map, Function.comp_def, PMF.bind_bind,
      PMF.pure_bind, Prod.map_apply, id_eq] at hmem
    simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hmem
    obtain ⟨k, -, f0, -, p, hp, hpt⟩ := hmem
    rw [halfBlock_take_encrypt F hblock List.length_ofFn List.length_ofFn
      List.length_replicate] at hp
    have hfalse := runWith_repeatNonce_ccaTrue_false F hblock hn List.length_ofFn
      List.length_ofFn m _ p hp
    rw [← hpt] at hfalse
    cases hfalse

private theorem sum_erase_inv_pow_two (n : ℕ) (f0 : Fin n → Bool) :
    ∑ _f ∈ Finset.univ.erase f0, ((2 : ℝ≥0∞) ^ n)⁻¹ =
      ((1 - ((2 : ℝ≥0) ^ n)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
  have hnn : ∑ _f ∈ Finset.univ.erase f0, ((2 : ℝ≥0) ^ n)⁻¹ = 1 - ((2 : ℝ≥0) ^ n)⁻¹ := by
    apply eq_tsub_of_add_eq
    rw [add_comm, Finset.add_sum_erase Finset.univ (fun _ => ((2 : ℝ≥0) ^ n)⁻¹)
      (Finset.mem_univ f0)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
      mul_inv_cancel₀ (by positivity : (2 : ℝ≥0) ^ n ≠ 0)]
  calc ∑ _f ∈ Finset.univ.erase f0, ((2 : ℝ≥0∞) ^ n)⁻¹
      = (((∑ _f ∈ Finset.univ.erase f0, ((2 : ℝ≥0) ^ n)⁻¹ : ℝ≥0)) : ℝ≥0∞) := by
          push_cast
          rfl
    _ = ((1 - ((2 : ℝ≥0) ^ n)⁻¹ : ℝ≥0) : ℝ≥0∞) := congrArg _ hnn

private theorem runWith_repeatNonce_ccaFalse_true (F : BlockCipher)
    (hblock : ∀ n, F.blockLen n = 2 * n) {n : ℕ} (k c0 : List Bool) (m : ℕ)
    (qs : List (List Bool)) :
    ((ProbOracleComp.runWith
        (fun q s => ProbComp.eval ((F.halfBlockCipher hblock).ccaOracle n k false q s))
        (repeatNonceLoop n c0 m true) qs).bind fun p => PMF.pure p.1) false = 0 := by
  rw [PMF.apply_eq_zero_iff]
  intro hmem
  obtain ⟨p, hp, hpf⟩ := (PMF.mem_support_bind_iff _ _ _).mp hmem
  have hkeep : ∀ m' qs' p', p' ∈ (ProbOracleComp.runWith
      (fun q s => ProbComp.eval ((F.halfBlockCipher hblock).ccaOracle n k false q s))
      (repeatNonceLoop n c0 m' true) qs').support → p'.1 = true := by
    intro m'
    induction m' with
    | zero =>
      intro qs' p' hp'
      simp only [repeatNonceLoop, OracleComp.iterate_zero, ProbOracleComp.runWith_pure,
        PMF.mem_support_pure_iff] at hp'
      subst hp'
      rfl
    | succ m' ihm =>
      intro qs' p' hp'
      unfold repeatNonceLoop at hp'
      rw [OracleComp.iterate_succ_bind] at hp'
      simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, BlockCipher.halfBlockCipher,
        SymmetricCipher.ccaOracle, (repeatNoncePair_components n true).1,
        (repeatNoncePair_components n true).2, ↓reduceIte, List.length_replicate,
        beq_self_eq_true, Bool.and_self, Bool.false_eq_true, Bool.true_or, ProbComp.eval_bind,
        ProbComp.eval_pure, BitString.eval_sampleList, BitString.uniformList, PMF.map,
        Function.comp_def, PMF.bind_bind, PMF.pure_bind, Prod.map_apply, id_eq] at hp'
      rw [PMF.mem_support_bind_iff] at hp'
      obtain ⟨_, -, hp''⟩ := hp'
      exact ihm _ _ hp''
  have hpt := hkeep m qs p hp
  simp only [PMF.mem_support_pure_iff] at hpf
  rw [hpt] at hpf
  cases hpf

private theorem runWith_repeatNonce_ccaFalse_succ_eq (F : BlockCipher)
    (hblock : ∀ n, F.blockLen n = 2 * n) {n : ℕ} {k : List Bool} (hk : k.length = F.keyLen n)
    (c0 : List Bool) (m : ℕ) (qs : List (List Bool)) :
    ((ProbOracleComp.runWith
        (fun q s => ProbComp.eval ((F.halfBlockCipher hblock).ccaOracle n k false q s))
        (repeatNonceLoop n c0 (m + 1) false) qs).bind fun p => PMF.pure p.1) =
      (PMF.uniformOfFintype (Fin n → Bool)).bind fun f =>
        (ProbOracleComp.runWith
            (fun q s => ProbComp.eval ((F.halfBlockCipher hblock).ccaOracle n k false q s))
            (repeatNonceLoop n c0 m (F.encrypt n k (List.ofFn f ++ List.replicate n false) ==
              c0)) (F.encrypt n k (List.ofFn f ++ List.replicate n false) :: qs)).bind
          fun p => PMF.pure p.1 := by
  unfold repeatNonceLoop
  rw [OracleComp.iterate_succ_bind]
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, BlockCipher.halfBlockCipher,
    SymmetricCipher.ccaOracle, (repeatNoncePair_components n true).1,
    (repeatNoncePair_components n true).2, ↓reduceIte, List.length_replicate,
    beq_self_eq_true, Bool.and_self, Bool.false_eq_true, Bool.false_or, ProbComp.eval_bind,
    ProbComp.eval_pure, BitString.eval_sampleList, BitString.uniformList, PMF.map,
    Function.comp_def, PMF.bind_bind, PMF.pure_bind, Prod.map_apply, id_eq]
  congr 1
  funext f
  rw [halfBlock_take_encrypt F hblock hk List.length_ofFn List.length_replicate]

private theorem runWith_repeatNonce_ccaFalse_miss (F : BlockCipher)
    (hblock : ∀ n, F.blockLen n = 2 * n) {n : ℕ} {k : List Bool} (hk : k.length = F.keyLen n)
    (f0 : Fin n → Bool) (m : ℕ) (qs : List (List Bool)) :
    ((ProbOracleComp.runWith
        (fun q s => ProbComp.eval ((F.halfBlockCipher hblock).ccaOracle n k false q s))
        (repeatNonceLoop n (F.encrypt n k (List.ofFn f0 ++ List.replicate n false)) m false)
        qs).bind fun p => PMF.pure p.1) false =
      ((1 - ((2 : ℝ≥0) ^ n)⁻¹ : ℝ≥0) : ℝ≥0∞) ^ m := by
  induction m generalizing qs with
  | zero =>
    simp [repeatNonceLoop, OracleComp.iterate_zero]
  | succ m ih =>
    let c0 := F.encrypt n k (List.ofFn f0 ++ List.replicate n false)
    rw [runWith_repeatNonce_ccaFalse_succ_eq F hblock hk c0 m qs, PMF.bind_apply, tsum_fintype]
    simp only [PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Nat.cast_pow, Nat.cast_ofNat]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ f0)]
    have hhit : ((2 : ℝ≥0∞) ^ n)⁻¹ * ((ProbOracleComp.runWith
        (fun q s => ProbComp.eval ((F.halfBlockCipher hblock).ccaOracle n k false q s))
        (repeatNonceLoop n c0 m (c0 == c0)) (c0 :: qs)).bind fun p => PMF.pure p.1) false = 0 := by
      simp only [beq_self_eq_true]
      rw [runWith_repeatNonce_ccaFalse_true F hblock k c0 m (c0 :: qs), mul_zero]
    have hmiss : ∀ f ∈ Finset.univ.erase f0,
        ((2 : ℝ≥0∞) ^ n)⁻¹ * ((ProbOracleComp.runWith
          (fun q s => ProbComp.eval ((F.halfBlockCipher hblock).ccaOracle n k false q s))
          (repeatNonceLoop n c0 m (F.encrypt n k (List.ofFn f ++ List.replicate n false) ==
            c0)) (F.encrypt n k (List.ofFn f ++ List.replicate n false) :: qs)).bind
            fun p => PMF.pure p.1) false =
          ((2 : ℝ≥0∞) ^ n)⁻¹ * ((1 - ((2 : ℝ≥0) ^ n)⁻¹ : ℝ≥0) : ℝ≥0∞) ^ m := fun f hf => by
      have hne : f ≠ f0 := (Finset.mem_erase.mp hf).1
      have hneList : List.ofFn f ≠ List.ofFn f0 := fun heq => hne (List.ofFn_injective heq)
      have henc : F.encrypt n k (List.ofFn f ++ List.replicate n false) ≠ c0 := by
        intro heq
        exact hneList ((halfBlock_encrypt_eq_iff F hblock hk List.length_ofFn
          List.length_ofFn).mp heq)
      have hbeq : (F.encrypt n k (List.ofFn f ++ List.replicate n false) == c0) = false :=
        beq_false_of_ne henc
      simp only [hbeq]
      rw [ih]
    rw [hhit, zero_add, Finset.sum_congr rfl hmiss, ← Finset.sum_mul, sum_erase_inv_pow_two,
      ← pow_succ']

private theorem eval_repeatNonceAdv_false_key
    (F : BlockCipher) (hblock : ∀ n, F.blockLen n = 2 * n)
    {n m : ℕ} {k : List Bool} (hk : k.length = F.keyLen n) :
    ((ProbOracleComp.runWith
        (fun req s => ProbComp.eval ((F.halfBlockCipher hblock).ccaOracle n k false req s))
        (do
          let c0 ← List.take (2 * n) <$> ProbOracleComp.query (false, repeatNoncePair n false)
          repeatNonceLoop n c0 m false) []).bind fun p => PMF.pure p.1) false =
      (((1 - ((2 : ℝ≥0) ^ n)⁻¹ : ℝ≥0) ^ m : ℝ≥0) : ℝ≥0∞) := by
  have hkey :
      ((ProbOracleComp.runWith
          (fun req s => ProbComp.eval ((F.halfBlockCipher hblock).ccaOracle n k false req s))
          (do
            let c0 ← List.take (2 * n) <$> ProbOracleComp.query (false, repeatNoncePair n false)
            repeatNonceLoop n c0 m false) []).bind fun p => PMF.pure p.1) =
        (PMF.uniformOfFintype (Fin n → Bool)).bind fun f0 =>
          (ProbOracleComp.runWith
            (fun req s => ProbComp.eval ((F.halfBlockCipher hblock).ccaOracle n k false req s))
            (repeatNonceLoop n (F.encrypt n k (List.ofFn f0 ++ List.replicate n false)) m false)
            [F.encrypt n k (List.ofFn f0 ++ List.replicate n false)]).bind
            fun p => PMF.pure p.1 := by
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, BlockCipher.halfBlockCipher, SymmetricCipher.ccaOracle,
      (repeatNoncePair_components n false).1, (repeatNoncePair_components n false).2, ↓reduceIte,
      List.length_replicate, beq_self_eq_true, Bool.and_self, Bool.false_eq_true,
      ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList, BitString.uniformList,
      PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind, Prod.map_apply, id_eq]
    congr 1
    funext f0
    rw [halfBlock_take_encrypt F hblock hk List.length_ofFn List.length_replicate]
  rw [hkey, PMF.bind_apply, tsum_fintype]
  have hterm : ∀ f0 : Fin n → Bool,
      (PMF.uniformOfFintype (Fin n → Bool)) f0 * ((ProbOracleComp.runWith
        (fun req s => ProbComp.eval ((F.halfBlockCipher hblock).ccaOracle n k false req s))
        (repeatNonceLoop n (F.encrypt n k (List.ofFn f0 ++ List.replicate n false)) m false)
        [F.encrypt n k (List.ofFn f0 ++ List.replicate n false)]).bind
        fun p => PMF.pure p.1) false =
        (PMF.uniformOfFintype (Fin n → Bool)) f0 *
          ((1 - ((2 : ℝ≥0) ^ n)⁻¹ : ℝ≥0) : ℝ≥0∞) ^ m := fun f0 => by
    rw [runWith_repeatNonce_ccaFalse_miss F hblock hk f0 m]
  simp only [hterm, ← Finset.sum_mul]
  have hsum : ∑ f0 : Fin n → Bool, (PMF.uniformOfFintype (Fin n → Bool)) f0 = 1 := by
    simpa [tsum_fintype] using (PMF.uniformOfFintype (Fin n → Bool)).tsum_coe
  rw [hsum, one_mul, ENNReal.coe_pow]

private theorem eval_ccaGame_halfBlockCipher_repeatNonceAdv_false
    (F : BlockCipher) (hblock : ∀ n, F.blockLen n = 2 * n) (q : ℕ → ℕ)
    {n : ℕ} (hq : 1 ≤ q n) :
    ProbComp.eval ((F.halfBlockCipher hblock).ccaGame (halfBlockRepeatNonceAdv q) false n) false =
      (((1 - ((2 : ℝ≥0) ^ n)⁻¹ : ℝ≥0) ^ (q n - 1) : ℝ≥0) : ℝ≥0∞) := by
  cases hqm : q n with
  | zero => omega
  | succ m =>
    simp only [Nat.add_sub_cancel]
    have hkeyGen : (F.halfBlockCipher hblock).keyGen n = BitString.sampleList (F.keyLen n) := rfl
    have hgame : ProbComp.eval
        ((F.halfBlockCipher hblock).ccaGame (halfBlockRepeatNonceAdv q) false n) =
        (BitString.uniformList (F.keyLen n)).bind fun k =>
          (ProbOracleComp.runWith
            (fun req s => ProbComp.eval ((F.halfBlockCipher hblock).ccaOracle n k false req s))
            (do
              let c0 ← List.take (2 * n) <$> ProbOracleComp.query (false, repeatNoncePair n false)
              repeatNonceLoop n c0 m false) []).bind fun p => PMF.pure p.1 := by
      simp only [SymmetricCipher.ccaGame, halfBlockRepeatNonceAdv, hqm, hkeyGen,
        ProbOracleComp.eval_run_interpret_eq_runWith, ProbComp.eval_bind,
        BitString.eval_sampleList]
      rfl
    rw [hgame, PMF.bind_apply]
    calc ∑' k, (BitString.uniformList (F.keyLen n)) k * _
        = ∑' k, (BitString.uniformList (F.keyLen n)) k *
            (((1 - ((2 : ℝ≥0) ^ n)⁻¹ : ℝ≥0) ^ m : ℝ≥0) : ℝ≥0∞) := by
            refine tsum_congr fun k => ?_
            by_cases hk : k ∈ (BitString.uniformList (F.keyLen n)).support
            · rw [eval_repeatNonceAdv_false_key F hblock
                (BitString.length_of_mem_support_uniformList hk)]
            · rw [PMF.mem_support_iff, not_not] at hk
              simp only [hk, zero_mul]
      _ = (∑' k, (BitString.uniformList (F.keyLen n)) k) *
            (((1 - ((2 : ℝ≥0) ^ n)⁻¹ : ℝ≥0) ^ m : ℝ≥0) : ℝ≥0∞) := ENNReal.tsum_mul_right
      _ = (((1 - ((2 : ℝ≥0) ^ n)⁻¹ : ℝ≥0) ^ m : ℝ≥0) : ℝ≥0∞) := by
            rw [(BitString.uniformList (F.keyLen n)).tsum_coe, one_mul]

/-- **Exact `q n`-query nonce-collision CCA2 advantage against `halfBlockCipher`:** for every
block cipher `F`, `1 ≤ n`, and `1 ≤ q n`, `halfBlockRepeatNonceAdv q` distinguishes `bit = false`
from `bit = true` with exact advantage `1 - (1 - 2⁻ⁿ) ^ (q n - 1)`. -/
theorem advantage_ccaGame_halfBlockCipher_repeatNonceAdv
    (F : BlockCipher) (hblock : ∀ n, F.blockLen n = 2 * n) (q : ℕ → ℕ)
    {n : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ q n) :
    Game.advantage
        (ProbComp.eval ((F.halfBlockCipher hblock).ccaGame (halfBlockRepeatNonceAdv q) false n))
        (ProbComp.eval ((F.halfBlockCipher hblock).ccaGame (halfBlockRepeatNonceAdv q) true n)) =
      1 - (1 - ((2 : ℝ≥0) ^ n)⁻¹) ^ (q n - 1) := by
  let p0 : Game :=
    ProbComp.eval ((F.halfBlockCipher hblock).ccaGame (halfBlockRepeatNonceAdv q) false n)
  let p1 : Game :=
    ProbComp.eval ((F.halfBlockCipher hblock).ccaGame (halfBlockRepeatNonceAdv q) true n)
  have hp1_succ : p1.succProbability = 0 := by
    simp [p1, Game.succProbability,
      eval_ccaGame_halfBlockCipher_repeatNonceAdv_true F hblock q hn hq]
  have hp0_fail : p0.failProbability = (1 - ((2 : ℝ≥0) ^ n)⁻¹) ^ (q n - 1) := by
    rw [Game.failProbability,
      eval_ccaGame_halfBlockCipher_repeatNonceAdv_false F hblock q hq, ENNReal.toNNReal_coe]
  have hp0_succ : p0.succProbability = 1 - (1 - ((2 : ℝ≥0) ^ n)⁻¹) ^ (q n - 1) := by
    rw [← hp0_fail]
    exact eq_tsub_of_add_eq (Game.succProbability_add_failProbability p0)
  change Game.advantage p0 p1 = _
  rw [Game.advantage, hp0_succ, hp1_succ, NNReal.nndist_eq, tsub_zero, zero_tsub]
  exact max_eq_left zero_le

/-- At `q n = 2` (`1 ≤ n`), `halfBlockRepeatNonceAdv q` attains exact advantage `2⁻ⁿ`, proving
tightness of the leading `(Q.choose 2) * 2⁻ⁿ` term in
`halfBlockCipher_ideal_indistinguishableWithin`. -/
theorem halfBlockCipher_repeatNonce_twoQueries_eq
    (F : BlockCipher) (hblock : ∀ n, F.blockLen n = 2 * n) (q : ℕ → ℕ)
    {n : ℕ} (hn : 1 ≤ n) (hq : q n = 2) :
    Game.advantage
        (ProbComp.eval ((F.halfBlockCipher hblock).ccaGame (halfBlockRepeatNonceAdv q) false n))
        (ProbComp.eval ((F.halfBlockCipher hblock).ccaGame (halfBlockRepeatNonceAdv q) true n)) =
      ((2 : ℝ≥0) ^ n)⁻¹ := by
  rw [advantage_ccaGame_halfBlockCipher_repeatNonceAdv F hblock q hn (by omega), hq]
  have hle : ((2 : ℝ≥0) ^ n)⁻¹ ≤ 1 := by
    rw [inv_le_one₀ (by positivity)]
    exact_mod_cast Nat.one_le_pow n 2 (by decide)
  simp [tsub_tsub_cancel_of_le hle]

/-- **Unconditional `q`-query CCA2 lower bound against `halfBlockCipher`:** no `Within`-security
bound `ε` strictly below `1 - (1 - 2⁻ⁿ) ^ (q n - 1)` holds when `halfBlockRepeatNonceAdv q` is
admissible. -/
theorem not_halfBlockCipher_cca_indistinguishableWithin
    (F : BlockCipher) (hblock : ∀ n, F.blockLen n = 2 * n)
    {Resource : Type*} (q : ℕ → ℕ)
    (Within : ℕ → Resource → CCAAdversary → Prop) (ε : ℕ → Resource → ℝ≥0)
    (n : ℕ) (r : Resource) (hn : 1 ≤ n) (hq : 1 ≤ q n)
    (hw : Within n r (halfBlockRepeatNonceAdv q))
    (hlt : ε n r < 1 - (1 - ((2 : ℝ≥0) ^ n)⁻¹) ^ (q n - 1)) :
    ¬ Game.IndistinguishableWithin
      (fun adv m => ProbComp.eval ((F.halfBlockCipher hblock).ccaGame adv false m))
      (fun adv m => ProbComp.eval ((F.halfBlockCipher hblock).ccaGame adv true m))
      Within ε := by
  intro hind
  have hle := hind n r (halfBlockRepeatNonceAdv q) hw
  rw [advantage_ccaGame_halfBlockCipher_repeatNonceAdv F hblock q hn hq] at hle
  exact not_lt_of_ge hle hlt

/-- **Unconditional oracle-PPT and query-bounded CCA2 lower bound against `halfBlockCipher`:** for
every polynomial-time query schedule `q` (`1 ≤ q n`), `halfBlockRepeatNonceAdv q` breaks any
`(Game.WithinQueries ∧ IsOraclePPT encBool)` bound strictly below `1 - (1 - 2⁻ⁿ) ^ (q n - 1)`. -/
theorem not_halfBlockCipher_cca_indistinguishableWithin_pptQueries
    (F : BlockCipher) (hblock : ∀ n, F.blockLen n = 2 * n)
    {q : ℕ → ℕ} (hqPoly : ComputableInPolyTime q encUnary encUnary)
    (ε : ℕ → ℕ → ℝ≥0) (n : ℕ) (hn : 1 ≤ n) (hq : 1 ≤ q n)
    (hlt : ε n (q n) < 1 - (1 - ((2 : ℝ≥0) ^ n)⁻¹) ^ (q n - 1)) :
    ¬ Game.IndistinguishableWithin
      (fun adv m => ProbComp.eval ((F.halfBlockCipher hblock).ccaGame adv false m))
      (fun adv m => ProbComp.eval ((F.halfBlockCipher hblock).ccaGame adv true m))
      (fun n Q adv => Game.WithinQueries n Q adv ∧ IsOraclePPT encBool adv) ε :=
  not_halfBlockCipher_cca_indistinguishableWithin F hblock q _ ε n (q n) hn hq
    ⟨isQueryBounded_halfBlockRepeatNonceAdv q n [], isOraclePPT_halfBlockRepeatNonceAdv hqPoly⟩ hlt

end RepeatNonceAttack

end Cslib.Crypto
