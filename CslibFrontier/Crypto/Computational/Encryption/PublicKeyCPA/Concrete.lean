/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Oracle.Time
public import CslibFrontier.Crypto.Computational.Encryption.PublicKeyCPA
public import CslibFrontier.Foundations.Data.BitString.ListParity
public import CslibFrontier.Languages.Probabilistic.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NativeCompiler
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.PrefixLocality
import CslibFrontier.Crypto.Computational.Encryption.Deterministic
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Foundations.Data.BitString.Flip
import CslibFrontier.Foundations.Data.List.TakeQuantifiers
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Concrete Deterministic CPA-Oracle Attacks and Sublinear-Step Separation

Complements `CslibFrontier/Crypto/Computational/Encryption/PublicKeyCPA.lean` with:

1. **`1`-query deterministic CPA-oracle breaks ([BonehShoup2023], Section 11.3.1, pp. 438–439):**
   `detCPAOracleAdversary m₀ m₁` makes `0` queries in `choose` and `1` encryption-oracle query in
   `guess` (truncating the reply via `List.take (ct.length + 1)` so `guess` remains uniform
   strict oracle-PPT even without an efficiency assumption on `encrypt`). By bridging
   `cpaOracleGameOn` to `PKE.detAdversary`
   (`CslibFrontier/Crypto/Computational/Encryption/Deterministic.lean`),
   it achieves exact advantage `1` whenever `m₀ n` encrypts deterministically and its ciphertext
   support is disjoint from `m₁ n`'s under supported keys, refuting `WordINDCPAOracleOn` without
   requiring `encrypt` to be `IsPPTOn` or `PKE.Correct`.
2. **Sublinear-step eavesdropper vs. `1`-query oracle separation (`parityMask`, `#4088`, `#5285`,
   original library construction):** defines the `1`-bit-correct scheme
   `(parityMaskKeyGen, parityMaskEncrypt, parityMaskDecrypt)` masking `msg.headD false` with the
   parity of a uniform `(n + 1)`-bit public key `pk` (correct on `1`-bit messages `[b]`, not on
   arbitrary `List Bool` plaintexts).
   - Because `encProd encUnary encBits (n, pk)` has encoded length `3 * n + 2`, any eavesdropping
     `WordAdversary` whose `choose` stage halts in at most `3 * n + 1` steps on every
     `(n + 1)`-bit `pk` cannot inspect the last bit of `pk` and obtains exact `gameOn` advantage
     `0` against every `pk`-independent admissibility predicate `valid`
     (`advantage_gameOn_parityMask_eq_zero_of_steps_le`), regardless of how `guess` behaves.
     Because `|encChoiceOut encBits c| ≥ 3`, `ComputesInTimeOn.length_le` makes this bound vacuous
     at `n = 0` (`3 > 1`).
   - Conversely, for `n ≥ 3` (`10 ≤ 3 * n + 1`), `detCPAOracleAdversary (fun _ => [false])
     (fun _ => [true])` runs `choose` in constant `10` steps (`0` queries) and makes `1` oracle
     query in `guess`, achieving equal-length `cpaOracleGameOn` advantage `1` at every `n` and
     refuting `WordINDCPAOracle`. This is an input-reading step separation: no `(3 * n + 2)`-step
     eavesdropper upper bound is proved, and `detCPAOracleAdversary.guess` is certified
     `IsOraclePPTOn` rather than bounded by `3 * n + 1` steps.

## Main definitions

* `Cslib.Crypto.Encryption.detCPAOracleAdversary`: `1`-query universal word CPA-oracle attacker
  against deterministic encryption.
* `Cslib.Crypto.Encryption.parityMaskKeyGen`, `Cslib.Crypto.Encryption.parityMaskEncrypt`,
  `Cslib.Crypto.Encryption.parityMaskDecrypt`: original `1`-bit-correct PKE scheme separating
  `≤ (3 * n + 1)`-step `choose` eavesdroppers (`= 0`) from `10`-step `choose`, `1`-query
  CPA-oracle attackers (`= 1`).

## Main results

* `Cslib.Crypto.Encryption.isQueryBounded_detCPAOracleAdversary`,
  `Cslib.Crypto.Encryption.isPPT_detCPAOracleAdversary`: query-count (`0` / `1`) and uniform strict
  oracle-PPT certificates for `detCPAOracleAdversary`.
* `Cslib.Crypto.Encryption.advantage_cpaOracleGameOn_detCPAOracleAdversary`,
  `Cslib.Crypto.Encryption.not_wordINDCPAOracleOn_of_deterministic`: exact advantage-`1` attack and
  asymptotic `WordINDCPAOracleOn` refutation without an `encrypt` efficiency premise.
* `Cslib.Crypto.Encryption.parityMask_correct`,
  `Cslib.Crypto.Encryption.isPPTOn_parityMaskKeyGen`,
  `Cslib.Crypto.Encryption.isPPTOn_parityMaskEncrypt`: `1`-bit correctness and uniform strict-PPT
  certificates for `parityMask`.
* `Cslib.Crypto.Encryption.advantage_gameOn_parityMask_eq_zero_of_steps_le`,
  `Cslib.Crypto.Encryption.computesOracleInTimeOn_detCPAOracle_choose`,
  `Cslib.Crypto.Encryption.advantage_cpaOracleGameOn_parityMask_detCPAOracleAdversary`,
  `Cslib.Crypto.Encryption.not_wordINDCPAOracle_parityMask`: sublinear-step eavesdropper `= 0`
  bound, `10`-step `choose` realization, equal-length `cpaOracleGameOn` advantage `1`, and
  asymptotic `WordINDCPAOracle` refutation.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 11.3.1 (pp. 438–439) for the deterministic-PKE impossibility attack (`parityMask` and the
  `≤ (3 * n + 1)`-step separation are original library infrastructure).
-/

public section

namespace Cslib.Crypto.Encryption

open Probability Turing.MultiTapeTM Turing.MultiTapePTM
open scoped NNReal

/-! ### 1. `1`-Query Deterministic Word CPA-Oracle Break -/

/-- Universal `1`-query word-level deterministic-PKE oracle attacker: `choose` outputs
`(m₀ n, m₁ n, [])` with `0` queries, and `guess` queries `m₀ n` (`1` query), truncating the
oracle reply to `ct.length + 1` bits, and returns `ct != c₀`
([BonehShoup2023], Section 11.3.1, pp. 438–439). -/
def detCPAOracleAdversary (m₀ m₁ : ℕ → List Bool) : WordCPAAdversary where
  choose n _ := pure { msg₀ := m₀ n, msg₁ := m₁ n, state := [] }
  guess n _ ct := do
    let c₀ ← List.take (ct.length + 1) <$>
      ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), m₀ n)
    return ct != c₀

/-- `detCPAOracleAdversary` uses `0` queries in `choose` and `1` query in `guess`. -/
theorem isQueryBounded_detCPAOracleAdversary (m₀ m₁ : ℕ → List Bool) (n : ℕ)
    (pk st ct : List Bool) :
    ((detCPAOracleAdversary m₀ m₁).choose n pk).IsQueryBounded 0 ∧
      ((detCPAOracleAdversary m₀ m₁).guess n st ct).IsQueryBounded 1 :=
  ⟨OracleComp.IsCostBounded.pure _ 0,
    ((OracleComp.isCostBounded_map_iff _ _ _).mpr
      (ProbOracleComp.IsQueryBounded.query _)).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0⟩

/-- `detCPAOracleAdversary m₀ m₁` is uniform strict oracle PPT whenever `m₀` and `m₁` are
computable in polynomial time from the unary security parameter. -/
theorem isPPT_detCPAOracleAdversary {m₀ m₁ : ℕ → List Bool}
    (hm₀ : ComputableInPolyTime m₀ encUnary encBits)
    (hm₁ : ComputableInPolyTime m₁ encUnary encBits) :
    (detCPAOracleAdversary m₀ m₁).IsPPT where
  choose := by
    have hc : IsPPTOn (encProd encUnary encBits) (encChoiceOut encBits)
        (fun p : ℕ × List Bool =>
          (pure ⟨⟨m₀ p.1, m₁ p.1⟩, []⟩ : ProbComp (ChoiceOut (List Bool)))) := by
      realize_ppt
    exact hc.isOraclePPTOn
  guess := by
    change IsOraclePPTOn encGuessInput encBool
      (fun p : ℕ × List Bool × List Bool => (detCPAOracleAdversary m₀ m₁).guess p.1 p.2.1 p.2.2)
    realize_ppt [detCPAOracleAdversary, encGuessInput]

private theorem eval_cpaOracleGameOn_detCPAOracleAdversary_eq_cpaExperiment
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (m₀ m₁ : ℕ → List Bool) (bit : Bool) (n : ℕ) :
    ProbComp.eval
        (cpaOracleGameOn valid keyGen encrypt (detCPAOracleAdversary m₀ m₁) bit n) =
      ProbComp.eval ((PKE.mk (keyGen n) (encrypt n) (fun _ _ => none)).cpaExperiment
        (valid n)
        ((PKE.mk (keyGen n) (encrypt n) (fun _ _ => none)).detAdversary (m₀ n) (m₁ n)) bit) := by
  have hbeq (ct c₀ : List Bool) : (ct != List.take (ct.length + 1) c₀) = (ct != c₀) := by
    have hswap : (ct == List.take (ct.length + 1) c₀) = (List.take (ct.length + 1) c₀ == ct) :=
      Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq]; exact eq_comm)
    rw [bne, bne, hswap, List.take_length_succ_beq]
    by_cases h : c₀ = ct <;> simp [h, Ne.symm]
  cases bit <;>
    simp only [cpaOracleGameOn, detCPAOracleAdversary, PKE.cpaExperiment, lrExperiment,
      PKE.detAdversary, runWithEncryption_eq_run, ProbOracleComp.simulate_pure,
      ProbOracleComp.run_pure, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
      ProbOracleComp.run_bind, ProbOracleComp.run_query, ProbComp.eval_bind,
      MessagePair.select_false, MessagePair.select_true, Bool.false_eq_true, ↓reduceIte,
      hbeq, map_eq_pure_bind, bind_assoc, pure_bind]

/-- `detCPAOracleAdversary m₀ m₁` achieves `cpaOracleGameOn` advantage `1` at `n` with `1`
oracle query when `(m₀ n, m₁ n)` is admissible, `encrypt n keys.1 (m₀ n)` is deterministic on
supported key pairs, and the ciphertext supports of `m₀ n` and `m₁ n` are disjoint. -/
theorem advantage_cpaOracleGameOn_detCPAOracleAdversary
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (m₀ m₁ : ℕ → List Bool) (n : ℕ)
    (hvalid : ∀ keys ∈ (ProbComp.eval (keyGen n)).support, valid n keys.1 (m₀ n) (m₁ n) = true)
    (hdet : ∀ keys ∈ (ProbComp.eval (keyGen n)).support,
      ∃ c, ProbComp.eval (encrypt n keys.1 (m₀ n)) = PMF.pure c)
    (hne : ∀ keys ∈ (ProbComp.eval (keyGen n)).support,
      ∀ c₁ ∈ (ProbComp.eval (encrypt n keys.1 (m₁ n))).support,
        c₁ ∉ (ProbComp.eval (encrypt n keys.1 (m₀ n))).support) :
    Game.advantage
        (ProbComp.eval
          (cpaOracleGameOn valid keyGen encrypt (detCPAOracleAdversary m₀ m₁) false n))
        (ProbComp.eval
          (cpaOracleGameOn valid keyGen encrypt (detCPAOracleAdversary m₀ m₁) true n)) = 1 := by
  rw [Game.advantage,
    eval_cpaOracleGameOn_detCPAOracleAdversary_eq_cpaExperiment valid keyGen encrypt m₀ m₁ false n,
    eval_cpaOracleGameOn_detCPAOracleAdversary_eq_cpaExperiment valid keyGen encrypt m₀ m₁ true n]
  exact PKE.advantage_cpaExperiment_detAdversary _ (valid n) hvalid hdet hne

/-- No scheme whose `m₀ n` encryption is eventually deterministic with admissible `(m₀ n, m₁ n)` and
disjoint `(m₀ n, m₁ n)` ciphertext supports can satisfy `WordINDCPAOracleOn` (even without an
`IsPPTOn` efficiency certificate for `encrypt`). -/
theorem not_wordINDCPAOracleOn_of_deterministic
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool))
    {m₀ m₁ : ℕ → List Bool} (n₀ : ℕ)
    (hm₀ : ComputableInPolyTime m₀ encUnary encBits)
    (hm₁ : ComputableInPolyTime m₁ encUnary encBits)
    (hvalid : ∀ n, n₀ ≤ n →
      ∀ keys ∈ (ProbComp.eval (keyGen n)).support, valid n keys.1 (m₀ n) (m₁ n) = true)
    (hdet : ∀ n, n₀ ≤ n → ∀ keys ∈ (ProbComp.eval (keyGen n)).support,
      ∃ c, ProbComp.eval (encrypt n keys.1 (m₀ n)) = PMF.pure c)
    (hne : ∀ n, n₀ ≤ n → ∀ keys ∈ (ProbComp.eval (keyGen n)).support,
      ∀ c₁ ∈ (ProbComp.eval (encrypt n keys.1 (m₁ n))).support,
        c₁ ∉ (ProbComp.eval (encrypt n keys.1 (m₀ n))).support) :
    ¬ WordINDCPAOracleOn valid keyGen encrypt := by
  intro hsec
  have hneg := hsec (detCPAOracleAdversary m₀ m₁) (isPPT_detCPAOracleAdversary hm₀ hm₁)
  have hev : ∀ᶠ n in Filter.atTop, (1 : ℝ≥0) ≤ Game.advantage
      (ProbComp.eval
        (cpaOracleGameOn valid keyGen encrypt (detCPAOracleAdversary m₀ m₁) false n))
      (ProbComp.eval
        (cpaOracleGameOn valid keyGen encrypt (detCPAOracleAdversary m₀ m₁) true n)) :=
    Filter.eventually_atTop.mpr ⟨n₀, fun n hn =>
      le_of_eq (advantage_cpaOracleGameOn_detCPAOracleAdversary valid keyGen encrypt m₀ m₁ n
        (hvalid n hn) (hdet n hn) (hne n hn)).symm⟩
  exact not_negligible_const (c := 1) one_ne_zero (negligible_of_eventually_le hneg hev)

/-! ### 2. Sublinear-Step Eavesdropper vs. `1`-Query Oracle Separation (`parityMask`) -/

/-- Original key generator sampling a uniform `(n + 1)`-bit public key (copied to the secret
key). -/
@[expose] noncomputable def parityMaskKeyGen (n : ℕ) : ProbComp (List Bool × List Bool) := do
  let pk ← BitString.sampleList (n + 1)
  return (pk, pk)

/-- Original `1`-bit-message word encryption emitting the single-bit masked ciphertext
`[msg.headD false ^^ BitString.wordParity pk]`. -/
@[expose] def parityMaskEncrypt (_ : ℕ) (pk msg : List Bool) : ProbComp (List Bool) :=
  pure [msg.headD false ^^ BitString.wordParity pk]

/-- Decryption matching `parityMaskEncrypt` on `1`-bit messages `[b]`. -/
@[expose] def parityMaskDecrypt (_ : ℕ) (sk ct : List Bool) : Option (List Bool) :=
  if ct.length == 1 then some [ct.headD false ^^ BitString.wordParity sk] else none

/-- `parityMask` decrypts every ciphertext produced on any `1`-bit plaintext `[b]` under every
supported key pair. -/
theorem parityMask_correct (n : ℕ) (keys : List Bool × List Bool)
    (hkeys : keys ∈ (ProbComp.eval (parityMaskKeyGen n)).support) (b : Bool)
    (ct : List Bool) (hct : ct ∈ (ProbComp.eval (parityMaskEncrypt n keys.1 [b])).support) :
    parityMaskDecrypt n keys.2 ct = some [b] := by
  dsimp only [parityMaskKeyGen] at hkeys
  supp_cases hkeys
  dsimp only [parityMaskEncrypt] at hct
  supp_cases hct
  simp [parityMaskDecrypt]

/-- `parityMaskKeyGen` is uniform strict PPT. -/
theorem isPPTOn_parityMaskKeyGen :
    IsPPTOn encUnary (encProd encBits encBits) parityMaskKeyGen := by
  unfold parityMaskKeyGen
  realize_ppt

/-- `parityMaskEncrypt` is uniform strict PPT on `encEncryptInput`. -/
theorem isPPTOn_parityMaskEncrypt :
    IsPPTOn encEncryptInput encBits (fun p => parityMaskEncrypt p.1 p.2.1 p.2.2) := by
  have hpar : ComputableInPolyTime (fun pk : List Bool => BitString.wordParity pk) encBits
      encBool := by
    simpa only [BitString.wordParity, List.foldr_eq_foldl] using
      ComputableInPolyTime.bitsFoldlWithInput Bool.xor
        (ComputableInPolyTime.id' (encIn := encBits)) (ComputableInPolyTime.const false)
  realize_ppt [parityMaskEncrypt]

private theorem parityMask_encrypt_det (n : ℕ) (keys : List Bool × List Bool) :
    ∃ c, ProbComp.eval (parityMaskEncrypt n keys.1 [false]) = PMF.pure c :=
  ⟨[false ^^ BitString.wordParity keys.1], by simp [parityMaskEncrypt]⟩

private theorem parityMask_encrypt_disjoint (n : ℕ) (keys : List Bool × List Bool) :
    ∀ c₁ ∈ (ProbComp.eval (parityMaskEncrypt n keys.1 [true])).support,
      c₁ ∉ (ProbComp.eval (parityMaskEncrypt n keys.1 [false])).support := by
  intro c₁ hc₁ hc₀
  simp only [parityMaskEncrypt, List.headD_cons, ProbComp.eval_pure,
    PMF.mem_support_pure_iff] at hc₁ hc₀
  subst hc₁
  cases BitString.wordParity keys.1 <;> simp at hc₀

private theorem choose_parityMask_flipOn_eq
    (A : WordAdversary) {t : ℕ × List Bool → ℕ} (n : ℕ)
    (hcomp : ComputesInTimeOn (encProd encUnary encBits) (encChoiceOut encBits) t
      (fun p => A.choose p.1 p.2))
    (hle : ∀ pk : List Bool, pk.length = n + 1 → t (n, pk) ≤ 3 * n + 1)
    (r : BitString (n + 1)) :
    ProbComp.eval (A.choose n (List.ofFn r)) =
      ProbComp.eval (A.choose n (List.ofFn (BitString.flipOn {Fin.last n} r))) := by
  obtain ⟨k, State, hfin, machine, hm⟩ := hcomp
  let _ := hfin
  let pk := List.ofFn r
  let pk' := List.ofFn (BitString.flipOn {Fin.last n} r)
  have htake_pk : pk'.take n = pk.take n := by
    refine List.ext_getElem (by simp [pk, pk']) fun i hi _ => ?_
    simp only [pk', List.length_take, List.length_ofFn, min_eq_left (Nat.le_succ n)] at hi
    rw [List.getElem_take, List.getElem_take, List.getElem_ofFn, List.getElem_ofFn]
    exact BitString.flipOn_singleton_of_ne
      (fun h => by have := congrArg Fin.val h; simp at this; omega) r
  have htake_in :
      (encProd encUnary encBits (n, pk)).take (3 * n + 1) =
        (encProd encUnary encBits (n, pk')).take (3 * n + 1) := by
    have hdu : (delimit (encUnary n)).length = 2 * n + 1 := by enc_len
    simp only [encProd_apply, encBits_apply, List.take_append, hdu,
      show 3 * n + 1 - (2 * n + 1) = n by omega, htake_pk]
  have hpad (x : List Bool) (hx : x.length = n + 1) :
      ProbComp.eval (machine.runClosed (3 * n + 1) (encProd encUnary encBits (n, x))) =
        ProbComp.eval (machine.runClosed (t (n, x)) (encProd encUnary encBits (n, x))) :=
    machine.eval_runClosed_eq_of_halted _ (hle x hx) (hm (n, x)).2
  have hclosed :
      ProbComp.eval (machine.runClosed (3 * n + 1) (encProd encUnary encBits (n, pk))) =
        ProbComp.eval (machine.runClosed (3 * n + 1) (encProd encUnary encBits (n, pk'))) := by
    rw [← machine.runClosed_take (3 * n + 1) (encProd encUnary encBits (n, pk)),
      ← machine.runClosed_take (3 * n + 1) (encProd encUnary encBits (n, pk')), htake_in]
  refine Probability.PMF.map_injective (EmbeddingLike.injective (encChoiceOut encBits)) ?_
  rw [(hm (n, pk)).1, (hm (n, pk')).1, ← hpad pk (by simp [pk]), ← hpad pk' (by simp [pk']),
    hclosed]

private noncomputable def parityMaskBody (valid : ℕ → List Bool → List Bool → Bool)
    (A : WordAdversary) (n : ℕ) (bit : Bool) (pk : List Bool) : Game :=
  (ProbComp.eval (A.choose n pk)).bind fun choice =>
    if valid n choice.msg₀ choice.msg₁ then
      (ProbComp.eval (parityMaskEncrypt n pk (if bit then choice.msg₁ else choice.msg₀))).bind
        fun ct => ProbComp.eval (A.guess n choice.state ct)
    else
      PMF.pure false

private theorem parityMaskBody_pair_eq (valid : ℕ → List Bool → List Bool → Bool)
    (A : WordAdversary) (n : ℕ)
    (hinv : ∀ r : BitString (n + 1),
      ProbComp.eval (A.choose n (List.ofFn r)) =
        ProbComp.eval (A.choose n (List.ofFn (BitString.flipOn {Fin.last n} r))))
    (r : BitString (n + 1)) (out : Bool) :
    parityMaskBody valid A n false (List.ofFn r) out +
        parityMaskBody valid A n false (List.ofFn (BitString.flipOn {Fin.last n} r)) out =
      parityMaskBody valid A n true (List.ofFn r) out +
        parityMaskBody valid A n true (List.ofFn (BitString.flipOn {Fin.last n} r)) out := by
  have hpar : BitString.wordParity (List.ofFn (BitString.flipOn {Fin.last n} r)) =
      !(BitString.wordParity (List.ofFn r)) := by
    rw [BitString.flipOn_singleton, BitString.wordParity_ofFn,
      Cslib.parityOn_update_not (Finset.mem_univ _), ← BitString.wordParity_ofFn]
  simp only [parityMaskBody, parityMaskEncrypt, ProbComp.eval_pure, PMF.pure_bind, ite_true,
    Bool.false_eq_true, ite_false, hpar]
  rw [← hinv r, PMF.bind_apply, PMF.bind_apply, PMF.bind_apply, PMF.bind_apply, ← tsum_add,
    ← tsum_add]
  refine tsum_congr fun choice => ?_
  rw [← mul_add, ← mul_add]
  refine congrArg (ProbComp.eval (A.choose n (List.ofFn r)) choice * ·) ?_
  by_cases hv : valid n choice.msg₀ choice.msg₁ = true
  · simp only [hv, ↓reduceIte]
    cases choice.msg₀.headD false <;> cases choice.msg₁.headD false <;>
      cases BitString.wordParity (List.ofFn r) <;>
      simp only [Bool.not_false, Bool.not_true, Bool.xor_false, Bool.xor_true]
    all_goals rw [add_comm]
  · simp [hv]

/-- Any eavesdropping `WordAdversary` whose `choose` runs in at most `3 * n + 1` steps on
`(n + 1)`-bit public keys (encoded length `(1ⁿ, pk)` is `3 * n + 2`) achieves exact `gameOn`
advantage `0` against `parityMaskEncrypt` under any `pk`-independent `valid`, regardless of how
`A.guess` behaves. Vacuous at `n = 0` (`3 > 1` by `ComputesInTimeOn.length_le`); non-vacuous for
`n ≥ 3`. -/
theorem advantage_gameOn_parityMask_eq_zero_of_steps_le
    (valid : ℕ → List Bool → List Bool → Bool) (A : WordAdversary) {t : ℕ × List Bool → ℕ}
    (n : ℕ)
    (hcomp : ComputesInTimeOn (encProd encUnary encBits) (encChoiceOut encBits) t
      (fun p => A.choose p.1 p.2))
    (hle : ∀ pk : List Bool, pk.length = n + 1 → t (n, pk) ≤ 3 * n + 1) :
    Game.advantage
        (ProbComp.eval (gameOn (fun n _ m₀ m₁ => valid n m₀ m₁)
          parityMaskKeyGen parityMaskEncrypt A false n))
        (ProbComp.eval (gameOn (fun n _ m₀ m₁ => valid n m₀ m₁)
          parityMaskKeyGen parityMaskEncrypt A true n)) = 0 := by
  have hinv := choose_parityMask_flipOn_eq A n hcomp hle
  have hgame (bit : Bool) :
      ProbComp.eval (gameOn (fun n _ m₀ m₁ => valid n m₀ m₁)
          parityMaskKeyGen parityMaskEncrypt A bit n) =
        (PMF.uniformOfFintype (BitString (n + 1))).bind
          fun r => parityMaskBody valid A n bit (List.ofFn r) := by
    simp only [gameOn, parityMaskKeyGen, parityMaskBody, BitString.eval_sampleList,
      BitString.uniformList, apply_ite ProbComp.eval, pmf_norm]
  have hflip (bit : Bool) :
      ProbComp.eval (gameOn (fun n _ m₀ m₁ => valid n m₀ m₁)
          parityMaskKeyGen parityMaskEncrypt A bit n) =
        (PMF.uniformOfFintype (BitString (n + 1))).bind
          fun r => parityMaskBody valid A n bit (List.ofFn (BitString.flipOn {Fin.last n} r)) := by
    rw [hgame bit]
    relabel_uniform (Equiv.mk (BitString.flipOn ({Fin.last n} : Finset (Fin (n + 1))))
      (BitString.flipOn {Fin.last n}) (BitString.flipOn_involutive _)
      (BitString.flipOn_involutive _))
  have heq :
      ProbComp.eval (gameOn (fun n _ m₀ m₁ => valid n m₀ m₁)
          parityMaskKeyGen parityMaskEncrypt A false n) =
        ProbComp.eval (gameOn (fun n _ m₀ m₁ => valid n m₀ m₁)
          parityMaskKeyGen parityMaskEncrypt A true n) := by
    ext out
    have hdouble (bit : Bool) :
        2 * ProbComp.eval (gameOn (fun n _ m₀ m₁ => valid n m₀ m₁)
            parityMaskKeyGen parityMaskEncrypt A bit n) out =
          ∑' r : BitString (n + 1), PMF.uniformOfFintype (BitString (n + 1)) r *
            (parityMaskBody valid A n bit (List.ofFn r) out +
              parityMaskBody valid A n bit (List.ofFn (BitString.flipOn {Fin.last n} r)) out) := by
      rw [two_mul]
      conv_lhs => arg 1; rw [hgame bit, PMF.bind_apply]
      conv_lhs => arg 2; rw [hflip bit, PMF.bind_apply]
      rw [← tsum_add]
      refine tsum_congr fun r => by rw [← mul_add]
    have hsum := (hdouble false).trans ((tsum_congr fun r => by
      rw [parityMaskBody_pair_eq valid A n hinv r out]).trans (hdouble true).symm)
    exact (ENNReal.mul_right_inj (by norm_num) (by norm_num)).mp hsum
  rw [heq]
  simp

/-- `detCPAOracleAdversary (fun _ => [false]) (fun _ => [true]).choose` halts in constant `10`
steps (independent of `n` and `pk`, satisfying `10 ≤ 3 * n + 1` for `n ≥ 3`) with `0` queries. -/
theorem computesOracleInTimeOn_detCPAOracle_choose :
    ComputesOracleInTimeOn (encProd encUnary encBits) (encChoiceOut encBits)
      (fun _ => 10)
      (fun p => (detCPAOracleAdversary (fun _ => [false]) (fun _ => [true])).choose p.1 p.2) := by
  let w : ChoiceOut (List Bool) := ⟨⟨[false], [true]⟩, []⟩
  have hw : (10 : ℕ) = (encChoiceOut encBits w).length + 1 := by decide
  rw [show (fun _ : ℕ × List Bool => (10 : ℕ)) = fun _ => (encChoiceOut encBits w).length + 1
    from funext fun _ => hw]
  exact (Internal.NativeCompiler.const (encProd encUnary encBits) (encChoiceOut encBits)
    w).computableInTimeAndSpace.computesOracleInTimeOn

/-- `detCPAOracleAdversary (fun _ => [false]) (fun _ => [true])` breaks `parityMaskEncrypt` in
equal-length `cpaOracleGameOn` with exact advantage `1` at every `n` (`10`-step `choose` and `1`
oracle query in `guess`). -/
theorem advantage_cpaOracleGameOn_parityMask_detCPAOracleAdversary (n : ℕ) :
    Game.advantage
        (ProbComp.eval (cpaOracleGameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length)
          parityMaskKeyGen parityMaskEncrypt
          (detCPAOracleAdversary (fun _ => [false]) (fun _ => [true])) false n))
        (ProbComp.eval (cpaOracleGameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length)
          parityMaskKeyGen parityMaskEncrypt
          (detCPAOracleAdversary (fun _ => [false]) (fun _ => [true])) true n)) = 1 :=
  advantage_cpaOracleGameOn_detCPAOracleAdversary (fun _ _ m₀ m₁ => m₀.length == m₁.length)
    parityMaskKeyGen parityMaskEncrypt (fun _ => [false]) (fun _ => [true]) n
    (fun _ _ => rfl) (fun keys _ => parityMask_encrypt_det n keys)
    fun keys _ => parityMask_encrypt_disjoint n keys

/-- Asymptotic refutation: `(parityMaskKeyGen, parityMaskEncrypt)` is not `WordINDCPAOracle`. -/
theorem not_wordINDCPAOracle_parityMask :
    ¬ WordINDCPAOracle parityMaskKeyGen parityMaskEncrypt :=
  not_wordINDCPAOracleOn_of_deterministic _ _ _ 0
    (ComputableInPolyTime.const [false]) (ComputableInPolyTime.const [true])
    (fun _ _ _ _ => rfl) (fun n _ keys _ => parityMask_encrypt_det n keys)
    fun n _ keys _ => parityMask_encrypt_disjoint n keys

end Cslib.Crypto.Encryption
