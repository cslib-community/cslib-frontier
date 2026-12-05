/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.KEMFromPKE.CCA
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PPT

/-!
# Concrete IND-CCA2 KEM reductions and malleable `1`-query attacks from `KEMFromPKE`

Builds resource-indexed `Game.IndistinguishableWithin` reductions, query-budget and strict-PPT
transfers, and a concrete `1`-query malleable decapsulation attack over
`CslibFrontier/Crypto/Computational/Encryption/KEMFromPKE/CCA.lean`:

1. **Concrete PKE-1CCA -> KEM-CCA reduction step (`kemCCA_indistinguishableWithin_of_reduction_le`,
   `kemCCA_indistinguishableWithin_of_queryBounded`):**
   Lifts `advantage_encryptKeyEncaps_cca_eq` to arbitrary resource classes `SourceWithin` /
   `TargetWithin` (`#5285`, `#11120`), preserving zero prechallenge queries
   (`kemToCCAAdversary_choose_isQueryBounded`) and caller postchallenge query bounds `Q`
   (`kemToCCAAdversary_isQueryBounded`).
2. **Joint strict-PPT and `(0, Q)`-query certificate (`kemToCCAAdversary_isPPT_with_queryBound`):**
   Combines `isPPT_kemToCCAAdversary` and `IsOraclePPT.exists_computable_queryBound` into an
   explicit computable `(0, Q)` query bound alongside `.IsPPT encBits`.
3. **`1`-query malleable decapsulation break (`kemMaulDistinguisher`,
   `not_kemCCA_indistinguishableWithin_of_malleable`):**
   Even when the underlying PKE is CPA-secure, any polytime malleability map `maul` satisfying
   `maul n ct ≠ ct`, `ctSpace n (maul n ct) = true`, and `decrypt n sk (maul n ct) = some k`
   yields a `1`-query strict `IsOraclePPT` distinguisher achieving real acceptance `1` and ideal
   acceptance at most `(2 : ℝ≥0)⁻¹ ^ keyLen n`, refuting `Game.IndistinguishableWithin` below
   `1 - (2 : ℝ≥0)⁻¹ ^ keyLen n` over any `Within` predicate admitting `kemMaulDistinguisher`.

## Scope

Fixed-scheme concrete reduction step helpers (`#5285`, `#11120`); challenge messages in the source
1CCA game use `WordINDCCA2` equal-length pairs while `kemToCCAAdversary` submits `keyLen n`-bit
keys.

## Main definitions

* `Cslib.Crypto.Encryption.kemCCAGameReal`, `Cslib.Crypto.Encryption.kemCCAGameIdeal`,
  `Cslib.Crypto.Encryption.cca2WordGame`: concrete `Game` wrappers.
* `Cslib.Crypto.Encryption.kemMaulDistinguisher`: explicit `1`-query malleable decapsulation
  distinguisher.

## Main results

* `Cslib.Crypto.Encryption.kemCCA_indistinguishableWithin_of_reduction_le`,
  `Cslib.Crypto.Encryption.kemToCCAAdversary_isQueryBounded`,
  `Cslib.Crypto.Encryption.kemCCA_indistinguishableWithin_of_queryBounded`: resource-indexed
  and query-bounded PKE-to-KEM CCA transfers.
* `Cslib.Crypto.Encryption.kemToCCAAdversary_isPPT_with_queryBound`: joint `IsPPT` and
  computable `(0, Q)` query-bound certificate.
* `Cslib.Crypto.Encryption.isQueryBounded_kemMaulDistinguisher`,
  `Cslib.Crypto.Encryption.isOraclePPT_kemMaulDistinguisher`,
  `Cslib.Crypto.Encryption.advantage_kemCCA_kemMaulDistinguisher_ge`,
  `Cslib.Crypto.Encryption.not_kemCCA_indistinguishableWithin_of_malleable`: concrete `1`-query
  strict-PPT KEM-CCA break under ciphertext malleability.
-/

@[expose] public section

namespace Cslib.Crypto.Encryption

open Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

section KEMFromPKEConcrete

/-- Real KEM-CCA experiment wrapped as a `Game`-valued map on `OracleDistinguisher`. -/
noncomputable def kemCCAGameReal (ctSpace : ℕ → List Bool → Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (decaps : ℕ → List Bool → List Bool → Option (List Bool))
    (distinguisher : OracleDistinguisher) (n : ℕ) : Game :=
  ProbComp.eval (kemCCARealGame ctSpace keyGen encaps decaps distinguisher n)

/-- Ideal KEM-CCA experiment wrapped as a `Game`-valued map on `OracleDistinguisher`. -/
noncomputable def kemCCAGameIdeal (ctSpace : ℕ → List Bool → Bool) (keyLen : ℕ → ℕ)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (decaps : ℕ → List Bool → List Bool → Option (List Bool))
    (distinguisher : OracleDistinguisher) (n : ℕ) : Game :=
  ProbComp.eval (kemCCAIdealGame ctSpace keyLen keyGen encaps decaps distinguisher n)

/-- Equal-length word 1CCA PKE experiment restricted to `ctSpace`. -/
noncomputable def cca2WordGame (ctSpace : ℕ → List Bool → Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (decrypt : ℕ → List Bool → List Bool → Option (List Bool))
    (b : Bool) (A : CCA2AdversaryOf (List Bool)) (n : ℕ) : Game :=
  ProbComp.eval (cca2GameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length) encBits keyGen encrypt
    (fun n sk ct => if ctSpace n ct then decrypt n sk ct else none) A b n)

/-- Conditional concrete reduction step helper (`#5285`, `#11120`): `(SourceWithin, ε)` 1CCA
security of `(keyGen, encrypt, decrypt)` restricted to `ctSpace` implies `(TargetWithin, ε ∘
mapRes)` KEM-CCA security of `encryptKeyEncaps keyLen encrypt`. -/
theorem kemCCA_indistinguishableWithin_of_reduction_le {SourceResource TargetResource : Type*}
    (ctSpace : ℕ → List Bool → Bool) (keyLen : ℕ → ℕ)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (decrypt : ℕ → List Bool → List Bool → Option (List Bool))
    (SourceWithin : ℕ → SourceResource → CCA2AdversaryOf (List Bool) → Prop)
    (TargetWithin : ℕ → TargetResource → OracleDistinguisher → Prop)
    (mapRes : ℕ → TargetResource → SourceResource) (ε : ℕ → SourceResource → ℝ≥0)
    (hsource : Game.IndistinguishableWithin
      (cca2WordGame ctSpace keyGen encrypt decrypt false)
      (cca2WordGame ctSpace keyGen encrypt decrypt true) SourceWithin ε)
    (hwithin : ∀ n r D, TargetWithin n r D →
      SourceWithin n (mapRes n r) (kemToCCAAdversary keyLen D)) :
    Game.IndistinguishableWithin
      (kemCCAGameReal ctSpace keyGen (encryptKeyEncaps keyLen encrypt) decrypt)
      (kemCCAGameIdeal ctSpace keyLen keyGen (encryptKeyEncaps keyLen encrypt) decrypt)
      TargetWithin (fun n r => ε n (mapRes n r)) := by
  intro n r D hw
  have heq := advantage_encryptKeyEncaps_cca_eq ctSpace keyLen keyGen encrypt decrypt D n
  dsimp only [kemCCAGameReal, kemCCAGameIdeal]
  rw [heq]
  exact hsource n (mapRes n r) (kemToCCAAdversary keyLen D) (hwithin n r D hw)

/-- Query-budget preservation: if `distinguisher n` makes at most `Q n` decapsulation queries on
every input, then `kemToCCAAdversary keyLen distinguisher` has `(0, Q)` query bounds. -/
theorem kemToCCAAdversary_isQueryBounded (keyLen : ℕ → ℕ) (Q : ℕ → ℕ)
    (distinguisher : OracleDistinguisher)
    (hQ : ∀ n aux, (distinguisher n aux).IsQueryBounded (Q n)) :
    (kemToCCAAdversary keyLen distinguisher).IsQueryBounded (fun _ => 0) Q := by
  refine ⟨fun n pk => kemToCCAAdversary_choose_isQueryBounded keyLen distinguisher n pk, ?_⟩
  intro n state ct
  exact hQ n _

/-- Query-bounded concrete KEM-CCA transfer (`#5285`, `#11120`): `(0, Q)`-query 1CCA security
of PKE restricted to `ctSpace` implies `Q`-query KEM-CCA security of `encryptKeyEncaps`. -/
theorem kemCCA_indistinguishableWithin_of_queryBounded
    (ctSpace : ℕ → List Bool → Bool) (keyLen : ℕ → ℕ)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (decrypt : ℕ → List Bool → List Bool → Option (List Bool))
    (ε : ℕ → ℕ → ℝ≥0)
    (hsource : Game.IndistinguishableWithin
      (cca2WordGame ctSpace keyGen encrypt decrypt false)
      (cca2WordGame ctSpace keyGen encrypt decrypt true)
      (fun n q A => (∀ pk, (A.choose n pk).IsQueryBounded 0) ∧
        ∀ st ct, (A.guess n st ct).IsQueryBounded q)
      ε) :
    Game.IndistinguishableWithin
      (kemCCAGameReal ctSpace keyGen (encryptKeyEncaps keyLen encrypt) decrypt)
      (kemCCAGameIdeal ctSpace keyLen keyGen (encryptKeyEncaps keyLen encrypt) decrypt)
      (fun n q D => ∀ aux, (D n aux).IsQueryBounded q) ε :=
  kemCCA_indistinguishableWithin_of_reduction_le ctSpace keyLen keyGen encrypt decrypt
    _ _ (fun _ q => q) ε hsource fun n _ D hD =>
    ⟨fun pk => kemToCCAAdversary_choose_isQueryBounded keyLen D n pk, fun _ _ => hD _⟩

/-- Joint strict-PPT and explicit `(0, Q)` query-bound certificate for `kemToCCAAdversary`. -/
theorem kemToCCAAdversary_isPPT_with_queryBound {keyLen : ℕ → ℕ}
    {distinguisher : OracleDistinguisher}
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    (hdist : IsOraclePPT encBool distinguisher) :
    (kemToCCAAdversary keyLen distinguisher).IsPPT encBits ∧
      ∃ Q : ℕ → ℕ, ComputableInPolyTime Q encUnary encUnary ∧ PolynomiallyBounded Q ∧
        (∀ n pk, ((kemToCCAAdversary keyLen distinguisher).choose n pk).IsQueryBounded 0) ∧
        ∀ n state ct, ((kemToCCAAdversary keyLen distinguisher).guess n state ct).IsQueryBounded
          (Q (n + state.length + ct.length)) := by
  have hppt := isPPT_kemToCCAAdversary hkeyLen hdist
  obtain ⟨c, d, hq⟩ := hdist.query_bounds
  let Q : ℕ → ℕ := fun m => c * (2 * m + 6) ^ d
  have hQcomp : ComputableInPolyTime Q encUnary encUnary := by unfold Q; polytime
  have hQpoly : PolynomiallyBounded Q :=
    (PolynomiallyBounded.const c).mul
      (((PolynomiallyBounded.const 2).mul PolynomiallyBounded.id).add (.const 6) |>.pow d)
  refine ⟨hppt, Q, hQcomp, hQpoly,
    fun n pk => kemToCCAAdversary_choose_isQueryBounded keyLen distinguisher n pk, ?_⟩
  intro n state ct
  have hlen_in : (encProd encBits (encProd encBits encBits)
      (undelimit state, (dropDelimited state, ct))).length ≤ 2 * state.length + ct.length + 4 := by
    have hs := Turing.MultiTapeTM.length_undelimit_add_dropDelimited_le state
    simp only [length_encProd, encBits, Function.Embedding.refl_apply]
    omega
  have hlen_arg : n + (encProd encBits (encProd encBits encBits)
      (undelimit state, (dropDelimited state, ct))).length + 2 ≤
      2 * (n + state.length + ct.length) + 6 := by
    omega
  refine (hq n (encProd encBits (encProd encBits encBits)
    (undelimit state, (dropDelimited state, ct)))).1.mono ?_
  dsimp only [Q]
  exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left hlen_arg d)

/-- Explicit `1`-query malleable decapsulation distinguisher: decodes `(pk, (k, ct))`, queries
`maul n ct` once (reading `k.length + 2` reply bits to decide equality with
`encSilentOption encBits (some k)`), and returns the match bit. -/
def kemMaulDistinguisher (maul : ℕ → List Bool → List Bool) : OracleDistinguisher :=
  fun n input => do
    let rest := dropDelimited input
    let k := undelimit rest
    let ct := dropDelimited rest
    let reply ← List.take (k.length + 2) <$> ProbOracleComp.query ((), maul n ct)
    return decide (reply == encSilentOption encBits (some k))

/-- `kemMaulDistinguisher maul` makes at most `1` oracle query on every input. -/
theorem isQueryBounded_kemMaulDistinguisher (maul : ℕ → List Bool → List Bool) (n : ℕ)
    (aux : List Bool) :
    (kemMaulDistinguisher maul n aux).IsQueryBounded 1 := by
  unfold kemMaulDistinguisher
  refine (OracleComp.IsCostBounded.bind
    ((OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query ((), _)))
    fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega)

/-- Uniform strict-PPT certificate for `kemMaulDistinguisher maul` when `maul` is in polytime. -/
theorem isOraclePPT_kemMaulDistinguisher {maul : ℕ → List Bool → List Bool}
    (hmaul : ComputableInPolyTime (fun p : ℕ × List Bool => maul p.1 p.2)
      (encProd encUnary encBits) encBits) :
    IsOraclePPT encBool (kemMaulDistinguisher maul) := by
  unfold kemMaulDistinguisher encSilentOption
  ppt

private theorem eval_kemCCAContinuation_kemMaul
    (ctSpace : ℕ → List Bool → Bool) (decrypt : ℕ → List Bool → List Bool → Option (List Bool))
    (maul : ℕ → List Bool → List Bool) (n : ℕ) (sk pk k kShown ct : List Bool)
    (hne : maul n ct ≠ ct) (hsp : ctSpace n (maul n ct) = true)
    (hdec : decrypt n sk (maul n ct) = some k) :
    ProbComp.eval (kemCCAContinuation ctSpace decrypt (kemMaulDistinguisher maul) n sk pk kShown
      ct) = PMF.pure (decide (k = kShown)) := by
  dsimp only [kemCCAContinuation, kemMaulDistinguisher]
  simp only [pmf_norm, ProbOracleComp.eval_run_interpret_eq_runWith,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure, undelimit_delimit_append, dropDelimited_delimit_append,
    encProd_apply, encBits_apply, cca2Phase2Oracle, beq_iff_eq, hne, ↓reduceIte, hsp, hdec,
    encSilentOption_some, Prod.map_apply, id_eq, List.take_succ_cons, List.cons.injEq,
    true_and]
  have htake : List.take (kShown.length + 1) k = kShown ↔ k = kShown := by
    refine ⟨fun h => ?_, fun h => by subst h; exact List.take_of_length_le (Nat.le_succ _)⟩
    have hlen : k.length ≤ kShown.length := by
      have hl := congrArg List.length h
      simp only [List.length_take] at hl
      omega
    rwa [List.take_of_length_le (hlen.trans (Nat.le_succ _))] at h
  rw [decide_eq_decide.mpr htake]

/-- Concrete `1`-query malleable decapsulation attack: whenever `maul` avoids challenge rejection,
stays inside `ctSpace`, and decrypts to the original key `k`, `kemMaulDistinguisher` achieves real
acceptance `1` and ideal acceptance at most `(2 : ℝ≥0)⁻¹ ^ keyLen n`, giving advantage at least
`1 - (2 : ℝ≥0)⁻¹ ^ keyLen n`. -/
theorem advantage_kemCCA_kemMaulDistinguisher_ge
    (ctSpace : ℕ → List Bool → Bool) (keyLen : ℕ → ℕ)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (decrypt : ℕ → List Bool → List Bool → Option (List Bool))
    (maul : ℕ → List Bool → List Bool) (n : ℕ)
    (hmall : ∀ pk sk k ct,
      (pk, sk) ∈ (ProbComp.eval (keyGen n)).support →
      k ∈ (BitString.uniformList (keyLen n)).support →
      ct ∈ (ProbComp.eval (encrypt n pk k)).support →
      maul n ct ≠ ct ∧ ctSpace n (maul n ct) = true ∧ decrypt n sk (maul n ct) = some k) :
    1 - (2 : ℝ≥0)⁻¹ ^ keyLen n ≤
      Game.advantage
        (kemCCAGameReal ctSpace keyGen (encryptKeyEncaps keyLen encrypt) decrypt
          (kemMaulDistinguisher maul) n)
        (kemCCAGameIdeal ctSpace keyLen keyGen (encryptKeyEncaps keyLen encrypt) decrypt
          (kemMaulDistinguisher maul) n) := by
  have hcont : ∀ pk sk k kShown ct,
      (pk, sk) ∈ (ProbComp.eval (keyGen n)).support →
      k ∈ (BitString.uniformList (keyLen n)).support →
      ct ∈ (ProbComp.eval (encrypt n pk k)).support →
      ProbComp.eval (kemCCAContinuation ctSpace decrypt (kemMaulDistinguisher maul) n sk pk kShown
        ct) = PMF.pure (decide (k = kShown)) := by
    intro pk sk k kShown ct hkeys hk hct
    obtain ⟨hne, hsp, hdec⟩ := hmall pk sk k ct hkeys hk hct
    exact eval_kemCCAContinuation_kemMaul ctSpace decrypt maul n sk pk k kShown ct hne hsp hdec
  have hreal : kemCCAGameReal ctSpace keyGen (encryptKeyEncaps keyLen encrypt) decrypt
      (kemMaulDistinguisher maul) n = PMF.pure true := by
    dsimp only [kemCCAGameReal, kemCCARealGame, kemRealGameWith, encryptKeyEncaps]
    simp only [pmf_norm, BitString.eval_sampleList]
    refine (Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ hkeys => ?_).trans
      (PMF.bind_const _ _)
    refine (Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun k hk => ?_).trans
      (PMF.bind_const _ _)
    refine (Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ct hct => ?_).trans
      (PMF.bind_const _ _)
    simpa using hcont pk sk k k ct hkeys hk hct
  have hideal : (kemCCAGameIdeal ctSpace keyLen keyGen (encryptKeyEncaps keyLen encrypt) decrypt
      (kemMaulDistinguisher maul) n) true ≤ (2 : ℝ≥0∞)⁻¹ ^ keyLen n := by
    dsimp only [kemCCAGameIdeal, kemCCAIdealGame, kemIdealGameWith, kemRealGameWith,
      encryptKeyEncaps]
    simp only [pmf_norm, BitString.eval_sampleList]
    refine Cslib.Probability.PMF.bind_apply_le_on_support _ fun ⟨pk, sk⟩ hkeys => ?_
    refine Cslib.Probability.PMF.bind_apply_le_on_support _ fun k hk => ?_
    refine Cslib.Probability.PMF.bind_apply_le_on_support _ fun ct hct => ?_
    have hstep : ((BitString.uniformList (keyLen n)).bind fun kIdeal =>
        ProbComp.eval (kemCCAContinuation ctSpace decrypt (kemMaulDistinguisher maul) n sk pk
          kIdeal ct)) true ≤ (2 : ℝ≥0∞)⁻¹ ^ keyLen n := by
      have hcongr := Cslib.Probability.PMF.bind_congr_on_support
        (BitString.uniformList (keyLen n)) _
        (fun kIdeal => PMF.pure (decide (k = kIdeal)))
        (fun kIdeal _ => hcont pk sk k kIdeal ct hkeys hk hct)
      rw [hcongr, PMF.bind_apply]
      rw [tsum_eq_single k]
      · simpa only [decide_true, PMF.pure_apply, ↓reduceIte, mul_one] using
          (BitString.uniformList_apply_le (keyLen n) k).trans_eq
            (by simp only [one_div, ENNReal.inv_pow])
      · intro kIdeal hne
        simp only [hne.symm, decide_false, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
          mul_zero]
    exact hstep
  have hsucc1 : Game.succProbability (kemCCAGameReal ctSpace keyGen
      (encryptKeyEncaps keyLen encrypt) decrypt (kemMaulDistinguisher maul) n) = 1 := by
    simp [Game.succProbability, hreal]
  have hsucc2 : Game.succProbability (kemCCAGameIdeal ctSpace keyLen keyGen
      (encryptKeyEncaps keyLen encrypt) decrypt (kemMaulDistinguisher maul) n) ≤
      (2 : ℝ≥0)⁻¹ ^ keyLen n := by
    have hnn := ENNReal.toNNReal_mono (by simp) hideal
    simpa only [Game.succProbability, ENNReal.toNNReal_pow, ENNReal.toNNReal_inv,
      ENNReal.toNNReal_ofNat] using hnn
  have hdiff : (1 : ℝ≥0) - (2 : ℝ≥0)⁻¹ ^ keyLen n ≤
      1 - Game.succProbability (kemCCAGameIdeal ctSpace keyLen keyGen
        (encryptKeyEncaps keyLen encrypt) decrypt (kemMaulDistinguisher maul) n) :=
    tsub_le_tsub_left hsucc2 1
  exact hdiff.trans (by
    rw [Game.advantage, hsucc1]
    exact tsub_le_iff_left.mpr (NNReal.le_add_nndist _ _))

/-- Over any `Within` predicate admitting `kemMaulDistinguisher maul`, malleable decapsulation
refutes `Game.IndistinguishableWithin` below `1 - (2 : ℝ≥0)⁻¹ ^ keyLen n`. -/
theorem not_kemCCA_indistinguishableWithin_of_malleable {Resource : Type*}
    (ctSpace : ℕ → List Bool → Bool) (keyLen : ℕ → ℕ)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (decrypt : ℕ → List Bool → List Bool → Option (List Bool))
    (maul : ℕ → List Bool → List Bool)
    (Within : ℕ → Resource → OracleDistinguisher → Prop) (ε : ℕ → Resource → ℝ≥0)
    (n : ℕ) (r : Resource) (hw : Within n r (kemMaulDistinguisher maul))
    (hmall : ∀ pk sk k ct,
      (pk, sk) ∈ (ProbComp.eval (keyGen n)).support →
      k ∈ (BitString.uniformList (keyLen n)).support →
      ct ∈ (ProbComp.eval (encrypt n pk k)).support →
      maul n ct ≠ ct ∧ ctSpace n (maul n ct) = true ∧ decrypt n sk (maul n ct) = some k)
    (hε : ε n r < 1 - (2 : ℝ≥0)⁻¹ ^ keyLen n) :
    ¬ Game.IndistinguishableWithin
        (kemCCAGameReal ctSpace keyGen (encryptKeyEncaps keyLen encrypt) decrypt)
        (kemCCAGameIdeal ctSpace keyLen keyGen (encryptKeyEncaps keyLen encrypt) decrypt)
        Within ε := by
  intro h
  have hadv := h n r (kemMaulDistinguisher maul) hw
  have hge := advantage_kemCCA_kemMaulDistinguisher_ge ctSpace keyLen keyGen encrypt decrypt maul n
    hmall
  exact (hge.trans hadv).not_gt hε

end KEMFromPKEConcrete

end Cslib.Crypto.Encryption
