/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Computational.MAC
public import CslibFrontier.Crypto.Computational.PseudorandomGenerator
public import CslibFrontier.Crypto.Computational.WordSignature
public import CslibFrontierTests.Crypto.GameAttackWitnesses.Symmetric
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete negative attack witnesses: EUF-CMA (Signature & MAC), PRG, and Forward-Security PRG

Concrete, non-vacuous negative attack witnesses certifying that canonical authentication and
pseudorandomness games catch real breaks with explicit strict-PPT adversaries and exact
non-negligible advantages:

5. **EUF-CMA (Signature & MAC):**
   - `pkLeakSig : WordSignatureScheme` verifies `sig == xorPad pk msg` (with `pk = sk`);
     `pkLeakSigForger` (`IsOraclePPT (encProd encBits encBits)`) computes a valid signature on
     `[true]` directly from `pk` and achieves exact forgery probability `1` at every `n`, proving
     `¬ pkLeakSig.EUFCMA`.
   - `xorKeyMAC : MACScheme` verifies `tag == xorPad sk msg` on `n`-bit messages (so zero-query
     guesses succeed with probability `2⁻ⁿ`), yet is broken by the 1-query adaptive chosen-message
     forger `xorKeyMACForger` (`IsOraclePPT (encProd encBits encBits)`), which queries `0ⁿ` to
     recover `sk` and forges a valid tag on the unqueried message `1ⁿ` with exact forgery
     probability `1` for every `n ≥ 1`, proving `¬ xorKeyMAC.EUFCMA`.
6. **PRG & Forward-Security State-Leakage PRG:**
   - `dupHeadPRG` (`seed ↦ seed.headD false :: seed`, length `n + 1`) has marginally uniform output
     bits for `n ≥ 1`, yet `dupHeadPRGDistinguisher` (`IsPPT encBool`) checks `y[0] == y[1]` and
     achieves exact advantage `1 / 2` for every `n ≥ 1`, proving
     `¬ PseudorandomGenerator dupHeadPRG (· + 1)`.
   - `forwardPRGRealEnsemble` / `forwardPRGIdealEnsemble` model post-compromise forward security
     for a stateful PRG that fails to erase its prior seed `st₀` (retaining `delimit st₀ ++ nextSt`
     in the updated state). For ANY polynomial-time generator `stepOut` with `1 ≤ outLen n`,
     `nonErasingForwardDistinguisher stepOut` (`IsPPT encBool`) recovers `st₀` from the compromised
     state and recomputes `stepOut st₀`, achieving exact advantage `1 - 2⁻^(outLen n) ≥ 1 / 2` and
     proving `¬ ComputationallyIndistinguishable`.
-/

public section

namespace CslibFrontierTests.Crypto.GameAttackWitnesses

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### 5a. `EUF-CMA` (`WordSignatureScheme.EUFCMA`): key-exposing signature scheme -/

/-- A complete, strict-PPT `WordSignatureScheme` whose key generation sets `pk = sk` and whose
verification checks `sig == xorPad pk msg`. -/
@[expose] noncomputable def pkLeakSig : WordSignatureScheme where
  keyGen n := do
    let k ← BitString.sampleList n
    return (k, k)
  sign sk msg := pure (xorPad sk msg)
  verify pk msg sig := sig == xorPad pk msg
  keyGen_ppt := by realize_ppt
  sign_ppt := by realize_ppt
  verify_polyTime := by realize_ppt
  verify_sign := by
    intro n pk sk hkeys msg sig hsig
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff, Prod.mk.injEq] at hkeys hsig
    rcases hkeys with ⟨k, _, rfl, rfl⟩
    subst hsig
    simp

/-- Uniform zero-query oracle-PPT forger against `pkLeakSig`: uses `pk` directly to forge a valid
signature on the unqueried message `[true]`. -/
@[expose] def pkLeakSigForger : Forger :=
  fun _ pk => pure ([true], xorPad pk [true])

/-- `pkLeakSigForger` is uniformly strict oracle-PPT. -/
theorem isOraclePPT_pkLeakSigForger :
    IsOraclePPT (encProd encBits encBits) pkLeakSigForger := by
  realize_ppt [pkLeakSigForger]

/-- `pkLeakSigForger` achieves exact EUF-CMA forgery probability `1` against `pkLeakSig` at every
security parameter `n`. -/
theorem succProbability_eufCmaGame_pkLeakSig (n : ℕ) :
    Game.succProbability (ProbComp.eval (pkLeakSig.eufCmaGame pkLeakSigForger n)) = 1 := by
  have heval : ProbComp.eval (pkLeakSig.eufCmaGame pkLeakSigForger n) = PMF.pure true := by
    simp [WordSignatureScheme.eufCmaGame, pkLeakSig, pkLeakSigForger,
      OracleComp.interpret_pure, PMF.map, Function.comp_def, PMF.bind_const]
  rw [heval]
  simp [Game.succProbability]

/-- Witness 5a: `pkLeakSig` fails canonical `WordSignatureScheme.EUFCMA` (exact forgery probability
`1`). -/
theorem not_eufCma_pkLeakSig : ¬ pkLeakSig.EUFCMA := by
  intro h
  have hneg := h.negligible pkLeakSigForger isOraclePPT_pkLeakSigForger
  exact not_negligible_const one_ne_zero (hneg.congr succProbability_eufCmaGame_pkLeakSig)

/-! ### 5b. `EUF-CMA` (`MACScheme.EUFCMA`): 1-query adaptive forgery on linear XOR MAC -/

/-- A complete, strict-PPT `MACScheme` on `n`-bit messages tagging `msg` with `xorPad sk msg`.
Without signing queries, forging on a fixed `n`-bit message succeeds only with probability `2⁻ⁿ`,
yet a single adaptive chosen-message query on `0ⁿ` exposes `sk`. -/
@[expose] noncomputable def xorKeyMAC : MACScheme where
  keyGen n := BitString.sampleList n
  sign sk msg := pure (xorPad sk msg)
  verify sk msg tag := tag == xorPad sk msg
  keyGen_ppt := by realize_ppt
  sign_ppt := by realize_ppt
  verify_polyTime := by realize_ppt
  verify_sign := by
    intro n sk _ msg _ tag htag
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at htag
    subst htag
    simp

/-- Uniform 1-query adaptive oracle-PPT MAC forger: queries `0ⁿ` to recover `sk = xorPad sk 0ⁿ`,
then outputs a valid forgery on the unqueried `n`-bit message `1ⁿ`. -/
@[expose] noncomputable def xorKeyMACForger : Forger :=
  fun n _ => do
    let k ← List.take n <$> ProbOracleComp.query ((), List.replicate n false)
    let m := List.replicate n true
    return (m, xorPad k m)

/-- `xorKeyMACForger` is uniformly strict oracle-PPT. -/
theorem isOraclePPT_xorKeyMACForger :
    IsOraclePPT (encProd encBits encBits) xorKeyMACForger := by
  realize_ppt [xorKeyMACForger]

private theorem xorPad_replicate_false {sk : List Bool} {n : ℕ} (hsk : sk.length = n) :
    xorPad sk (List.replicate n false) = sk := by
  apply List.ext_getElem (by simp [hsk])
  intro i hi _
  simp only [xorPad, List.length_zipWith, List.length_replicate, List.length_append,
    Nat.min_eq_left (Nat.le_add_left _ _)] at hi
  have hi' : i < sk.length := hsk ▸ hi
  simp [xorPad, List.getElem_zipWith, List.getElem_append_left hi']

/-- `xorKeyMACForger` achieves exact EUF-CMA forgery probability `1` against `xorKeyMAC` for every
`n ≥ 1`. -/
theorem succProbability_eufCmaGame_xorKeyMAC {n : ℕ} (hn : 1 ≤ n) :
    Game.succProbability (ProbComp.eval (xorKeyMAC.eufCmaGame xorKeyMACForger n)) = 1 := by
  have hne : List.replicate n true ≠ List.replicate n false := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp [List.replicate_succ]
  have heval : ProbComp.eval (xorKeyMAC.eufCmaGame xorKeyMACForger n) = PMF.pure true := by
    simp only [MACScheme.eufCmaGame, xorKeyMAC, xorKeyMACForger, ProbComp.eval_bind,
      ProbComp.eval_pure, BitString.eval_sampleList]
    refine (PMF.bind_congr_on_support _ _ _ fun sk hsk => ?_).trans (PMF.bind_const _ _)
    have hskLen : sk.length = n := BitString.length_of_mem_support_uniformList hsk
    rw [ProbOracleComp.eval_run_interpret_eq_runWith]
    simp only [MACScheme.signingOracle, SignatureScheme.signingOracleOn,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure, List.length_replicate, beq_self_eq_true, ↓reduceIte,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, PMF.pure_map, Prod.map_apply, id_eq,
      xorPad_replicate_false hskLen, List.take_of_length_le hskLen.le, List.contains_cons,
      List.contains_nil, Bool.or_false, beq_eq_false_iff_ne.mpr hne, Bool.not_false,
      Bool.true_and]
  rw [heval]
  simp [Game.succProbability]

/-- Witness 5b: `xorKeyMAC` fails canonical `MACScheme.EUFCMA` (exact forgery probability `1` for
all `n ≥ 1` via 1-query adaptive CMA attack). -/
theorem not_eufCma_xorKeyMAC : ¬ xorKeyMAC.EUFCMA := by
  intro h
  have hneg := h.negligible xorKeyMACForger isOraclePPT_xorKeyMACForger
  exact not_negligible_of_eventually_eq_one
    (Filter.eventually_atTop.mpr ⟨1, fun _ hn => succProbability_eufCmaGame_xorKeyMAC hn⟩) hneg

/-! ### 6a. `PRG` (`PseudorandomGenerator`): bit-duplicating generator -/

/-- A polynomial-time stretching generator (`n ↦ n + 1`) that repeats the first seed bit. Every
individual output bit is marginally uniform at `n ≥ 1`, yet bits `0` and `1` are always equal. -/
@[expose] def dupHeadPRG (seed : List Bool) : List Bool :=
  seed.headD false :: seed

/-- `dupHeadPRG` is computable in plain polynomial time. -/
theorem computableInPolyTime_dupHeadPRG :
    ComputableInPolyTime dupHeadPRG encBits encBits := by
  realize_ppt [dupHeadPRG]

/-- `dupHeadPRG` outputs exact length `seed.length + 1`. -/
theorem length_dupHeadPRG (seed : List Bool) :
    (dupHeadPRG seed).length = seed.length + 1 := rfl

/-- Uniform strict-PPT PRG distinguisher testing whether the first two output bits coincide. -/
@[expose] def dupHeadPRGDistinguisher : Distinguisher :=
  fun _ y => pure (y.headD false == y.tail.headD false)

/-- `dupHeadPRGDistinguisher` is uniformly strict PPT. -/
theorem isPPT_dupHeadPRGDistinguisher : IsPPT encBool dupHeadPRGDistinguisher := by
  realize_ppt [dupHeadPRGDistinguisher]

/-- `dupHeadPRGDistinguisher` achieves exact distinguishing advantage `1 / 2` against `dupHeadPRG`
for every `n ≥ 1`. -/
theorem advantage_dupHeadPRG {n : ℕ} (hn : 1 ≤ n) :
    Game.advantage (distinguishingGame (generatorEnsemble dupHeadPRG n) (dupHeadPRGDistinguisher n))
      (distinguishingGame (BitString.uniformList (n + 1)) (dupHeadPRGDistinguisher n)) = 1 / 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hreal : distinguishingGame (generatorEnsemble dupHeadPRG (m + 1))
      (dupHeadPRGDistinguisher (m + 1)) = PMF.pure true := by
    simp only [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind, generatorEnsemble,
      dupHeadPRGDistinguisher, ProbComp.eval_pure, PMF.bind_map, Function.comp_def]
    refine (PMF.bind_congr_on_support _ _ _ fun seed hseed => ?_).trans (PMF.bind_const _ _)
    have hlen : seed.length = m + 1 := BitString.length_of_mem_support_uniformList hseed
    cases seed with
    | nil => simp at hlen
    | cons b rest => simp [dupHeadPRG]
  have hideal : Game.succProbability (distinguishingGame (BitString.uniformList (m + 1 + 1))
      (dupHeadPRGDistinguisher (m + 1))) = 1 / 2 := by
    ext
    rw [Game.coe_succProbability]
    simp only [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind, dupHeadPRGDistinguisher,
      ProbComp.eval_pure]
    rw [BitString.uniformList_succ (m + 1), BitString.uniformList_succ m]
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def, List.headD_cons, List.tail_cons,
      PMF.bind_const, PMF.bind_apply, PMF.uniformOfFintype_apply, Fintype.card_bool,
      Nat.cast_ofNat, tsum_fintype, Fintype.sum_bool, PMF.pure_apply, beq_self_eq_true,
      Bool.true_beq, Bool.false_beq, Bool.not_true, Bool.true_eq_false, ↓reduceIte, mul_one,
      mul_zero, zero_add, add_zero, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    norm_num
  rw [hreal, ← NNReal.coe_inj, Game.coe_advantage, hideal]
  simp only [Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one]
  norm_num

/-- Witness 6a: `dupHeadPRG` fails canonical `PseudorandomGenerator` (exact advantage `1 / 2` for
all `n ≥ 1`). -/
theorem not_pseudorandomGenerator_dupHeadPRG :
    ¬ PseudorandomGenerator dupHeadPRG (· + 1) := by
  intro h
  have hneg := h.indistinguishable dupHeadPRGDistinguisher isPPT_dupHeadPRGDistinguisher
  have hge : ∀ n ≥ 1, (1 / 2 : ℝ≥0) ≤
      Game.advantage
        (distinguishingGame (generatorEnsemble dupHeadPRG n) (dupHeadPRGDistinguisher n))
        (distinguishingGame (BitString.uniformList (n + 1)) (dupHeadPRGDistinguisher n)) :=
    fun _ hn => (advantage_dupHeadPRG hn).ge
  exact not_negligible_of_eventually_ge (by norm_num : (1 / 2 : ℝ≥0) ≠ 0)
    (Filter.eventually_atTop.mpr ⟨1, hge⟩) hneg

/-! ### 6b. Forward-Security State-Leakage PRG (non-erasing stateful PRG break) -/

/-- Real post-compromise ensemble for a non-erasing stateful PRG: sample initial seed `st₀` of
length `n`, emit `out₁ := stepOut st₀`, and retain `st₀` inside the updated state
`st₁ := delimit st₀ ++ stepState st₀`, exposing `encProd encBits encBits (out₁, st₁)` upon
post-compromise state leakage. -/
@[expose] noncomputable def forwardPRGRealEnsemble
    (stepOut stepState : List Bool → List Bool) (n : ℕ) : PMF (List Bool) :=
  (BitString.uniformList n).map fun st₀ =>
    encProd encBits encBits (stepOut st₀, delimit st₀ ++ stepState st₀)

/-- Ideal forward-secure post-compromise ensemble: sample `st₀` of length `n` and an independent
uniform past output `u₁` of length `outLen n`, exposing `encProd encBits encBits (u₁, st₁)`. -/
@[expose] noncomputable def forwardPRGIdealEnsemble
    (stepState : List Bool → List Bool) (outLen : ℕ → ℕ) (n : ℕ) : PMF (List Bool) :=
  (BitString.uniformList n).bind fun st₀ =>
    (BitString.uniformList (outLen n)).map fun u₁ =>
      encProd encBits encBits (u₁, delimit st₀ ++ stepState st₀)

/-- Uniform strict-PPT post-compromise distinguisher against any non-erasing stateful PRG:
parses `(pastOut, leakedState)`, extracts the unerased prior seed `st₀ := undelimit leakedState`,
recomputes `stepOut st₀`, and outputs `pastOut == stepOut st₀`. -/
@[expose] def nonErasingForwardDistinguisher (stepOut : List Bool → List Bool) : Distinguisher :=
  fun _ word =>
    let pastOut := undelimit word
    let leakedState := dropDelimited word
    let priorSeed := undelimit leakedState
    pure (pastOut == stepOut priorSeed)

/-- `nonErasingForwardDistinguisher stepOut` is uniformly strict PPT whenever `stepOut` is
computable in plain polynomial time. -/
theorem isPPT_nonErasingForwardDistinguisher {stepOut : List Bool → List Bool}
    (hstep : ComputableInPolyTime stepOut encBits encBits) :
    IsPPT encBool (nonErasingForwardDistinguisher stepOut) := by
  have _ := hstep
  realize_ppt [nonErasingForwardDistinguisher]

/-- Exact post-compromise distinguishing advantage of `nonErasingForwardDistinguisher` against
any non-erasing stateful PRG: `1 - 2⁻^(outLen n)` (and hence `≥ 1 / 2` whenever `1 ≤ outLen n`). -/
theorem advantage_nonErasingForwardPRG
    (stepOut stepState : List Bool → List Bool) (outLen : ℕ → ℕ) (n : ℕ)
    (hlen : ∀ s, (stepOut s).length = outLen s.length) :
    Game.advantage
      (distinguishingGame (forwardPRGRealEnsemble stepOut stepState n)
        (nonErasingForwardDistinguisher stepOut n))
      (distinguishingGame (forwardPRGIdealEnsemble stepState outLen n)
        (nonErasingForwardDistinguisher stepOut n)) =
      1 - ((2 : ℝ≥0) ^ (outLen n))⁻¹ := by
  have hreal : distinguishingGame (forwardPRGRealEnsemble stepOut stepState n)
      (nonErasingForwardDistinguisher stepOut n) = PMF.pure true := by
    simp only [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind, forwardPRGRealEnsemble,
      nonErasingForwardDistinguisher, ProbComp.eval_pure, PMF.bind_map, Function.comp_def,
      encProd_apply, encBits_apply, undelimit_delimit_append, dropDelimited_delimit_append,
      beq_self_eq_true, PMF.bind_const]
  have hideal : Game.succProbability
      (distinguishingGame (forwardPRGIdealEnsemble stepState outLen n)
        (nonErasingForwardDistinguisher stepOut n)) = ((2 : ℝ≥0) ^ (outLen n))⁻¹ := by
    have hbind : (distinguishingGame (forwardPRGIdealEnsemble stepState outLen n)
        (nonErasingForwardDistinguisher stepOut n)) true = ((2 : ENNReal) ^ (outLen n))⁻¹ := by
      simp only [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind, forwardPRGIdealEnsemble,
        nonErasingForwardDistinguisher, ProbComp.eval_pure, PMF.bind_bind, PMF.bind_map,
        Function.comp_def, encProd_apply, encBits_apply, undelimit_delimit_append,
        dropDelimited_delimit_append]
      rw [PMF.bind_apply]
      have hinner (st₀ : List Bool) (hst₀ : st₀ ∈ (BitString.uniformList n).support) :
          ((BitString.uniformList (outLen n)).bind
            (fun u₁ => PMF.pure (u₁ == stepOut st₀))) true = ((2 : ENNReal) ^ (outLen n))⁻¹ := by
        have hstLen : st₀.length = n := BitString.length_of_mem_support_uniformList hst₀
        have houtLen : (stepOut st₀).length = outLen n := hstLen ▸ hlen st₀
        rw [PMF.bind_apply, tsum_eq_single (stepOut st₀)]
        · simp [BitString.uniformList_apply, houtLen]
        · intro u hu
          simp [beq_eq_false_iff_ne.mpr hu]
      calc
        ∑' st₀, BitString.uniformList n st₀ *
            ((BitString.uniformList (outLen n)).bind
              (fun u₁ => PMF.pure (u₁ == stepOut st₀))) true
            = ∑' st₀, BitString.uniformList n st₀ * ((2 : ENNReal) ^ (outLen n))⁻¹ := by
              refine tsum_congr fun st₀ => ?_
              by_cases hmem : st₀ ∈ (BitString.uniformList n).support
              · rw [hinner st₀ hmem]
              · rw [PMF.mem_support_iff, not_not] at hmem
                simp [hmem]
        _ = (∑' st₀, BitString.uniformList n st₀) * ((2 : ENNReal) ^ (outLen n))⁻¹ :=
              ENNReal.tsum_mul_right
        _ = ((2 : ENNReal) ^ (outLen n))⁻¹ := by rw [PMF.tsum_coe, one_mul]
    rw [Game.succProbability, hbind, ENNReal.toNNReal_inv, ENNReal.toNNReal_pow,
      ENNReal.toNNReal_ofNat]
  rw [hreal, ← NNReal.coe_inj, Game.coe_advantage, hideal]
  simp only [Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one, NNReal.coe_one]
  have hle : ((2 : ℝ≥0) ^ (outLen n))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ≥0) ≤ 2))
  have hleR : ((((2 : ℝ≥0) ^ (outLen n))⁻¹ : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast hle
  rw [NNReal.coe_sub hle, NNReal.coe_one, abs_of_nonneg (sub_nonneg.mpr hleR)]

/-- Witness 6b (general): no non-erasing stateful PRG with `∀ᶠ n, 1 ≤ outLen n` achieves
post-compromise forward indistinguishability (advantage `≥ 1 / 2` eventually). -/
theorem not_forwardSecure_nonErasingPRG
    {stepOut stepState : List Bool → List Bool} {outLen : ℕ → ℕ}
    (hstep : ComputableInPolyTime stepOut encBits encBits)
    (hlen : ∀ s, (stepOut s).length = outLen s.length)
    (hpos : ∀ᶠ n in Filter.atTop, 1 ≤ outLen n) :
    ¬ ComputationallyIndistinguishable
        (forwardPRGRealEnsemble stepOut stepState) (forwardPRGIdealEnsemble stepState outLen) := by
  intro h
  have hneg := h (nonErasingForwardDistinguisher stepOut)
    (isPPT_nonErasingForwardDistinguisher hstep)
  have hge : ∀ᶠ n in Filter.atTop, (1 / 2 : ℝ≥0) ≤
      Game.advantage
        (distinguishingGame (forwardPRGRealEnsemble stepOut stepState n)
          (nonErasingForwardDistinguisher stepOut n))
        (distinguishingGame (forwardPRGIdealEnsemble stepState outLen n)
          (nonErasingForwardDistinguisher stepOut n)) := by
    filter_upwards [hpos] with n hn
    rw [advantage_nonErasingForwardPRG stepOut stepState outLen n hlen]
    have hpow : (2 : ℝ≥0) ≤ (2 : ℝ≥0) ^ outLen n := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ≥0) ≤ 2) hn
    have hinv : ((2 : ℝ≥0) ^ outLen n)⁻¹ ≤ (1 / 2 : ℝ≥0) := by
      rw [one_div]
      exact inv_anti₀ (by norm_num : (0 : ℝ≥0) < 2) hpow
    have hinvR : ((((2 : ℝ≥0) ^ outLen n)⁻¹ : ℝ≥0) : ℝ) ≤ 1 / 2 := by exact_mod_cast hinv
    rw [← NNReal.coe_le_coe, NNReal.coe_sub (hinv.trans (by norm_num))]
    simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    linarith
  exact not_negligible_of_eventually_ge (by norm_num : (1 / 2 : ℝ≥0) ≠ 0) hge hneg

/-- Witness 6b (concrete checked instantiation): retaining `st₀` in the next state breaks
forward-security indistinguishability for `stepOut = id`, `stepState = id`, `outLen = id` with
advantage `1 - 2⁻ⁿ ≥ 1 / 2` for every `n ≥ 1`. -/
theorem not_forwardSecure_nonErasingId :
    ¬ ComputationallyIndistinguishable
        (forwardPRGRealEnsemble id id) (forwardPRGIdealEnsemble id id) :=
  not_forwardSecure_nonErasingPRG ComputableInPolyTime.id' (fun _ => rfl)
    (Filter.eventually_atTop.mpr ⟨1, fun _ hn => hn⟩)

end CslibFrontierTests.Crypto.GameAttackWitnesses
