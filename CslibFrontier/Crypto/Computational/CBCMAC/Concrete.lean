/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.CBCMAC
public import CslibFrontier.Crypto.Game.Concrete

/-!
# Concrete finite-resource bounds, reduction steps, and non-vacuity for CBC-MAC

This module packages the finite collision, MAC-forgery, and length-extension bounds of
`CslibFrontier/Crypto/Computational/CBCMAC.lean` into finite concrete advantage/forgery bounds,
resource-parametric `Game.IndistinguishableWithin` / `Game.SuccWithin` conditional reduction steps,
and concrete non-vacuity separation theorems via the `1`-query `cbcExtensionForger`.

Scope caveat (`#4088`, `#5285`, `#5293`): the `…_of_reduction_within` theorems below are
conditional algebraic reduction steps—not the cited [BonehShoup2023] Theorem 6.2 / 6.3 / 6.8
endpoints—taking an explicit reduction-admissibility hypothesis `hwithin`, with no encoded
TM/Word-RAM running-time or `#5285` description-size certificate. Instantiating `{TargetWithin}` or
`{PRFWithin}` with unbounded-description computational classes (`IsOraclePPT`,
`Game.WithinOracleTime`, `Game.WithinTimeAndQueries`) collapses computational security under
pointwise `Game.IndistinguishableWithin`/`Game.SuccWithin` (and for `Game.WithinQueries`, any
length-preserving `n`-bit-key PRF already suffers `≥ 1 - 2^(-n)` advantage at `2` queries).
For uniform `IsOraclePPT` PRF and MAC security, see
`CslibFrontier/Crypto/Computational/CBCMAC.lean`.

## Main results

* `Cslib.Crypto.advantage_cbcMac_fixedBlock_le`: finite concrete hybrid bound matching
  `CBCMAC.lean`'s certified reductions (`cbcMacToPrfDistinguisher`, `restrictLengthDistinguisher`).
* `Cslib.Crypto.cbcMac_prefixFree_indistinguishableWithin_of_reduction_within`,
  `Cslib.Crypto.cbcMac_fixedBlock_indistinguishableWithin_of_reduction_within`,
  `Cslib.Crypto.lengthPrependedCbcMac_indistinguishableWithin_of_reduction_within`,
  `Cslib.Crypto.cbcFixedBlockMAC_sufCma_succWithin_of_reduction_within`: resource-parametric
  conditional reduction steps over `{TargetWithin}` and `{PRFWithin}`.
* `Cslib.Crypto.isQueryBounded_cbcExtensionForger`,
  `Cslib.Crypto.succProbability_cbcExtensionForger_eq_one`,
  `Cslib.Crypto.not_succWithin_cbcMacFamily_of_within`,
  `Cslib.Crypto.not_succWithin_cbcMacFamily_queries`: concrete `1`-query length-extension
  non-vacuity separation against unmodified zero-IV CBC-MAC over `lpBlockValid (fun _ => 2)`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 6.3 (Theorem 6.2), Section 6.4 (Theorem 6.3, Section 6.4.3), Section 6.6 (Theorem 6.8).
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Finite concrete fixed-block CBC-MAC inequality -/

private theorem fixedBlock_sub_cbcBlockValid {ℓ : ℕ → ℕ} {n : ℕ} (hn : 0 < n)
    (hpos : 0 < ℓ n) (w : List Bool) (hw : w.length = ℓ n * n) :
    cbcBlockValid ℓ n w = true := by
  simp [cbcBlockValid, hw, hn, hpos, Nat.mul_mod_left]

private theorem eval_run_eq_of_isQueryBounded_zero {α : Type} {P : WordOracleComp Unit α}
    (hQ : P.IsQueryBounded 0) (o : Unit × List Bool → ProbComp (List Bool)) :
    ProbComp.eval (P.run o) = ProbComp.eval (P.run fun _ => pure []) := by
  generalize hm : (0 : ℕ) = m at hQ
  induction hQ with
  | pure a n => simp
  | liftBind q cont n hcont ih =>
    cases q with
    | inl k =>
      have hn : n = 0 := by simpa [Sum.elim] using hm.symm
      simp only [ProbOracleComp.eval_run, OracleComp.interpret_bind, OracleComp.interpret_query,
        OracleComp.sumHandler]
      refine congrArg (PMF.bind _) (funext fun x => ?_)
      simpa only [ProbOracleComp.eval_run] using ih x hn.symm
    | inr req => simp [Sum.elim] at hm

private theorem eval_stateRun_eq_of_isQueryBounded_zero {σ α : Type}
    {stateOracle : Unit × List Bool → StateT σ ProbComp (List Bool)}
    {P : WordOracleComp Unit α} (hQ : P.IsQueryBounded 0) (s : σ) :
    ProbComp.eval (Prod.fst <$> (OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k)) stateOracle) P).run s) =
      ProbComp.eval (P.run fun _ => pure []) := by
  generalize hm : (0 : ℕ) = m at hQ
  induction hQ generalizing s with
  | pure a n => simp
  | liftBind q cont n hcont ih =>
    cases q with
    | inl k =>
      have hn : n = 0 := by simpa [Sum.elim] using hm.symm
      rw [OracleComp.interpret_bind, OracleComp.interpret_query]
      dsimp only [OracleComp.sumHandler, Sum.elim_inl]
      rw [StateT.run_bind, StateT.run_lift, bind_assoc]
      simp only [pure_bind, ProbComp.eval_map, ProbComp.eval_bind, PMF.map_bind,
        ProbComp.eval_unifFin, ProbOracleComp.eval_run, OracleComp.interpret_bind,
        OracleComp.interpret_query, OracleComp.sumHandler, Probability.PMF.monad_bind_eq_bind]
      refine congrArg (PMF.bind _) (funext fun x => ?_)
      simpa only [ProbComp.eval_map, ProbOracleComp.eval_run] using ih x s hn.symm
    | inr req => simp [Sum.elim] at hm

/-- **Finite concrete fixed-block basic CBC-MAC PRF bound** (assuming `0 < n → 0 < ℓ n`): the
advantage of `adversary` on `ℓ n * n`-bit inputs is at most the length-preserving PRF advantage of
`cbcMacToPrfDistinguisher ℓ (restrictLengthDistinguisher (fun m => ℓ m * m) adversary)` (making
at most `q * ℓ n` queries) plus `q ^ 2 * (ℓ n) ^ 2 / (2 * 2 ^ n)`. At `n = 0`, both the real and
ideal games answer every query with `[]`, giving advantage `0` unconditionally. -/
theorem advantage_cbcMac_fixedBlock_le {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query : List Bool, query.length = key.length →
      (family key query).length = key.length)
    (ℓ : ℕ → ℕ) (adversary : OracleDistinguisher) {n q : ℕ}
    (hpos : 0 < n → 0 < ℓ n) (hq : (adversary n []).IsQueryBounded q) :
    Game.advantage
        (ProbComp.eval (prfRealGame (fun m => ℓ m * m) (cbcMacFamily family) adversary n))
        (ProbComp.eval (prfIdealGame (fun m => ℓ m * m) id adversary n)) ≤
      Game.advantage
        (ProbComp.eval (prfRealGame id family
          (cbcMacToPrfDistinguisher ℓ (restrictLengthDistinguisher (fun m => ℓ m * m) adversary))
          n))
        (ProbComp.eval (prfIdealGame id id
          (cbcMacToPrfDistinguisher ℓ (restrictLengthDistinguisher (fun m => ℓ m * m) adversary))
          n)) +
      (q : ℝ≥0) ^ 2 * (ℓ n : ℝ≥0) ^ 2 / (2 * 2 ^ n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hreal0 :
        ProbComp.eval (prfRealGame (fun m => ℓ m * m) (cbcMacFamily family) adversary 0) =
          ProbComp.eval ((adversary 0 []).run fun _ => pure []) := by
      have horacle :
          (fun req : Unit × List Bool =>
            (pure (prfOracle (cbcMacFamily family) 0 [] req.2) : ProbComp (List Bool))) =
            fun _ => pure [] := by
        funext req
        simp [prfOracle, cbcMacFamily, cbcMacWord, BitString.listRows]
      simp [prfRealGame, ProbComp.eval_bind, BitString.eval_sampleList, horacle]
    have hideal0 :
        ProbComp.eval (prfIdealGame (fun m => ℓ m * m) id adversary 0) =
          ProbComp.eval ((adversary 0 []).run fun _ => pure []) := by
      have horacle (table : BitString 0 → BitString 0) :
          (fun req : Unit × List Bool =>
            (pure (randomFunctionOracle 0 table req.2) : ProbComp (List Bool))) =
            fun _ => pure [] := by
        funext req
        simp [randomFunctionOracle]
      simp [prfIdealGame, ProbComp.eval_bind, ProbComp.eval_uniform, horacle]
    rw [hreal0, hideal0, Game.advantage_self]
    exact zero_le
  · have hsub := fixedBlock_sub_cbcBlockValid hn (hpos hn)
    rw [← eval_prfRealGameOn_restrictLengthDistinguisher (fun m => ℓ m * m)
        (fun key _ _ => length_cbcMacFamily hlen key _) hsub adversary,
      ← eval_prfIdealGameOn_restrictLengthDistinguisher (fun m => ℓ m * m) hsub adversary]
    exact advantage_cbcMac_le hlen ℓ _
      (isQueryBounded_restrictLengthDistinguisher _ adversary hq)
      (isPrefixFreeOn_restrictLengthDistinguisher _ adversary n)

/-! ### Conditional algebraic reduction steps over `{TargetWithin}` and `{PRFWithin}` -/

/-- Conditional algebraic reduction step—not the cited [BonehShoup2023] Theorem 6.3
endpoint—parameterized by `hwithin` over `{TargetWithin}` and `{PRFWithin}` for prefix-free
basic CBC-MAC, with no encoded TM/Word-RAM running-time or `#5285` description-size certificate
(`#4088`, `#5285`, `#5293`). Instantiating `{TargetWithin}`/`{PRFWithin}` with
unbounded-description computational classes collapses computational security under pointwise
`Game.IndistinguishableWithin`. -/
theorem cbcMac_prefixFree_indistinguishableWithin_of_reduction_within
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query : List Bool, query.length = key.length →
      (family key query).length = key.length)
    (ℓ : ℕ → ℕ)
    {TargetResource PRFResource : Type*}
    {TargetWithin : ℕ → TargetResource → OracleDistinguisher → Prop}
    {PRFWithin : ℕ → PRFResource → OracleDistinguisher → Prop}
    {ε_prf : ℕ → PRFResource → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame id family B n))
      (fun B n => ProbComp.eval (prfIdealGame id id B n))
      PRFWithin ε_prf)
    (mapRes : ℕ → TargetResource → PRFResource)
    (q : ℕ → TargetResource → ℕ)
    (hq : ∀ n r adversary, TargetWithin n r adversary → (adversary n []).IsQueryBounded (q n r))
    (hpf : ∀ n r adversary, TargetWithin n r adversary →
      IsPrefixFreeOn (cbcBlockValid ℓ n) n (adversary n []))
    (hwithin : ∀ n r adversary, TargetWithin n r adversary →
      PRFWithin n (mapRes n r) (cbcMacToPrfDistinguisher ℓ adversary)) :
    Game.IndistinguishableWithin
      (fun adversary n =>
        ProbComp.eval (prfRealGameOn (cbcBlockValid ℓ) (cbcMacFamily family) adversary n))
      (fun adversary n => ProbComp.eval (prfIdealGameOn (cbcBlockValid ℓ) id adversary n))
      TargetWithin
      (fun n r => ε_prf n (mapRes n r) + (q n r : ℝ≥0) ^ 2 * (ℓ n : ℝ≥0) ^ 2 / (2 * 2 ^ n)) :=
  fun n r adversary hw =>
    (advantage_cbcMac_le hlen ℓ adversary (hq n r adversary hw) (hpf n r adversary hw)).trans
      (add_le_add (hprf n (mapRes n r) _ (hwithin n r adversary hw)) le_rfl)

/-- Conditional algebraic reduction step—not the cited [BonehShoup2023] Theorem 6.3
endpoint—parameterized by `hwithin` over `{TargetWithin}` and `{PRFWithin}` for fixed-block
basic CBC-MAC (with `0 < n → 0 < ℓ n`), with no encoded TM/Word-RAM running-time or `#5285`
description-size certificate (`#4088`, `#5285`, `#5293`). -/
theorem cbcMac_fixedBlock_indistinguishableWithin_of_reduction_within
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query : List Bool, query.length = key.length →
      (family key query).length = key.length)
    (ℓ : ℕ → ℕ) (hpos : ∀ n, 0 < n → 0 < ℓ n)
    {TargetResource PRFResource : Type*}
    {TargetWithin : ℕ → TargetResource → OracleDistinguisher → Prop}
    {PRFWithin : ℕ → PRFResource → OracleDistinguisher → Prop}
    {ε_prf : ℕ → PRFResource → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame id family B n))
      (fun B n => ProbComp.eval (prfIdealGame id id B n))
      PRFWithin ε_prf)
    (mapRes : ℕ → TargetResource → PRFResource)
    (q : ℕ → TargetResource → ℕ)
    (hq : ∀ n r adversary, TargetWithin n r adversary → (adversary n []).IsQueryBounded (q n r))
    (hwithin : ∀ n r adversary, TargetWithin n r adversary →
      PRFWithin n (mapRes n r)
        (cbcMacToPrfDistinguisher ℓ (restrictLengthDistinguisher (fun m => ℓ m * m) adversary))) :
    Game.IndistinguishableWithin
      (fun adversary n =>
        ProbComp.eval (prfRealGame (fun m => ℓ m * m) (cbcMacFamily family) adversary n))
      (fun adversary n => ProbComp.eval (prfIdealGame (fun m => ℓ m * m) id adversary n))
      TargetWithin
      (fun n r => ε_prf n (mapRes n r) + (q n r : ℝ≥0) ^ 2 * (ℓ n : ℝ≥0) ^ 2 / (2 * 2 ^ n)) :=
  fun n r adversary hw =>
    (advantage_cbcMac_fixedBlock_le hlen ℓ adversary (hpos n) (hq n r adversary hw)).trans
      (add_le_add (hprf n (mapRes n r) _ (hwithin n r adversary hw)) le_rfl)

/-- Conditional algebraic reduction step—not the cited [BonehShoup2023] Theorem 6.3 / 6.8
endpoint—parameterized by `hwithin` over `{TargetWithin}` and `{PRFWithin}` for
length-prepended CBC-MAC, with no encoded TM/Word-RAM running-time or `#5285` description-size
certificate (`#4088`, `#5285`, `#5293`). -/
theorem lengthPrependedCbcMac_indistinguishableWithin_of_reduction_within
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query : List Bool, query.length = key.length →
      (family key query).length = key.length)
    (L : ℕ → ℕ)
    {TargetResource PRFResource : Type*}
    {TargetWithin : ℕ → TargetResource → OracleDistinguisher → Prop}
    {PRFWithin : ℕ → PRFResource → OracleDistinguisher → Prop}
    {ε_prf : ℕ → PRFResource → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame id family B n))
      (fun B n => ProbComp.eval (prfIdealGame id id B n))
      PRFWithin ε_prf)
    (mapRes : ℕ → TargetResource → PRFResource)
    (q : ℕ → TargetResource → ℕ)
    (hq : ∀ n r adversary, TargetWithin n r adversary → (adversary n []).IsQueryBounded (q n r))
    (hwithin : ∀ n r adversary, TargetWithin n r adversary →
      PRFWithin n (mapRes n r) (lengthPrependedToPrfDistinguisher L adversary)) :
    Game.IndistinguishableWithin
      (fun adversary n =>
        ProbComp.eval
          (prfRealGameOn (lpBlockValid L) (lengthPrependedCbcMacFamily family) adversary n))
      (fun adversary n => ProbComp.eval (prfIdealGameOn (lpBlockValid L) id adversary n))
      TargetWithin
      (fun n r =>
        ε_prf n (mapRes n r) + (q n r : ℝ≥0) ^ 2 * ((L n : ℝ≥0) + 1) ^ 2 / (2 * 2 ^ n)) := by
  intro n r adversary hw
  by_cases hL : L n < 2 ^ n
  · exact (advantage_lengthPrependedCbcMac_le hlen L adversary hL (hq n r adversary hw)).trans
      (add_le_add (hprf n (mapRes n r) _ (hwithin n r adversary hw)) le_rfl)
  · by_cases hq0 : q n r = 0
    · have hQ : (adversary n []).IsQueryBounded 0 := hq0 ▸ hq n r adversary hw
      have hreal0 :
          ProbComp.eval
              (prfRealGameOn (lpBlockValid L) (lengthPrependedCbcMacFamily family) adversary n) =
            ProbComp.eval ((adversary n []).run fun _ => pure []) := by
        simp only [prfRealGameOn, ProbComp.eval_bind]
        refine (congrArg (PMF.bind _) (funext fun key =>
          eval_run_eq_of_isQueryBounded_zero hQ _)).trans (PMF.bind_const _ _)
      have hideal0 :
          ProbComp.eval (prfIdealGameOn (lpBlockValid L) id adversary n) =
            ProbComp.eval ((adversary n []).run fun _ => pure []) := by
        simpa only [prfIdealGameOn] using
          eval_stateRun_eq_of_isQueryBounded_zero
            (stateOracle := fun req => cachedRandomFunctionOracle (lpBlockValid L n) (id n) req.2)
            hQ []
      dsimp only
      rw [hreal0, hideal0, Game.advantage_self]
      exact zero_le
    · have hge : 2 ^ n ≤ L n := not_lt.mp hL
      have hqsq : 1 ≤ (q n r) ^ 2 := Nat.one_le_pow 2 _ (Nat.pos_of_ne_zero hq0)
      have hLsq : 2 * 2 ^ n ≤ (L n + 1) ^ 2 := by
        have hstep : 2 * 2 ^ n ≤ (2 ^ n + 1) ^ 2 := by nlinarith
        exact hstep.trans (Nat.pow_le_pow_left (Nat.add_le_add_right hge 1) 2)
      have hnat : 2 * 2 ^ n ≤ (q n r) ^ 2 * (L n + 1) ^ 2 := by
        calc 2 * 2 ^ n = 1 * (2 * 2 ^ n) := (Nat.one_mul _).symm
          _ ≤ (q n r) ^ 2 * (L n + 1) ^ 2 := Nat.mul_le_mul hqsq hLsq
      have hden : (0 : ℝ≥0) < 2 * 2 ^ n := by positivity
      have hcoll : (1 : ℝ≥0) ≤
          (q n r : ℝ≥0) ^ 2 * ((L n : ℝ≥0) + 1) ^ 2 / (2 * 2 ^ n) :=
        (one_le_div hden).mpr (by exact_mod_cast hnat)
      exact (Game.advantage_le_one _ _).trans (hcoll.trans le_add_self)

/-- Conditional algebraic reduction step—not the cited [BonehShoup2023] Theorem 6.2 / 6.3
endpoint—parameterized by `hwithin` over `{TargetWithin}` and `{PRFWithin}` for
`cbcFixedBlockMAC.SUFCMA` (with `0 < n → 0 < ℓ n`), with no encoded TM/Word-RAM running-time or
`#5285` description-size certificate (`#4088`, `#5285`, `#5293`). -/
theorem cbcFixedBlockMAC_sufCma_succWithin_of_reduction_within
    (ℓ : ℕ → ℕ) (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hpos : ∀ n, 0 < n → 0 < ℓ n)
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query : List Bool, query.length = key.length →
      (family key query).length = key.length)
    {TargetResource PRFResource : Type*}
    {TargetWithin : ℕ → TargetResource → Forger → Prop}
    {PRFWithin : ℕ → PRFResource → OracleDistinguisher → Prop}
    {ε_prf : ℕ → PRFResource → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame id family B n))
      (fun B n => ProbComp.eval (prfIdealGame id id B n))
      PRFWithin ε_prf)
    (mapRes : ℕ → TargetResource → PRFResource)
    (q : ℕ → TargetResource → ℕ)
    (hq : ∀ n r adversary, TargetWithin n r adversary → (adversary n []).IsQueryBounded (q n r))
    (hwithin : ∀ n r adversary, TargetWithin n r adversary →
      PRFWithin n (mapRes n r) (cbcFixedBlockMacToPrfDistinguisher ℓ adversary)) :
    Game.SuccWithin
      (fun adversary n =>
        ProbComp.eval ((cbcFixedBlockMAC ℓ hℓ family hpoly).sufCmaGame adversary n))
      TargetWithin
      (fun n r =>
        ε_prf n (mapRes n r) +
          ((q n r : ℝ≥0) + 1) ^ 2 * (ℓ n : ℝ≥0) ^ 2 / (2 * 2 ^ n) + (1 : ℝ≥0) / 2 ^ n) := by
  intro n r adversary hw
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact (Game.succProbability_le_one _).trans (by simp)
  · exact (succProbability_sufCmaGame_cbcFixedBlockMAC_le ℓ hℓ hpoly hlen adversary hn
      (hpos n hn) (hq n r adversary hw)).trans
      (add_le_add (add_le_add (hprf n (mapRes n r) _ (hwithin n r adversary hw)) le_rfl) le_rfl)

/-! ### Concrete `1`-query non-vacuity via the length-extension forger -/

/-- `cbcExtensionForger` makes at most `1` signing query. -/
theorem isQueryBounded_cbcExtensionForger (n : ℕ) : (cbcExtensionForger n []).IsQueryBounded 1 := by
  unfold cbcExtensionForger
  simp only [ProbOracleComp.IsQueryBounded, OracleComp.isCostBounded_map_iff]
  exact ProbOracleComp.IsQueryBounded.query _

/-- `cbcExtensionForger` achieves success probability `1` against unmodified zero-IV CBC-MAC at
every positive security parameter `n ≥ 1`. -/
theorem succProbability_cbcExtensionForger_eq_one
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query : List Bool, query.length = key.length →
      (family key query).length = key.length)
    {n : ℕ} (hn : 0 < n) :
    Game.succProbability
        (ProbComp.eval
          (macSufCmaGameOn (lpBlockValid (fun _ => 2)) (cbcMacFamily family)
            cbcExtensionForger n)) = 1 := by
  rw [eval_macSufCmaGameOn_cbcMacFamily_cbcExtensionForger hlen hn]
  simp [Game.succProbability]

/-- General concrete non-vacuity: unmodified zero-IV CBC-MAC on `2`-block domains fails
`Game.SuccWithin Within ε` for every admissibility predicate `Within` admitting
`cbcExtensionForger` at some `n ≥ 1` and `r` where `ε n r < 1`. -/
theorem not_succWithin_cbcMacFamily_of_within
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query : List Bool, query.length = key.length →
      (family key query).length = key.length)
    {Resource : Type*} {Within : ℕ → Resource → Forger → Prop} {ε : ℕ → Resource → ℝ≥0}
    (hw : ∃ n ≥ 1, ∃ r, Within n r cbcExtensionForger ∧ ε n r < 1) :
    ¬ Game.SuccWithin
      (fun adversary n =>
        ProbComp.eval
          (macSufCmaGameOn (lpBlockValid (fun _ => 2)) (cbcMacFamily family) adversary n))
      Within ε := by
  intro hsec
  obtain ⟨n, hn, r, hwr, hlt⟩ := hw
  have hle1 := hsec n r cbcExtensionForger hwr
  rw [succProbability_cbcExtensionForger_eq_one hlen hn] at hle1
  exact not_lt_of_ge hle1 hlt

/-- Query-bounded non-vacuity: unmodified zero-IV CBC-MAC fails `Game.SuccWithin Game.WithinQueries`
for every concrete bound `ε` strictly below `1` at some `n ≥ 1` and `q ≥ 1`. -/
theorem not_succWithin_cbcMacFamily_queries
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query : List Bool, query.length = key.length →
      (family key query).length = key.length)
    {ε : ℕ → ℕ → ℝ≥0} (hq : ∃ n ≥ 1, ∃ q ≥ 1, ε n q < 1) :
    ¬ Game.SuccWithin
      (fun adversary n =>
        ProbComp.eval
          (macSufCmaGameOn (lpBlockValid (fun _ => 2)) (cbcMacFamily family) adversary n))
      Game.WithinQueries ε :=
  let ⟨n, hn1, q, hq1, hlt⟩ := hq
  not_succWithin_cbcMacFamily_of_within hlen
    ⟨n, hn1, q, (isQueryBounded_cbcExtensionForger n).mono hq1, hlt⟩

end Cslib.Crypto
