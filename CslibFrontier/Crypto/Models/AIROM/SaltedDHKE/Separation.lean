/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedDHKE.Security
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith

/-!
# Salted vs. Unsalted `AI-ROM` Separation for Hashed-Diffie-Hellman Key Exchange

This module constructs a zero-RO-query preprocessing lookup-table adversary against unsalted
(`Salt = Unit`) hashed-Diffie-Hellman key exchange (`K = H((), x * g, y * g, (x * y) * g)`).
Whenever `|G x G -> R| <= 2 ^ S`, the adversary stores the full session-key table
`(u, v) |-> H((), (u, v), dh u v)` in `S` bits of advice and distinguishes the real key from a
uniform key with exact advantage `1 - 1 / |R|` using zero online random-oracle queries.

Instantiating with `G = ZMod 3`, `g = 1`, `R = Bool`, `S = 9`, `T = 0`, and `Salt = BitString 20`
yields a concrete separation witness (`>= 1 / 2` unsalted vs. `< 1 / 4` salted). Closed
non-vacuity `private example`s confirm both:

* a positive-query (`T = 1`) adversary on `G = ZMod 5`, `Salt = BitString 20`, `S = 9`, `P = 2048`
  whose conditional CDH-form `AI-ROM` bound yields RHS `< 1`; and
* the zero-query asymptotic corollary without any `|Salt n|` lower bound (`Salt n = Unit`).
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Zero-RO-Query Unsalted Lookup-Table Attack -/

private noncomputable def unsaltedDhkeEmb {G R : Type} [Fintype G] [Fintype R] [DecidableEq G]
    {S : ℕ} (hS : Fintype.card (G × G → R) ≤ 2 ^ S) :
    (G × G → R) ↪ BitString S :=
  open scoped Classical in
  Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa [BitString] using hS))

private noncomputable def unsaltedDhkeTable {G R : Type} [AddCommGroup G] [DecidableEq G]
    (q : ℕ) [NeZero q] [Module (ZMod q) G] (g : G) (H : SaltedDhkeDomain Unit G → R) :
    G × G → R :=
  open scoped Classical in
  fun uv =>
    if h : ∃ x y : ZMod q, x • g = uv.1 ∧ y • g = uv.2 then
      H ((), uv, (h.choose * h.choose_spec.choose) • g)
    else H ((), uv, 0)

private theorem unsaltedDhkeTable_apply {G R : Type} [AddCommGroup G] [DecidableEq G]
    {q : ℕ} [NeZero q] [Module (ZMod q) G] (g : G)
    (H : SaltedDhkeDomain Unit G → R) (x y : ZMod q) :
    unsaltedDhkeTable q g H (x • g, y • g) = saltedDhkeKey g H () x y := by
  have hex : ∃ x' y' : ZMod q, x' • g = x • g ∧ y' • g = y • g := ⟨x, y, rfl, rfl⟩
  unfold unsaltedDhkeTable saltedDhkeKey
  rw [dite_eq_left hex]
  obtain ⟨hx, hy⟩ := hex.choose_spec.choose_spec
  have hdh : (hex.choose * hex.choose_spec.choose) • g = (x * y) • g := by
    calc (hex.choose * hex.choose_spec.choose) • g
        = hex.choose • (hex.choose_spec.choose • g) := mul_smul _ _ _
      _ = hex.choose • (y • g) := by rw [hy]
      _ = (y * hex.choose) • g := by rw [← mul_smul, mul_comm]
      _ = y • (hex.choose • g) := mul_smul _ _ _
      _ = y • (x • g) := by rw [hx]
      _ = (x * y) • g := by rw [← mul_smul, mul_comm]
  exact congrArg (fun z : G => H ((), (x • g, y • g), z)) hdh

/-- Zero-RO-query preprocessing adversary against unsalted (`Salt = Unit`) hashed-DH key exchange:
when `|G x G -> R| <= 2 ^ S`, `preprocess H` encodes the session-key lookup table
`(x * g, y * g) |-> H((), (x * g, y * g), (x * y) * g)` into `S` advice bits. Online, it decodes
the table and outputs `decide (k = table (u, v))` without querying the random oracle. -/
public noncomputable def unsaltedDhkeTableAdversary {G R : Type}
    [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype R] [Nonempty R] [DecidableEq R]
    (q : ℕ) [NeZero q] [Module (ZMod q) G] (g : G) {S : ℕ}
    (hS : Fintype.card (G × G → R) ≤ 2 ^ S) :
    AIROMAdversary (SaltedDhkeDomain Unit G) R S (SaltedDhkeChallenge Unit G R) Bool where
  preprocess H := unsaltedDhkeEmb hS (unsaltedDhkeTable q g H)
  online σ c :=
    let table := Function.invFun (unsaltedDhkeEmb hS) σ
    match c with
    | ((_, u, v), k) => pure (decide (k = table (u, v)))

/-- `unsaltedDhkeTableAdversary` makes zero online random-oracle queries. -/
public theorem isQueryBounded_unsaltedDhkeTableAdversary {G R : Type}
    [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype R] [Nonempty R] [DecidableEq R]
    (q : ℕ) [NeZero q] [Module (ZMod q) G] (g : G) {S : ℕ}
    (hS : Fintype.card (G × G → R) ≤ 2 ^ S) :
    (unsaltedDhkeTableAdversary q g hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 0

private theorem prob_unsaltedDhkeReal_eq_one {G R : Type}
    [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Fintype R] [Nonempty R] [DecidableEq R]
    (q : ℕ) [NeZero q] [Module (ZMod q) G] (g : G) {S : ℕ}
    (hS : Fintype.card (G × G → R) ≤ 2 ^ S) :
    Pr[saltedDhkeRealGame (Salt := Unit) q g (unsaltedDhkeTableAdversary q g hS)] = 1 := by
  rw [saltedDhkeRealGame, airomGame, Probability.PMF.bind_apply_toReal]
  have hH (H : SaltedDhkeDomain Unit G → R) :
      Pr[(saltedDhkeRealExp (Salt := Unit) q g
        ((unsaltedDhkeTableAdversary q g hS).online
          ((unsaltedDhkeTableAdversary q g hS).preprocess H))).run
        fun pt => pure (H pt)] = 1 := by
    rw [eval_saltedDhkeRealExp_run]
    simp_rw [Probability.PMF.bind_apply_toReal]
    have hterm (x y : ZMod q) :
        Pr[((unsaltedDhkeTableAdversary q g hS).online
          ((unsaltedDhkeTableAdversary q g hS).preprocess H)
          (((), x • g, y • g), saltedDhkeKey g H () x y)).run fun pt => pure (H pt)] = 1 := by
      unfold unsaltedDhkeTableAdversary
      dsimp only
      rw [Function.leftInverse_invFun (unsaltedDhkeEmb hS).injective,
        unsaltedDhkeTable_apply g H x y]
      simp [run_pure, ProbComp.eval_pure]
    simp_rw [hterm, mul_one,
      show ∑ y : ZMod q, (PMF.uniformOfFintype (ZMod q) y).toReal = 1 from
        Probability.PMF.sum_toReal _, mul_one,
      show ∑ x : ZMod q, (PMF.uniformOfFintype (ZMod q) x).toReal = 1 from
        Probability.PMF.sum_toReal _, mul_one]
    exact Probability.PMF.sum_toReal _
  simp_rw [hH, mul_one]
  exact Probability.PMF.sum_toReal _

private theorem prob_unsaltedDhkeIdeal_eq {G R : Type}
    [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Fintype R] [Nonempty R] [DecidableEq R]
    (q : ℕ) [NeZero q] [Module (ZMod q) G] (g : G) {S : ℕ}
    (hS : Fintype.card (G × G → R) ≤ 2 ^ S) :
    Pr[saltedDhkeIdealGame (Salt := Unit) q g (unsaltedDhkeTableAdversary q g hS)] =
      1 / (Fintype.card R : ℝ) := by
  rw [saltedDhkeIdealGame, airomGame, Probability.PMF.bind_apply_toReal]
  have hH (H : SaltedDhkeDomain Unit G → R) :
      Pr[(saltedDhkeIdealExp (Salt := Unit) q g
        ((unsaltedDhkeTableAdversary q g hS).online
          ((unsaltedDhkeTableAdversary q g hS).preprocess H))).run fun pt => pure (H pt)] =
        1 / (Fintype.card R : ℝ) := by
    rw [eval_saltedDhkeIdealExp_run]
    simp_rw [Probability.PMF.bind_apply_toReal]
    have hkey (x y : ZMod q) :
        ∑ k : R, (PMF.uniformOfFintype R k).toReal *
          Pr[((unsaltedDhkeTableAdversary q g hS).online
            ((unsaltedDhkeTableAdversary q g hS).preprocess H)
            (((), x • g, y • g), k)).run fun pt => pure (H pt)] =
          1 / (Fintype.card R : ℝ) := by
      unfold unsaltedDhkeTableAdversary
      dsimp only
      rw [Function.leftInverse_invFun (unsaltedDhkeEmb hS).injective]
      simp_rw [unsaltedDhkeTable_apply g H x y, run_pure, ProbComp.eval_pure,
        Probability.PMF.uniformOfFintype_apply_toReal, PMF.pure_apply]
      rw [Finset.sum_eq_single (saltedDhkeKey g H () x y)]
      · simp [one_div]
      · intro k _ hk
        simp [hk]
      · intro habs
        exact (habs (Finset.mem_univ _)).elim
    simp_rw [hkey, ← Finset.sum_mul,
      show ∑ y : ZMod q, (PMF.uniformOfFintype (ZMod q) y).toReal = 1 from
        Probability.PMF.sum_toReal _, one_mul]
    rw [show ∑ a : Unit, (PMF.uniformOfFintype Unit a).toReal = 1 from
        Probability.PMF.sum_toReal _, one_mul]
  simp_rw [hH, ← Finset.sum_mul]
  rw [Probability.PMF.sum_toReal, one_mul]

/-- **Exact Unsalted Lookup-Table Attack Advantage.** When `|G x G -> R| <= 2 ^ S`,
`unsaltedDhkeTableAdversary` distinguishes the real unsalted hashed-DH session key from a uniform
key in zero online oracle queries with advantage `1 - 1 / |R|`. -/
public theorem advantage_unsaltedDhkeTableAdversary_eq {G R : Type}
    [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Fintype R] [Nonempty R] [DecidableEq R]
    (q : ℕ) [NeZero q] [Module (ZMod q) G] (g : G) {S : ℕ}
    (hS : Fintype.card (G × G → R) ≤ 2 ^ S) :
    (Game.advantage
      (saltedDhkeRealGame (Salt := Unit) q g (unsaltedDhkeTableAdversary q g hS))
      (saltedDhkeIdealGame (Salt := Unit) q g (unsaltedDhkeTableAdversary q g hS)) : ℝ) =
      1 - 1 / (Fintype.card R : ℝ) := by
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
    prob_unsaltedDhkeReal_eq_one q g hS, prob_unsaltedDhkeIdeal_eq q g hS]
  have hle : 1 / (Fintype.card R : ℝ) ≤ 1 :=
    (div_le_one (by exact_mod_cast Fintype.card_pos (α := R))).mpr
      (by exact_mod_cast Fintype.card_pos (α := R))
  exact abs_of_nonneg (sub_nonneg.mpr hle)

/-! ### Concrete Separation Witness -/

/-- **Salted vs. Unsalted Hashed-DH Separation Witness.**
On `G = ZMod 3`, `g = 1`, `R = Bool`, `S = 9`, and `T = 0` online random-oracle queries: the
unsalted (`Salt = Unit`) scheme is distinguished with advantage at least `1 / 2` by
`unsaltedDhkeTableAdversary 3 1`, whereas every `(9, 0)`-`AI-ROM` adversary against the salted
scheme with `Salt = BitString 20` has advantage strictly below `1 / 4`. -/
public theorem salted_vs_unsalted_dhke_separation :
    (∃ (hS : Fintype.card (ZMod 3 × ZMod 3 → Bool) ≤ 2 ^ 9),
      (unsaltedDhkeTableAdversary (G := ZMod 3) (R := Bool) 3 1 hS).IsQueryBounded 0 ∧
      (1 / 2 : ℝ) ≤ (Game.advantage
        (saltedDhkeRealGame (Salt := Unit) 3 (1 : ZMod 3)
          (unsaltedDhkeTableAdversary 3 1 hS))
        (saltedDhkeIdealGame (Salt := Unit) 3 (1 : ZMod 3)
          (unsaltedDhkeTableAdversary 3 1 hS)) : ℝ)) ∧
    (∀ (A : AIROMAdversary (SaltedDhkeDomain (BitString 20) (ZMod 3)) Bool 9
        (SaltedDhkeChallenge (BitString 20) (ZMod 3) Bool) Bool),
      A.IsQueryBounded 0 →
      (Game.advantage
        (saltedDhkeRealGame 3 (1 : ZMod 3) A)
        (saltedDhkeIdealGame 3 (1 : ZMod 3) A) : ℝ) < 1 / 4) := by
  have hg : Function.Injective fun c : ZMod 3 => c • (1 : ZMod 3) := by
    intro a b h
    simpa using h
  constructor
  · have hS : Fintype.card (ZMod 3 × ZMod 3 → Bool) ≤ 2 ^ 9 := by
      simp [Fintype.card_prod, ZMod.card]
    refine ⟨hS, isQueryBounded_unsaltedDhkeTableAdversary 3 1 hS, ?_⟩
    rw [advantage_unsaltedDhkeTableAdversary_eq 3 1 hS]
    norm_num
  · intro A hA
    have h := airom_saltedDhke_le_zero_query (1 : ZMod 3) hg A hA (P := 2048) (by norm_num)
      (slack := 4) (by norm_num)
    have hS_card : Fintype.card (BitString 20) = 2 ^ 20 := by simp [BitString]
    have hlog : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
      rw [Real.rpow_neg zero_le_two]
      norm_num
    rw [hS_card, h2pow] at h
    norm_num at h
    rw [Game.coe_advantage]
    rw [NNReal.dist_eq] at h
    linarith

/-! ### Closed Non-Vacuity Examples -/

private example :
    let A : AIROMAdversary (SaltedDhkeDomain (BitString 20) (ZMod 5)) Bool 9
        (SaltedDhkeChallenge (BitString 20) (ZMod 5) Bool) Bool := {
      preprocess := fun _ _ => false
      online := fun _ ((a, u, v), k) =>
        ProbOracleComp.query (a, (u, v), (0 : ZMod 5)) >>= fun r => pure (decide (k = r))
    }
    A.IsQueryBounded 1 ∧
    (∀ c, (saltedDhkeToCdh 1 (A.online fun _ => false) c).IsQueryBounded 1) ∧
    (Game.advantage
      (saltedDhkeRealGame 5 (1 : ZMod 5) A)
      (saltedDhkeIdealGame 5 (1 : ZMod 5) A) : ℝ) < 1 := by
  intro A
  have hA : A.IsQueryBounded 1 := AIROMAdversary.isQueryBounded_of_forall fun _ c => by
    rcases c with ⟨⟨a, u, v⟩, k⟩
    exact (IsQueryBounded.query (a, (u, v), (0 : ZMod 5))).bind (m := 0) fun _ => .pure _ 0
  have hg : Function.Injective fun c : ZMod 5 => c • (1 : ZMod 5) := by
    intro a b h
    simpa using h
  refine ⟨hA, isQueryBounded_saltedDhkeToCdh (hA.online_bounded _), ?_⟩
  have hCdh : ∀ (O : BitFixingOracle (SaltedDhkeDomain (BitString 20) (ZMod 5)) Bool 2048)
      (σ : BitString 9),
      (Game.succProbability
        (evalAgainstOracle O.toPMF
          (saltedDhkeCdhExperiment 5 (1 : ZMod 5) (saltedDhkeToCdh 1 (A.online σ)))) : ℝ) ≤
        9 / 25 := by
    intro O σ
    rw [evalAgainstOracle, Game.coe_succProbability, Probability.PMF.bind_apply_toReal]
    have hH (H : SaltedDhkeDomain (BitString 20) (ZMod 5) → Bool) :
        Pr[(saltedDhkeCdhExperiment 5 (1 : ZMod 5) (saltedDhkeToCdh 1 (A.online σ))).run
          fun pt => pure (H pt)] = 9 / 25 := by
      rw [eval_saltedDhkeCdhExperiment_run]
      have hbody (a : BitString 20) (x y : ZMod 5) :
          Pr[(saltedDhkeToCdh 1 (A.online σ) (a, x • (1 : ZMod 5), y • (1 : ZMod 5))).run
            (fun pt => pure (H pt)) >>= fun z => pure (decide (z = (x * y) • (1 : ZMod 5)))] =
            if (0 : ZMod 5) = x * y then 1 else 0 := by
        simp only [saltedDhkeToCdh, A, run_bind, run_sample, run_pure, run_simulateState,
          runState_bind, runState_query, runState_pure, StateT.run_bind, StateT.run_pure,
          ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, bind_assoc, pure_bind]
        simp only [StateT.run, run_map, run_query, map_pure, ProbComp.eval_pure,
          PMF.pure_bind, PMF.bind_const, List.nil_append, List.getD_eq_getElem?_getD,
          Fin.val_eq_zero, List.getElem?_cons_zero, Option.getD_some, smul_eq_mul, mul_one]
        by_cases hxy : (0 : ZMod 5) = x * y <;> simp [hxy]
      simp_rw [Probability.PMF.bind_apply_toReal, hbody,
        Probability.PMF.uniformOfFintype_apply_toReal, ← Finset.mul_sum]
      have hcnt :
          ∑ x : ZMod 5, ∑ y : ZMod 5, (if (0 : ZMod 5) = x * y then (1 : ℝ) else 0) = 9 := by
        have hnat : (∑ x : ZMod 5, ∑ y : ZMod 5, if (0 : ZMod 5) = x * y then (1 : ℕ) else 0) =
            9 := by decide
        exact_mod_cast hnat
      simp_rw [hcnt, Finset.sum_const, nsmul_eq_mul, ZMod.card, Finset.card_univ, Nat.cast_ofNat]
      norm_num
    simp_rw [hH, ← Finset.sum_mul]
    rw [Probability.PMF.sum_toReal, one_mul]
  have h := airom_saltedDhke_le_cdh_of_le (1 : ZMod 5) hg A hA (P := 2048) (by norm_num)
    (slack := 4) (by norm_num) hCdh
  have hS_card : Fintype.card (BitString 20) = 2 ^ 20 := by simp [BitString]
  have hlog : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  rw [hS_card, h2pow] at h
  norm_num at h
  rw [Game.coe_advantage]
  rw [NNReal.dist_eq] at h
  linarith

private example
    (A : ∀ n, AIROMAdversary (SaltedDhkeDomain Unit (ZMod (2 ^ n))) Bool n
      (SaltedDhkeChallenge Unit (ZMod (2 ^ n)) Bool) Bool)
    (hA : ∀ n, (A n).IsQueryBounded 0) :
    Negligible (fun n =>
      Game.advantage
        (saltedDhkeRealGame (2 ^ n) (1 : ZMod (2 ^ n)) (A n))
        (saltedDhkeIdealGame (2 ^ n) (1 : ZMod (2 ^ n)) (A n))) := by
  refine negligible_airom_saltedDhke_of_hit_le (fun n => (1 : ZMod (2 ^ n)))
    (.of_forall fun n a b h => by simpa using h)
    (by fun_prop)
    ?_
    (ε := fun _ _ => 0) (fun _ => by negligible)
    A (.of_forall hA)
    fun _ => .of_forall fun n O σ => NNReal.coe_le_coe.mp ?_
  · have hle : ∀ᶠ n : ℕ in Filter.atTop,
        (((n : ℝ≥0) / ((Fintype.card Unit : ℝ≥0) * ((2 ^ n : ℕ) : ℝ≥0) ^ 2)) : ℝ) ≤
        (n : ℝ) / (2 : ℝ) ^ n := by
      filter_upwards with n
      simp only [Fintype.card_unique, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat,
        NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat, NNReal.coe_one, one_mul]
      have hpow : (2 : ℝ) ^ n ≤ ((2 : ℝ) ^ n) ^ 2 := by
        nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := n)]
      gcongr
    negligible eventually hle
  · rw [bfromGame_eq]
    simpa using saltedDhkeHit_le_mul_cdh (q := 2 ^ n) (1 : ZMod (2 ^ n)) O.toPMF
      ((A n).online σ) ((hA n).online_bounded σ)

end Cslib.Crypto.AIROM
