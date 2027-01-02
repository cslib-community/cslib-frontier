/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedSessionResump.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedSessionResump.TicketDefs
import CslibFrontier.Crypto.Models.AIROM.SaltedSessionResump.TicketSecrecy
import CslibFrontier.Crypto.Models.AIROM.SaltedSessionResump.ResumpSecurity
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Unsalted Preprocessing Attacks, Salted-vs-Unsalted Separation, and Non-Vacuity Witnesses

Constructs concrete zero-online-query preprocessing distinguishers against the unsalted
(`Salt = Unit`, `N = Unit`) stateless session-ticket encryption and cross-session resumption
experiments:

* `unsaltedTicketCpaAdversary`: stores the `|K|`-element valid `(body, tag)` image of
  `k_s |-> sealTicket () k_s H () 0` in `S >= 2^n * 2^n` advice bits, achieving `IND$-CPA`
  advantage at least `1 - |K| / 2^(2n)`.
* `unsaltedResumpAdversary`: stores the `|K| * 2^n`-element valid `(body, tag)` table
  `{ (c, H ((), .ticketTag k_s () c)) }` in `S >= 2^n * 2^n` advice bits, achieving resumption
  `IND$` advantage at least `1 - |K| / 2^n`.

Combining these with `airom_ticketCpa_le` and `airom_resump_sqrt_le` yields ceteris paribus
salted-vs-unsalted separation witnesses (`>= 1 / 2` for `Salt = Unit` vs `< 1 / 4` for
`Salt = BitString 32`, holding all other parameters identical), alongside closed `T = 1`
non-vacuity and asymptotic instantiation witnesses.
-/

namespace Cslib.Crypto.AIROM.SaltedSessionResump

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Shared `airomGame` Averaging and `SessionTicket Unit` Counting Helpers -/

private theorem airomGame_prob_eq_one_of_forall {D R : Type} {S : ℕ} {I O : Type}
    [Fintype D] [Fintype R] [Nonempty R] {inst : DecidableEq D}
    (exp : (I → ProbOracleComp (fun _ : D => R) O) → ProbOracleComp (fun _ : D => R) Bool)
    (A : AIROMAdversary D R S I O)
    (hinner : ∀ H : D → R, Pr[(exp (A.online (A.preprocess H))).run fun x => pure (H x)] = 1) :
    Pr[@airomGame D R I O _ inst _ _ S exp A] = 1 := by
  classical
  refine (congrArg (fun g : Game => (g.succProbability : ℝ))
    (airomGame_congr_decEq inst inferInstance exp A)).trans ?_
  rw [airomGame, Game.coe_succProbability, Probability.PMF.bind_apply_toReal]
  simp_rw [hinner, mul_one]
  exact Probability.PMF.sum_toReal _

private theorem airomGame_prob_le_of_forall {D R : Type} {S : ℕ} {I O : Type}
    [Fintype D] [Fintype R] [Nonempty R] {inst : DecidableEq D}
    (exp : (I → ProbOracleComp (fun _ : D => R) O) → ProbOracleComp (fun _ : D => R) Bool)
    (A : AIROMAdversary D R S I O) {c : ℝ}
    (hinner : ∀ H : D → R, Pr[(exp (A.online (A.preprocess H))).run fun x => pure (H x)] ≤ c) :
    Pr[@airomGame D R I O _ inst _ _ S exp A] ≤ c := by
  classical
  refine (congrArg (fun g : Game => (g.succProbability : ℝ))
    (airomGame_congr_decEq inst inferInstance exp A)).trans_le ?_
  rw [airomGame, Game.coe_succProbability, Probability.PMF.bind_apply_toReal]
  exact (Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left (hinner H)
    ENNReal.toReal_nonneg).trans_eq (by rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul])

private theorem card_sessionTicket_unit (n : ℕ) :
    Fintype.card (SessionTicket Unit n) = 2 ^ n * 2 ^ n := by
  rw [Fintype.card_congr (SessionTicket.equivProd Unit n), Fintype.card_prod,
    Fintype.card_prod, Fintype.card_unique, one_mul]
  simp [BitString]

private theorem sum_pure_sessionTicket_unit {n : ℕ} (f : BitString n × BitString n → Bool) :
    ∑ tk : SessionTicket Unit n, ((PMF.pure (f (tk.body, tk.tag))) true).toReal =
      ((Finset.univ.filter fun tk : SessionTicket Unit n => f (tk.body, tk.tag) = true).card :
        ℝ) := by
  simp [PMF.pure_apply, apply_ite ENNReal.toReal]

/-! ### Unsalted Ticket `IND$-CPA` Separation -/

private noncomputable def unsaltedPairEmb (n : ℕ) {S : ℕ}
    (hS : 2 ^ n * 2 ^ n ≤ S) : (BitString n × BitString n → Bool) ↪ BitString S :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_prod]
    have hc : Fintype.card (BitString n) = 2 ^ n := by simp [BitString]
    rw [hc]
    simpa [BitString] using Nat.pow_le_pow_right two_pos hS))

private noncomputable def unsaltedTicketTable {K RNonce : Type} [Fintype K] {n : ℕ}
    (H : ResumpDomain Unit K Unit RNonce n → BitString n) :
    BitString n × BitString n → Bool :=
  fun p => decide (∃ k_s : K,
    (sealTicket () k_s H () 0).body = p.1 ∧ (sealTicket () k_s H () 0).tag = p.2)

/-- Zero-RO-query preprocessing distinguisher against unsalted (`Salt = Unit, N = Unit`) ticket
`IND$-CPA`. -/
public noncomputable def unsaltedTicketCpaAdversary {K RNonce : Type} [Fintype K] {n S : ℕ}
    (hS : 2 ^ n * 2 ^ n ≤ S) :
    AIROMAdversary (ResumpDomain Unit K Unit RNonce n) (BitString n) S
      (Unit × Option (Unit × SessionTicket Unit n)) ((BitString n × Unit) ⊕ Bool) where
  preprocess H := unsaltedPairEmb n hS (unsaltedTicketTable H)
  online σ c :=
    match c.2 with
    | none => pure (.inl (0, ()))
    | some (_, tk) =>
      pure (.inr (Function.invFun (unsaltedPairEmb n hS) σ (tk.body, tk.tag)))

/-- `unsaltedTicketCpaAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedTicketCpaAdversary {K RNonce : Type} [Fintype K]
    {n S : ℕ} (hS : 2 ^ n * 2 ^ n ≤ S) :
    (unsaltedTicketCpaAdversary (K := K) (RNonce := RNonce) hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ c => by
    dsimp only [unsaltedTicketCpaAdversary]
    cases c.2 with
    | none => exact OracleComp.IsCostBounded.pure _ 0
    | some p => exact OracleComp.IsCostBounded.pure _ 0

private theorem prob_unsaltedTicketCpaReal_eq_one {K RNonce : Type}
    [Fintype K] [Nonempty K] [Fintype RNonce] {n S : ℕ} (hS : 2 ^ n * 2 ^ n ≤ S) :
    Pr[ticketCpaRealGame 1 (unsaltedTicketCpaAdversary (K := K) (RNonce := RNonce) hS)] = 1 := by
  rw [ticketCpaRealGame]
  exact airomGame_prob_eq_one_of_forall (ticketCpaRealExp 1)
    (unsaltedTicketCpaAdversary (K := K) (RNonce := RNonce) hS) fun H => by
    have hmem (k_s : K) : true = unsaltedTicketTable H
        ((sealTicket () k_s H () 0).body, (sealTicket () k_s H () 0).tag) :=
      (decide_eq_true ⟨k_s, rfl, rfl⟩).symm
    have hK_ne : (Fintype.card K : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := K)
    unfold ticketCpaRealExp ticketCcaRealExp ticketCcaRealLoop embedTicketCpaOnline
      unsaltedTicketCpaAdversary
    simp only [Option.bind_none, run_bind, run_sample, run_sealTicketM, bind_assoc, pure_bind]
    simp only [ticketCcaRealLoop, Option.bind_some, run_pure, pure_bind]
    rw [Function.leftInverse_invFun (unsaltedPairEmb n hS).injective (unsaltedTicketTable H),
      ProbComp.probability_bind]
    simp only [ProbComp.eval_uniform, Probability.PMF.uniformOfFintype_apply_toReal,
      Fintype.card_unique, Nat.cast_one, inv_one, one_mul, Finset.univ_unique,
      PUnit.default_eq_unit, Finset.sum_singleton, ProbComp.eval_bind, ProbComp.eval_pure]
    simp_rw [Probability.PMF.uniformOfFintype_bind_apply_toReal]
    simp only [Fintype.card_unique, Nat.cast_one, Finset.univ_unique,
      PUnit.default_eq_unit, ← hmem, PMF.pure_apply, ite_true,
      ENNReal.toReal_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Finset.card_singleton, mul_one, div_one, div_self hK_ne]

private theorem prob_unsaltedTicketCpaIdeal_le {K RNonce : Type}
    [Fintype K] [Fintype RNonce] {n S : ℕ} (hS : 2 ^ n * 2 ^ n ≤ S) :
    Pr[ticketCpaIdealGame 1 (unsaltedTicketCpaAdversary (K := K) (RNonce := RNonce) hS)] ≤
      (Fintype.card K : ℝ) / ((2 ^ n : ℝ) * (2 ^ n : ℝ)) := by
  rw [ticketCpaIdealGame]
  exact airomGame_prob_le_of_forall (ticketCpaIdealExp 1)
    (unsaltedTicketCpaAdversary (K := K) (RNonce := RNonce) hS) fun H => by
    have hcard_img : ((Finset.univ.filter fun tk : SessionTicket Unit n =>
        unsaltedTicketTable H (tk.body, tk.tag) = true).card : ℝ) ≤ (Fintype.card K : ℝ) := by
      have hsub : (Finset.univ.filter fun tk : SessionTicket Unit n =>
          unsaltedTicketTable H (tk.body, tk.tag) = true) ⊆
          Finset.univ.image fun k_s : K => sealTicket () k_s H () 0 := by
        intro tk hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, unsaltedTicketTable,
          decide_eq_true_eq] at hp
        obtain ⟨k_s, h1, h2⟩ := hp
        exact Finset.mem_image.mpr ⟨k_s, Finset.mem_univ k_s, by cases tk; subst h1; subst h2; rfl⟩
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
    unfold ticketCpaIdealExp ticketCcaIdealExp ticketCcaIdealLoop embedTicketCpaOnline
      unsaltedTicketCpaAdversary
    simp only [Option.bind_none, run_bind, run_sample, pure_bind]
    simp only [ticketCcaIdealLoop, Option.bind_some, run_pure, pure_bind]
    rw [Function.leftInverse_invFun (unsaltedPairEmb n hS).injective (unsaltedTicketTable H),
      ProbComp.probability_bind]
    simp only [ProbComp.eval_uniform, Probability.PMF.uniformOfFintype_apply_toReal,
      Fintype.card_unique, Nat.cast_one, inv_one, one_mul, Finset.univ_unique,
      PUnit.default_eq_unit, Finset.sum_singleton, ProbComp.eval_bind, ProbComp.eval_pure]
    rw [Probability.PMF.uniformOfFintype_bind_apply_toReal,
      sum_pure_sessionTicket_unit, card_sessionTicket_unit]
    push_cast
    exact div_le_div_of_nonneg_right hcard_img (by positivity)

/-- **Unsalted Ticket `IND$-CPA` Fixed-Advice Break.** -/
public theorem advantage_unsaltedTicketCpaAdversary_ge {K RNonce : Type}
    [Fintype K] [Nonempty K] [Fintype RNonce] {n S : ℕ} (hS : 2 ^ n * 2 ^ n ≤ S) :
    1 - (Fintype.card K : ℝ) / ((2 ^ n : ℝ) * (2 ^ n : ℝ)) ≤
      (Game.advantage
        (ticketCpaRealGame 1 (unsaltedTicketCpaAdversary (K := K) (RNonce := RNonce) hS))
        (ticketCpaIdealGame 1
          (unsaltedTicketCpaAdversary (K := K) (RNonce := RNonce) hS)) : ℝ) := by
  have hr := prob_unsaltedTicketCpaReal_eq_one (K := K) (RNonce := RNonce) hS
  have hi := prob_unsaltedTicketCpaIdeal_le (K := K) (RNonce := RNonce) hS
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability, hr]
  linarith [le_abs_self
    (1 - Pr[ticketCpaIdealGame 1 (unsaltedTicketCpaAdversary (K := K) (RNonce := RNonce) hS)])]

/-- **Salted vs. Unsalted Ticket `IND$-CPA` Separation Witness.** At `q = 1`, `n = 6`,
`K = BitString 6`, `N = Unit`, `RNonce = Unit`, `S = 4096`, `T = 0`: unsalted (`Salt = Unit`)
advantage is at least `1 / 2`, while salted (`Salt = BitString 32`) advantage is below `1 / 4`. -/
public theorem salted_vs_unsalted_ticketCpa_separation :
    (∃ (hS : 2 ^ 6 * 2 ^ 6 ≤ 4096),
      (unsaltedTicketCpaAdversary (K := BitString 6) (RNonce := Unit) hS).IsQueryBounded 0 ∧
      (1 / 2 : ℝ) ≤ (Game.advantage
        (ticketCpaRealGame 1 (unsaltedTicketCpaAdversary (K := BitString 6) (RNonce := Unit) hS))
        (ticketCpaIdealGame 1 (unsaltedTicketCpaAdversary (K := BitString 6) (RNonce := Unit) hS)) :
        ℝ)) ∧
    (∀ {State : Type} (A : AIROMAdversary (ResumpDomain (BitString 32) (BitString 6) Unit Unit 6)
        (BitString 6) 4096
        (BitString 32 × Option (State × SessionTicket Unit 6))
        ((BitString 6 × State) ⊕ Bool)),
      A.IsQueryBounded 0 →
      (Game.advantage (ticketCpaRealGame 1 A) (ticketCpaIdealGame 1 A) : ℝ) < 1 / 4) := by
  constructor
  · have hS : 2 ^ 6 * 2 ^ 6 ≤ 4096 := by norm_num
    refine ⟨hS, isQueryBounded_unsaltedTicketCpaAdversary hS, ?_⟩
    have h := advantage_unsaltedTicketCpaAdversary_ge (K := BitString 6) (RNonce := Unit) hS
    have hK : Fintype.card (BitString 6) = 64 := by simp [BitString]
    rw [hK] at h
    norm_num at h ⊢
    linarith
  · intro State A hA
    have h := airom_ticketCpa_le (q := 1) (P := 2 ^ 20) A hA (by norm_num) (slack := 6)
      (by norm_num)
    have hSalt : Fintype.card (BitString 32) = 2 ^ 32 := by simp [BitString]
    have hK : Fintype.card (BitString 6) = 64 := by simp [BitString]
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
    have h2pow : (2 : ℝ) ^ (-(6 : ℝ)) = 1 / 64 := by
      rw [Real.rpow_neg zero_le_two]
      norm_num
    have hch : Nat.choose 1 2 = 0 := by decide
    have hqT : (((1 + 1) * (0 + 2) : ℕ) : ℝ) = 4 := by norm_num
    rw [hSalt, hK, h2pow, hch, hqT] at h
    simp only [Nat.cast_zero, zero_div, add_zero] at h
    have hlog2_mul : 2 * Real.log 2 * ((4096 : ℝ) + 6) * 4 / ((2 ^ 20 : ℕ) : ℝ) ≤
        2 * 1 * ((4096 : ℝ) + 6) * 4 / ((2 ^ 20 : ℕ) : ℝ) := by
      gcongr
    have hnum : ((2 ^ 20 : ℕ) : ℝ) / ((2 ^ 32 : ℝ) * 64) +
        2 * 1 * ((4096 : ℝ) + 6) * 4 / ((2 ^ 20 : ℕ) : ℝ) + 1 / 64 < 1 / 4 := by
      norm_num
    linarith

/-! ### Unsalted Cross-Session Resumption `IND$` Separation -/

private noncomputable def unsaltedResumpTable {K RNonce : Type} [Fintype K] {n : ℕ}
    (H : ResumpDomain Unit K Unit RNonce n → BitString n) :
    BitString n × BitString n → Bool :=
  fun p => decide (∃ k_s : K, H ((), .ticketTag k_s () p.1) = p.2)

/-- Zero-RO-query preprocessing distinguisher against unsalted (`Salt = Unit, N = Unit`)
cross-session resumption `IND$`. -/
public noncomputable def unsaltedResumpAdversary {K RNonce : Type} [Fintype K] {n S : ℕ}
    (hS : 2 ^ n * 2 ^ n ≤ S) :
    ResumpAdversary Unit K Unit RNonce Unit n S where
  preprocess H := unsaltedPairEmb n hS (unsaltedResumpTable H)
  online σ c :=
    match c.2 with
    | none => pure (.query .issue ())
    | some (_, .issue tk) =>
      pure (.done (Function.invFun (unsaltedPairEmb n hS) σ (tk.body, tk.tag)))
    | some (_, .resume _) => pure (.done false)

/-- `unsaltedResumpAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedResumpAdversary {K RNonce : Type} [Fintype K]
    {n S : ℕ} (hS : 2 ^ n * 2 ^ n ≤ S) :
    (unsaltedResumpAdversary (K := K) (RNonce := RNonce) hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ c => by
    dsimp only [unsaltedResumpAdversary]
    cases c.2 with
    | none => exact OracleComp.IsCostBounded.pure _ 0
    | some p =>
      rcases p with ⟨_, tk | out⟩
      · exact OracleComp.IsCostBounded.pure _ 0
      · exact OracleComp.IsCostBounded.pure _ 0

private theorem prob_unsaltedResumpReal_eq_one {K RNonce : Type}
    [Fintype K] [Nonempty K] [Fintype RNonce] [Nonempty RNonce]
    {n S : ℕ} (hS : 2 ^ n * 2 ^ n ≤ S) :
    Pr[resumpRealGame 1 (unsaltedResumpAdversary (K := K) (RNonce := RNonce) hS)] = 1 := by
  rw [resumpRealGame]
  exact airomGame_prob_eq_one_of_forall (resumpRealExp 1)
    (unsaltedResumpAdversary (K := K) (RNonce := RNonce) hS) fun H => by
    have hmem (k_s : K) (rms : BitString n) : true = unsaltedResumpTable H
        ((sealTicket () k_s H () rms).body, (sealTicket () k_s H () rms).tag) :=
      (decide_eq_true ⟨k_s, rfl⟩).symm
    have hK_ne : (Fintype.card K : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := K)
    have hB_ne : (Fintype.card (BitString n) : ℝ) ≠ 0 := by
      have hc : Fintype.card (BitString n) = 2 ^ n := by simp [BitString]
      rw [hc]; positivity
    unfold resumpRealExp resumpRealLoop unsaltedResumpAdversary
    simp only [run_bind, run_sample, run_sealTicketM, bind_assoc, pure_bind]
    simp only [resumpRealLoop, run_pure, pure_bind]
    rw [Function.leftInverse_invFun (unsaltedPairEmb n hS).injective (unsaltedResumpTable H),
      ProbComp.probability_bind]
    simp only [ProbComp.eval_uniform, Probability.PMF.uniformOfFintype_apply_toReal,
      Fintype.card_unique, Nat.cast_one, inv_one, one_mul, Finset.univ_unique,
      PUnit.default_eq_unit, Finset.sum_singleton, ProbComp.eval_bind, ProbComp.eval_pure]
    simp_rw [Probability.PMF.uniformOfFintype_bind_apply_toReal]
    simp only [Fintype.card_unique, Nat.cast_one, Finset.univ_unique,
      PUnit.default_eq_unit, ← hmem, PMF.pure_apply, ite_true,
      ENNReal.toReal_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Finset.card_singleton, mul_one, div_one]
    rw [div_self hB_ne, mul_one, div_self hK_ne]

private theorem prob_unsaltedResumpIdeal_le {K RNonce : Type}
    [Fintype K] [Fintype RNonce] [Nonempty RNonce]
    {n S : ℕ} (hS : 2 ^ n * 2 ^ n ≤ S) :
    Pr[resumpIdealGame 1 (unsaltedResumpAdversary (K := K) (RNonce := RNonce) hS)] ≤
      (Fintype.card K : ℝ) / (2 ^ n : ℝ) := by
  rw [resumpIdealGame]
  exact airomGame_prob_le_of_forall (resumpIdealExp 1)
    (unsaltedResumpAdversary (K := K) (RNonce := RNonce) hS) fun H => by
    have hcard_img : ((Finset.univ.filter fun tk : SessionTicket Unit n =>
        unsaltedResumpTable H (tk.body, tk.tag) = true).card : ℝ) ≤
        (Fintype.card K : ℝ) * (2 ^ n : ℝ) := by
      have hsub : (Finset.univ.filter fun tk : SessionTicket Unit n =>
          unsaltedResumpTable H (tk.body, tk.tag) = true) ⊆
          Finset.univ.image
            fun p : K × BitString n => ⟨(), p.2, H ((), .ticketTag p.1 () p.2)⟩ := by
        intro tk hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, unsaltedResumpTable,
          decide_eq_true_eq] at hp
        obtain ⟨k_s, hk⟩ := hp
        exact Finset.mem_image.mpr ⟨(k_s, tk.body), Finset.mem_univ _, by cases tk; simpa using hk⟩
      have hprod : Fintype.card (K × BitString n) = Fintype.card K * 2 ^ n := by
        rw [Fintype.card_prod]; simp [BitString]
      exact_mod_cast ((Finset.card_le_card hsub).trans Finset.card_image_le).trans_eq hprod
    unfold resumpIdealExp resumpIdealLoop unsaltedResumpAdversary
    simp only [run_bind, run_sample, pure_bind]
    simp only [resumpIdealLoop, run_pure, pure_bind]
    rw [Function.leftInverse_invFun (unsaltedPairEmb n hS).injective (unsaltedResumpTable H),
      ProbComp.probability_bind]
    simp only [ProbComp.eval_uniform, Probability.PMF.uniformOfFintype_apply_toReal,
      Fintype.card_unique, Nat.cast_one, inv_one, one_mul, Finset.univ_unique,
      PUnit.default_eq_unit, Finset.sum_singleton, ProbComp.eval_bind, ProbComp.eval_pure]
    rw [Probability.PMF.uniformOfFintype_bind_apply_toReal,
      sum_pure_sessionTicket_unit, card_sessionTicket_unit]
    push_cast
    exact (div_le_div_of_nonneg_right hcard_img (by positivity)).trans_eq
      (by field_simp [(by positivity : (2 : ℝ) ^ n ≠ 0)])

/-- **Unsalted Cross-Session Resumption `IND$` Fixed-Advice Break.** -/
public theorem advantage_unsaltedResumpAdversary_ge {K RNonce : Type}
    [Fintype K] [Nonempty K] [Fintype RNonce] [Nonempty RNonce]
    {n S : ℕ} (hS : 2 ^ n * 2 ^ n ≤ S) :
    1 - (Fintype.card K : ℝ) / (2 ^ n : ℝ) ≤
      (Game.advantage (resumpRealGame 1 (unsaltedResumpAdversary (K := K) (RNonce := RNonce) hS))
        (resumpIdealGame 1 (unsaltedResumpAdversary (K := K) (RNonce := RNonce) hS)) : ℝ) := by
  have hr := prob_unsaltedResumpReal_eq_one (K := K) (RNonce := RNonce) hS
  have hi := prob_unsaltedResumpIdeal_le (K := K) (RNonce := RNonce) hS
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability, hr]
  linarith [le_abs_self
    (1 - Pr[resumpIdealGame 1 (unsaltedResumpAdversary (K := K) (RNonce := RNonce) hS)])]

/-- **Salted vs. Unsalted Cross-Session Resumption `IND$` Separation Witness.** At `q = 1`, `n = 6`,
`K = BitString 4`, `N = Unit`, `RNonce = Unit`, `S = 4096`, `T = 0`: unsalted (`Salt = Unit`)
advantage is at least `1 / 2`, whereas salted (`Salt = BitString 32`) advantage is strictly below
`1 / 4`. -/
public theorem salted_vs_unsalted_resump_separation :
    (∃ (hS : 2 ^ 6 * 2 ^ 6 ≤ 4096),
      (unsaltedResumpAdversary (K := BitString 4) (RNonce := Unit) hS).IsQueryBounded 0 ∧
      (1 / 2 : ℝ) ≤ (Game.advantage
        (resumpRealGame 1 (unsaltedResumpAdversary (K := BitString 4) (RNonce := Unit) hS))
        (resumpIdealGame 1 (unsaltedResumpAdversary (K := BitString 4) (RNonce := Unit) hS)) :
        ℝ)) ∧
    (∀ {State : Type} (A : ResumpAdversary (BitString 32) (BitString 4) Unit Unit State 6 4096),
      A.IsQueryBounded 0 →
      (Game.advantage (resumpRealGame 1 A) (resumpIdealGame 1 A) : ℝ) < 1 / 4) := by
  constructor
  · have hS : 2 ^ 6 * 2 ^ 6 ≤ 4096 := by norm_num
    refine ⟨hS, isQueryBounded_unsaltedResumpAdversary hS, ?_⟩
    have h := advantage_unsaltedResumpAdversary_ge (K := BitString 4) (RNonce := Unit) hS
    have hK : Fintype.card (BitString 4) = 16 := by simp [BitString]
    rw [hK] at h
    norm_num at h ⊢
    linarith
  · intro State A hA
    have h := airom_resump_sqrt_le (q := 1) A hA (slack := 6) (by norm_num)
    have hSalt : Fintype.card (BitString 32) = 2 ^ 32 := by simp [BitString]
    have hK : Fintype.card (BitString 4) = 16 := by simp [BitString]
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
    have h2pow : (2 : ℝ) ^ (-(6 : ℝ)) = 1 / 64 := by
      rw [Real.rpow_neg zero_le_two]
      norm_num
    rw [hSalt, hK, h2pow] at h
    have hrad : (((4096 : ℝ) + 6) * (((1 + 1) * (0 + 3) : ℕ) : ℝ)) *
        (1 / ((2 ^ 32 : ℝ) * 16) + (1 : ℝ) / ((2 ^ 32 : ℝ) * 2 ^ 6)) ≤ (1 / 64 : ℝ) ^ 2 := by
      norm_num
    have hsq : (1 + 2 * Real.log 2) * Real.sqrt
        ((((4096 : ℝ) + 6) * (((1 + 1) * (0 + 3) : ℕ) : ℝ)) *
          (1 / ((2 ^ 32 : ℝ) * 16) + (1 : ℝ) / ((2 ^ 32 : ℝ) * 2 ^ 6))) ≤ 3 * (1 / 64) :=
      mul_le_mul (by linarith)
        ((Real.sqrt_le_sqrt hrad).trans_eq (Real.sqrt_sq (by norm_num)))
        (Real.sqrt_nonneg _) (by norm_num)
    simp only [Nat.cast_pow, Nat.cast_ofNat, mul_zero, zero_div,
      Nat.cast_zero, add_zero, zero_add] at h hsq
    norm_num at h hsq ⊢
    linarith

/-! ### Closed Non-Vacuity (`T = 1`) and Asymptotic Witnesses -/

private example :
    (Game.advantage
      (evalAgainstOracle (uniformOracle (ResumpDomain (Fin 4) (Fin 64) (Fin 64) (Fin 64) 8)
        (BitString 8)) (resumpRealExp 1 fun
          (c : Fin 4 × Option (Unit × ResumpReply (Fin 64) (Fin 64) 8)) =>
            ProbOracleComp.query (c.1, .tagRes 0 0 0) >>= fun _ => pure (.done true)))
      (evalAgainstOracle (uniformOracle (ResumpDomain (Fin 4) (Fin 64) (Fin 64) (Fin 64) 8)
        (BitString 8)) (resumpIdealExp 1 fun
          (c : Fin 4 × Option (Unit × ResumpReply (Fin 64) (Fin 64) 8)) =>
            ProbOracleComp.query (c.1, .tagRes 0 0 0) >>= fun _ => pure (.done true))) : ℝ) <
      1 / 4 := by
  have h := rom_resump_le (Salt := Fin 4) (K := Fin 64) (N := Fin 64) (RNonce := Fin 64)
    (State := Unit) (n := 8) (q := 1) (T := 1)
    (fun (c : Fin 4 × Option (Unit × ResumpReply (Fin 64) (Fin 64) 8)) =>
      ProbOracleComp.query (c.1, .tagRes 0 0 0) >>= fun _ => pure (.done true))
    (fun c => (IsQueryBounded.query _).bind fun _ => .pure _ 0)
  refine h.trans_lt (by
    simp only [Fintype.card_fin]
    norm_num)

private example :
    (Game.advantage
      (resumpRealGame (Salt := Fin 4) (K := Fin 64) (N := Fin 64) (RNonce := Fin 64)
        (State := Unit) (n := 8) 1
        ({ preprocess := fun _ i => i.elim0
           online := fun _ c =>
             ProbOracleComp.query (c.1, .tagRes 0 0 0) >>= fun _ => pure (.done false) } :
          ResumpAdversary (Fin 4) (Fin 64) (Fin 64) (Fin 64) Unit 8 0))
      (resumpIdealGame (Salt := Fin 4) (K := Fin 64) (N := Fin 64) (RNonce := Fin 64)
        (State := Unit) (n := 8) 1
        ({ preprocess := fun _ i => i.elim0
           online := fun _ c =>
             ProbOracleComp.query (c.1, .tagRes 0 0 0) >>= fun _ => pure (.done false) } :
          ResumpAdversary (Fin 4) (Fin 64) (Fin 64) (Fin 64) Unit 8 0)) : ℝ) < 1 / 4 := by
  have h := airom_resump_zero_advice_le (Salt := Fin 4) (K := Fin 64) (N := Fin 64)
    (RNonce := Fin 64) (State := Unit) (n := 8) (q := 1) (T := 1)
    ({ preprocess := fun _ i => i.elim0
       online := fun _ c =>
         ProbOracleComp.query (c.1, .tagRes 0 0 0) >>= fun _ => pure (.done false) } :
      ResumpAdversary (Fin 4) (Fin 64) (Fin 64) (Fin 64) Unit 8 0)
    (AIROMAdversary.isQueryBounded_of_forall fun _ _ =>
      (IsQueryBounded.query _).bind fun _ => .pure _ 0)
  refine h.trans_lt (by
    simp only [Fintype.card_fin]
    norm_num)

private example :
    (Game.succProbability
      (ticketIntCtxtGame (Salt := Fin 4) (K := Fin 64) (N := Fin 64) (RNonce := Unit)
        (State := Unit) (n := 8) 1
        ({ preprocess := fun _ i => i.elim0
           online := fun _ c =>
             ProbOracleComp.query (c.1, .tagRes 0 () ()) >>= fun _ => pure (.inr true) } :
          TicketAdversary (Fin 4) (Fin 64) (Fin 64) Unit Unit 8 0)) : ℝ) < 1 := by
  have h := airom_ticketIntCtxt_zero_advice_le (Salt := Fin 4) (K := Fin 64) (N := Fin 64)
    (RNonce := Unit) (State := Unit) (n := 8) (q := 1) (T := 1)
    ({ preprocess := fun _ i => i.elim0
       online := fun _ c =>
         ProbOracleComp.query (c.1, .tagRes 0 () ()) >>= fun _ => pure (.inr true) } :
      TicketAdversary (Fin 4) (Fin 64) (Fin 64) Unit Unit 8 0)
    (AIROMAdversary.isQueryBounded_of_forall fun _ _ =>
      (IsQueryBounded.query _).bind fun _ => .pure _ 0)
  refine h.trans_lt (by
    simp only [Fintype.card_fin]
    norm_num)

private example :
    let A : TicketAdversary Unit Unit Unit Unit Unit 8 0 :=
      { preprocess := fun _ i => i.elim0
        online := fun _ c =>
          match c.2 with
          | none =>
            ProbOracleComp.query (c.1, .ticketTag () () 0) >>= fun t =>
              pure (.inl (.openTk ⟨(), 0, t⟩ ()))
          | some _ => pure (.inr true) }
    0 < (Game.succProbability (ticketIntCtxtGame 1 A) : ℝ) := by
  intro A
  have h1 : Pr[ticketIntCtxtGame 1 A] = 1 := by
    rw [ticketIntCtxtGame]
    exact airomGame_prob_eq_one_of_forall (ticketIntCtxtExp 1) A fun H => by
      simp only [A, ticketIntCtxtExp, ticketIntCtxtLoop, run_bind, run_sample, run_query,
        run_openTicketM, run_pure, bind_assoc, pure_bind, openTicket, ite_true,
        Option.isSome_some, List.not_mem_nil, not_false_eq_true, and_self, decide_true,
        Bool.or_true, ProbComp.probability_bind, ProbComp.eval_uniform,
        Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_unique, Nat.cast_one,
        inv_one, one_mul, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
        ProbComp.eval_pure, PMF.pure_apply, ENNReal.toReal_one]
  rw [Game.coe_succProbability, h1]
  norm_num

private example :
    let A : TicketAdversary Unit Unit Unit Unit Unit 8 0 :=
      { preprocess := fun _ i => i.elim0
        online := fun _ c =>
          match c.2 with
          | none =>
            ProbOracleComp.query (c.1, .ticketTag () () 0) >>= fun t =>
              pure (.inl (.openTk ⟨(), 0, t⟩ ()))
          | some (_, .inr (some _)) => pure (.inr true)
          | some _ => pure (.inr false) }
    0 < (Game.advantage (ticketCcaRealGame 1 A) (ticketCcaIdealGame 1 A) : ℝ) := by
  intro A
  have hr : Pr[ticketCcaRealGame 1 A] = 1 := by
    rw [ticketCcaRealGame]
    exact airomGame_prob_eq_one_of_forall (ticketCcaRealExp 1) A fun H => by
      simp only [A, ticketCcaRealExp, ticketCcaRealLoop, run_bind, run_sample, run_query,
        run_openTicketM, run_pure, bind_assoc, pure_bind, openTicket,
        List.not_mem_nil, ↓reduceIte, ProbComp.probability_bind, ProbComp.eval_uniform,
        Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_unique, Nat.cast_one,
        inv_one, one_mul, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
        ProbComp.eval_pure, PMF.pure_apply, ENNReal.toReal_one]
  have hi : Pr[ticketCcaIdealGame 1 A] ≤ 0 := by
    rw [ticketCcaIdealGame]
    exact airomGame_prob_le_of_forall (ticketCcaIdealExp 1) A fun H => by
      simp only [A, ticketCcaIdealExp, ticketCcaIdealLoop, run_bind, run_sample, run_query,
        run_pure, bind_assoc, pure_bind, ProbComp.probability_bind, ProbComp.eval_uniform,
        Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_unique, Nat.cast_one,
        inv_one, one_mul, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
        ProbComp.eval_pure, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
        ENNReal.toReal_zero, le_rfl]
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability, hr]
  linarith [le_abs_self (1 - Pr[ticketCcaIdealGame 1 A])]

private example :
    let A : TicketAdversary (Fin 4) (Fin 64) (Fin 64) Unit Unit 8 0 :=
      { preprocess := fun _ i => i.elim0
        online := fun _ c =>
          match c.2 with
          | none =>
            ProbOracleComp.query (c.1, .ticketTag 0 0 0) >>= fun t =>
              pure (.inl (.openTk ⟨0, 0, t⟩ ()))
          | some (_, .inr (some _)) => pure (.inr true)
          | some _ => pure (.inr false) }
    (Game.advantage (ticketCcaRealGame 1 A) (ticketCcaIdealGame 1 A) : ℝ) < 1 := by
  intro A
  have hA : A.IsQueryBounded 1 :=
    AIROMAdversary.isQueryBounded_of_forall fun _ c => by
      dsimp only [A]
      cases c.2 with
      | none => exact (IsQueryBounded.query _).bind fun _ => .pure _ 0
      | some p =>
        rcases p with ⟨_, tk | opt⟩
        · exact .pure _ 1
        · cases opt with
          | none => exact .pure _ 1
          | some _ => exact .pure _ 1
  have h := airom_ticketCca_zero_advice_le (q := 1) (T := 1) A hA
  refine h.trans_lt (by
    simp only [Fintype.card_fin]
    norm_num)

private example :
    let A : ResumpAdversary Unit Unit Unit Unit (Option (BitString 8)) 8 0 :=
      { preprocess := fun _ i => i.elim0
        online := fun _ c =>
          match c.2 with
          | none => pure (.query .issue none)
          | some (_, .issue tk) =>
            ProbOracleComp.query (c.1, .ticketPad () ()) >>= fun pad =>
              pure (.query (.resume tk ()) (some (tk.body + pad)))
          | some (some rms, .resume (some out)) =>
            ProbOracleComp.query (c.1, .tagRes rms () ()) >>= fun sk' =>
              pure (.done (decide (out.sessionKey = sk')))
          | some _ => pure (.done false) }
    0 < (Game.advantage (resumpRealGame 2 A) (resumpIdealGame 2 A) : ℝ) := by
  intro A
  have hr : Pr[resumpRealGame 2 A] = 1 := by
    rw [resumpRealGame]
    exact airomGame_prob_eq_one_of_forall (resumpRealExp 2) A fun H => by
      have hB_ne : (Fintype.card (BitString 8) : ℝ) ≠ 0 := by
        have hc : Fintype.card (BitString 8) = 256 := by simp [BitString]
        rw [hc]
        norm_num
      simp only [A, resumpRealExp, resumpRealLoop, run_bind, run_sample, run_sealTicketM,
        run_openTicketM, run_deriveResumpKeyM, run_query, run_pure, bind_assoc, pure_bind,
        openTicket_sealTicket, deriveResumpKey, ProbComp.eval_uniform, ProbComp.eval_bind,
        ProbComp.eval_pure]
      simp only [sealTicket, BitString.add_cancel_right]
      simp_rw [Probability.PMF.uniformOfFintype_bind_apply_toReal]
      simp only [decide_true, PMF.pure_apply, ite_true, ENNReal.toReal_one, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one, Fintype.card_unique, Nat.cast_one, div_one,
        div_self hB_ne]
  have hi : Pr[resumpIdealGame 2 A] ≤ 1 / 256 := by
    rw [resumpIdealGame]
    exact airomGame_prob_le_of_forall (resumpIdealExp 2) A fun H => by
      have hcard_b : Fintype.card (BitString 8) = 256 := by simp [BitString]
      have hcard_tk : (Fintype.card (SessionTicket Unit 8) : ℝ) ≠ 0 := by
        rw [card_sessionTicket_unit]
        norm_num
      simp only [A, resumpIdealExp, resumpIdealLoop, run_bind, run_sample, run_query, run_pure,
        bind_assoc, pure_bind, List.mem_singleton, ↓reduceIte, ProbComp.eval_uniform,
        ProbComp.eval_bind, ProbComp.eval_pure]
      simp_rw [Probability.PMF.uniformOfFintype_bind_apply_toReal]
      simp only [Fintype.card_unique, Nat.cast_one, div_one, Finset.univ_unique,
        PUnit.default_eq_unit, hcard_b, PMF.pure_apply, eq_comm (a := true),
        decide_eq_true_eq, apply_ite ENNReal.toReal, ENNReal.toReal_one, ENNReal.toReal_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Nat.cast_ofNat, Finset.sum_const,
        Finset.card_univ, Finset.card_singleton, nsmul_eq_mul, one_mul]
      exact (mul_div_cancel_left₀ _ hcard_tk).le
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability, hr]
  linarith [le_abs_self (1 - Pr[resumpIdealGame 2 A])]

private example :
    let A : ResumpAdversary (Fin 4) (Fin 64) (Fin 64) (Fin 64) Unit 8 0 :=
      { preprocess := fun _ i => i.elim0
        online := fun _ c =>
          match c.2 with
          | none => pure (.query .issue ())
          | some (_, .issue tk) => pure (.query (.resume tk 0) ())
          | some (_, .resume (some _)) => pure (.done true)
          | some (_, .resume none) => pure (.done false) }
    (Game.advantage (resumpRealGame 2 A) (resumpIdealGame 2 A) : ℝ) < 1 := by
  intro A
  have hA : A.IsQueryBounded 0 :=
    AIROMAdversary.isQueryBounded_of_forall fun _ c => by
      dsimp only [A]
      cases c.2 with
      | none => exact .pure _ 0
      | some p =>
        rcases p with ⟨_, tk | opt⟩
        · exact .pure _ 0
        · cases opt with
          | none => exact .pure _ 0
          | some _ => exact .pure _ 0
  have h := airom_resump_zero_advice_le (q := 2) (T := 0) A hA
  refine h.trans_lt (by
    simp only [Fintype.card_fin]
    norm_num)

private example {q : ℕ → ℕ}
    (A : ∀ lam, ResumpAdversary (BitString lam) (BitString lam) (BitString lam) (BitString lam)
      Unit lam (2 ^ lam))
    (hq : PolynomiallyBounded q) (hA : ∀ lam, (A lam).IsQueryBounded lam) :
    Negligible (fun lam => Game.advantage
      (resumpRealGame (q lam) (A lam)) (resumpIdealGame (q lam) (A lam))) := by
  refine negligible_airom_resump hq PolynomiallyBounded.id ?_ ?_
    (Filter.Eventually.of_forall fun lam => by simp [BitString])
    (Filter.Eventually.of_forall fun lam => by simp [BitString])
    (Filter.Eventually.of_forall fun lam => by simp [BitString])
    (Filter.Eventually.of_forall fun _ => le_rfl) A (Filter.Eventually.of_forall hA)
  · have heq : (fun lam : ℕ => ((2 ^ lam : ℕ) : ℝ≥0) /
        ((Fintype.card (BitString lam) : ℝ≥0) * (Fintype.card (BitString lam) : ℝ≥0))) =
        fun lam : ℕ => ((2 : ℝ≥0) ^ lam)⁻¹ := by
      funext lam
      have hc : (Fintype.card (BitString lam) : ℝ≥0) = (2 : ℝ≥0) ^ lam := by simp [BitString]
      rw [hc, Nat.cast_pow, Nat.cast_ofNat]
      have hpos : (2 : ℝ≥0) ^ lam ≠ 0 := by positivity
      field_simp [hpos]
    rw [heq]
    negligible
  · have heq : (fun lam : ℕ => ((2 ^ lam * q lam : ℕ) : ℝ≥0) /
        ((Fintype.card (BitString lam) : ℝ≥0) * (2 ^ lam : ℝ≥0))) =
        fun lam : ℕ => (q lam : ℝ≥0) / (2 : ℝ≥0) ^ lam := by
      funext lam
      have hc : (Fintype.card (BitString lam) : ℝ≥0) = (2 : ℝ≥0) ^ lam := by simp [BitString]
      rw [hc, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      have hpos : (2 : ℝ≥0) ^ lam ≠ 0 := by positivity
      field_simp [hpos]
    rw [heq]
    negligible

end Cslib.Crypto.AIROM.SaltedSessionResump
