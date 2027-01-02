/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedPVSS.Games
import CslibFrontier.Crypto.Models.AIROM.SaltedPVSS.Soundness
import CslibFrontier.Foundations.Data.BitString.FiniteEncoding
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity

/-!
# Unsalted-vs-Salted Soundness Separation and Dlog Distinguishers for Salted PVSS

1. **Unconditional `T = 0` unsalted-vs-salted soundness separation**: without a public salt
   (`Salt = Unit`), offline preprocessing scans `c in ZMod q` for a fixed point `H (emb c) = c`
   with `z = 0` and stores `c` in `S` bits (`q <= 2 ^ S`), breaking both dealer and decryptor
   soundness with probability `>= 1 - (1 - 1 / q) ^ q` (`> 1 / 2` for `q = 17`), whereas salted
   PVSS (`Salt = BitString 12`, `S = 5`, `T = 0`) bounds every adversary strictly below `1 / 4`.
2. **Unbounded discrete-log IND1 / DDH distinguisher (`pvssInd1DlogOnline`,
   `pvssInd1DlogAdversary`)**: recovers `x = log_g(h)` and tests `secretChallenge = x * commit 0`,
   achieving exact advantage `1 - 1 / q` on both IND1 and DDH games.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedPVSS.unsaltedDealSoundAdversary`,
  `Cslib.Crypto.AIROM.SaltedPVSS.unsaltedDecSoundAdversary`: zero-query unsalted forgers.
* `Cslib.Crypto.AIROM.SaltedPVSS.pvssInd1DlogOnline`,
  `Cslib.Crypto.AIROM.SaltedPVSS.pvssInd1DlogAdversary`: zero-query Dlog distinguisher.

## Main results

* `Cslib.Crypto.AIROM.SaltedPVSS.succProbability_unsaltedDealSoundAdversary_ge`,
  `Cslib.Crypto.AIROM.SaltedPVSS.succProbability_unsaltedDecSoundAdversary_ge`,
  `Cslib.Crypto.AIROM.SaltedPVSS.salted_vs_unsalted_pvss_deal_soundness_separation`,
  `Cslib.Crypto.AIROM.SaltedPVSS.salted_vs_unsalted_pvss_dec_soundness_separation`.
* `Cslib.Crypto.AIROM.SaltedPVSS.succProbability_pvssInd1Real_dlog_eq_one`,
  `Cslib.Crypto.AIROM.SaltedPVSS.succProbability_pvssInd1Rand_dlog_eq`,
  `Cslib.Crypto.AIROM.SaltedPVSS.advantage_pvssInd1_dlog_eq`,
  `Cslib.Crypto.AIROM.SaltedPVSS.succProbability_pvssDDHReal_dlog_eq_one`,
  `Cslib.Crypto.AIROM.SaltedPVSS.succProbability_pvssDDHRand_dlog_eq`,
  `Cslib.Crypto.AIROM.SaltedPVSS.advantage_pvssDDH_dlog_eq`.
-/

namespace Cslib.Crypto.AIROM.SaltedPVSS

open Cslib.Probability Cslib.ProbOracleComp
open Cslib.Crypto.Protocols.SecretSharing
open scoped Probability

/-! ### Fixed-Point Counting Helper for Uniform Random Oracles -/

section FixedPointCount

private theorem card_avoid_emb_eq {D R : Type} [Fintype D] [DecidableEq D]
    [Fintype R] [DecidableEq R] (emb : R → D) (hemb : Function.Injective emb) :
    (Finset.univ.filter fun H : D → R => ∀ r : R, H (emb r) ≠ r).card =
      (Fintype.card R - 1) ^ Fintype.card R *
        (Fintype.card R) ^ (Fintype.card D - Fintype.card R) := by
  let S : Finset (D → R) := Finset.univ.filter fun H => ∀ r : R, H (emb r) ≠ r
  let eqv : {H : D → R // ∀ r : R, H (emb r) ≠ r} ≃
      (∀ d : D, {y : R // ∀ r : R, emb r = d → y ≠ r}) :=
    { toFun := fun H d => ⟨H.val d, fun r hr => hr ▸ H.property r⟩
      invFun := fun f => ⟨fun d => (f d).val, fun r => (f (emb r)).property r rfl⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hfiber (d : D) :
      Fintype.card {y : R // ∀ r : R, emb r = d → y ≠ r} =
        if d ∈ Finset.univ.image emb then Fintype.card R - 1 else Fintype.card R := by
    by_cases hd : d ∈ Finset.univ.image emb
    · simp only [hd, ↓reduceIte]
      obtain ⟨r₀, _, rfl⟩ := Finset.mem_image.mp hd
      have heq : {y : R // ∀ r : R, emb r = emb r₀ → y ≠ r} ≃ {y : R // y ≠ r₀} :=
        Equiv.subtypeEquivRight fun y => ⟨fun h => h r₀ rfl, fun h r hr => hemb hr ▸ h⟩
      rw [Fintype.card_congr heq, Fintype.card_subtype_compl, Fintype.card_subtype_eq r₀]
    · simp only [hd, ↓reduceIte]
      have heq : {y : R // ∀ r : R, emb r = d → y ≠ r} ≃ R :=
        { toFun := Subtype.val
          invFun := fun y =>
            ⟨y, fun r hr => absurd (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr⟩) hd⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact Fintype.card_congr heq
  rw [show S.card = Fintype.card {H : D → R // ∀ r : R, H (emb r) ≠ r} from
      (Fintype.card_subtype _).symm,
    Fintype.card_congr eqv, Fintype.card_pi]
  simp_rw [hfiber, Finset.prod_ite, Finset.prod_const]
  have himg : (Finset.univ.filter fun d : D => d ∈ Finset.univ.image emb).card =
      Fintype.card R := by
    rw [show (Finset.univ.filter fun d : D => d ∈ Finset.univ.image emb) = Finset.univ.image emb by
      ext d
      simp, Finset.card_image_of_injective _ hemb, Finset.card_univ]
  have hcompl : (Finset.univ.filter fun d : D => d ∉ Finset.univ.image emb).card =
      Fintype.card D - Fintype.card R := by
    have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset D))
      (fun d => d ∈ Finset.univ.image emb)
    rw [himg, Finset.card_univ] at hadd
    omega
  rw [himg, hcompl]

private theorem prob_uniformOracle_exists_fixedPoint_eq {D R : Type}
    [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R]
    (emb : R → D) (hemb : Function.Injective emb) :
    Pr[uniformOracle D R, {H | ∃ r : R, H (emb r) = r}] =
      1 - (1 - 1 / (Fintype.card R : ℝ)) ^ Fintype.card R := by
  classical
  have hR_pos : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos (α := R)
  have hRD : Fintype.card R ≤ Fintype.card D := Fintype.card_le_of_injective emb hemb
  let S : Finset (D → R) := Finset.univ.filter fun H => ∀ r : R, H (emb r) ≠ r
  have hsum : Pr[uniformOracle D R, {H | ∃ r : R, H (emb r) = r}] +
      Pr[uniformOracle D R, {H | ∀ r : R, H (emb r) ≠ r}] = 1 := by
    rw [Probability.PMF.toOuterMeasure_apply_toReal, Probability.PMF.toOuterMeasure_apply_toReal,
      ← Finset.sum_add_distrib]
    trans ∑ H : D → R, (uniformOracle D R H).toReal
    · refine Finset.sum_congr rfl fun H _ => ?_
      by_cases hex : ∃ r : R, H (emb r) = r
      · have hnot : ¬ ∀ r : R, H (emb r) ≠ r := by
          push Not
          exact hex
        simp [hex, hnot]
      · have hall : ∀ r : R, H (emb r) ≠ r := by
          push Not at hex
          exact hex
        simp [hall]
    · exact Probability.PMF.sum_toReal (uniformOracle D R)
  have hcomp : Pr[uniformOracle D R, {H | ∀ r : R, H (emb r) ≠ r}] =
      (1 - 1 / (Fintype.card R : ℝ)) ^ Fintype.card R := by
    rw [Probability.PMF.toOuterMeasure_apply_toReal]
    trans (S.card : ℝ) / (Fintype.card R : ℝ) ^ Fintype.card D
    · simp only [uniformOracle, Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_fun,
        Nat.cast_pow, div_eq_mul_inv, Set.mem_ofPred_eq, ← Finset.sum_filter, Finset.sum_const,
        nsmul_eq_mul]
      congr 2
    · rw [card_avoid_emb_eq emb hemb, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
        Nat.cast_sub (Fintype.card_pos (α := R)), Nat.cast_one]
      have hpow : (Fintype.card R : ℝ) ^ Fintype.card D =
          (Fintype.card R : ℝ) ^ Fintype.card R *
            (Fintype.card R : ℝ) ^ (Fintype.card D - Fintype.card R) := by
        rw [← pow_add, Nat.add_sub_of_le hRD]
      rw [hpow, mul_div_mul_right _ _ (by positivity), ← div_pow, sub_div, div_self hR_pos.ne']
  linarith

private theorem succProbability_airom_of_fixedPoint_ge {D R γ α : Type}
    [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R] {S : ℕ}
    (exp : (γ → ProbOracleComp (fun _ : D => R) α) → ProbOracleComp (fun _ : D => R) Bool)
    (A : AIROMAdversary D R S γ α) (emb : R → D) (hemb : Function.Injective emb)
    (hwin : ∀ H : D → R, (∃ r : R, H (emb r) = r) →
      ProbComp.eval ((exp (A.online (A.preprocess H))).run fun x => pure (H x)) = PMF.pure true) :
    1 - (1 - 1 / (Fintype.card R : ℝ)) ^ Fintype.card R ≤
      (Game.succProbability (airomGame exp A) : ℝ) := by
  classical
  rw [← prob_uniformOracle_exists_fixedPoint_eq emb hemb,
    Probability.PMF.toOuterMeasure_apply_toReal, Game.coe_succProbability, airomGame,
    Probability.PMF.bind_apply_toReal]
  refine Finset.sum_le_sum fun H _ => ?_
  by_cases hex : ∃ r : R, H (emb r) = r
  · rw [Set.mem_ofPred_eq, ite_eq_left hex, hwin H hex]
    simp
  · rw [Set.mem_ofPred_eq, ite_eq_right hex]
    positivity

private theorem succProbability_unsalted_zmod_ge {q S : ℕ} [Fact q.Prime] {D α : Type}
    [Fintype D] [DecidableEq D] (hS : Fintype.card (ZMod q) ≤ 2 ^ S)
    (emb : ZMod q → D) (hemb : Function.Injective emb)
    (exp : (Unit → ProbOracleComp (fun _ : D => ZMod q) α) →
      ProbOracleComp (fun _ : D => ZMod q) Bool)
    (A : AIROMAdversary D (ZMod q) S Unit α)
    (hwin : ∀ (H : D → ZMod q) (hex : ∃ c : ZMod q, H (emb c) = c),
      let c := Classical.choose hex
      H (emb c) = c →
      Function.invFun (BitString.fintypeEncodingOfCardLe (ZMod q) hS)
        (BitString.fintypeEncodingOfCardLe (ZMod q) hS c) = c →
      ProbComp.eval ((exp (A.online (A.preprocess H))).run fun x => pure (H x)) = PMF.pure true) :
    1 - (1 - 1 / (q : ℝ)) ^ q ≤ (Game.succProbability (airomGame exp A) : ℝ) := by
  rw [show 1 - (1 - 1 / (q : ℝ)) ^ q =
      1 - (1 - 1 / (Fintype.card (ZMod q) : ℝ)) ^ Fintype.card (ZMod q) by simp [ZMod.card]]
  exact succProbability_airom_of_fixedPoint_ge exp A emb hemb fun H hex =>
    hwin H hex (Classical.choose_spec hex)
      (Function.leftInverse_invFun (BitString.fintypeEncodingOfCardLe (ZMod q) hS).injective _)

end FixedPointCount

/-! ### Unsalted (`Salt = Unit`) `T = 0` Preprocessing Soundness Attackers -/

section UnsaltedSoundness

variable {q : ℕ} [Fact q.Prime] {Party G : Type}
  [Fintype Party] [DecidableEq Party]
  [AddCommGroup G] [Module (ZMod q) G] [Fintype G] [DecidableEq G]

private def invalidDealing (setup : PVSS.Setup q Party G) (i₀ : Party) : PVSS.Dealing setup where
  commit := fun _ => 0
  encShare := fun i => if i = i₀ then setup.g else 0

omit [Fintype G] [DecidableEq G] in
private theorem not_validOn_invalidDealing (setup : PVSS.Setup q Party G) (hg : setup.g ≠ 0)
    (pk : Party → G) {s : Finset Party} {i₀ : Party} (hi₀ : i₀ ∈ s) :
    ¬ (invalidDealing setup i₀).ValidOn pk s := by
  rintro ⟨a, ha, henc⟩
  have ha0 : ∀ j, a j = 0 := fun j =>
    smul_left_injective (ZMod q) hg (by simpa [invalidDealing] using (ha j).symm)
  have h0 : (invalidDealing setup i₀).encShare i₀ = 0 := by
    rw [henc i₀ hi₀]
    simp [PVSS.evalPoly, ha0]
  exact hg (by simpa [invalidDealing] using h0)

private def badDealCommit (setup : PVSS.Setup q Party G) (i₀ : Party) (c : ZMod q) :
    Party → G × G :=
  fun i => (0, -(c • (invalidDealing setup i₀).encShare i))

/-- `unsaltedDealSoundAdversary` outputs `d_bad` with `z = 0` at a preprocessed fixed point. -/
public noncomputable def unsaltedDealSoundAdversary (setup : PVSS.Setup q Party G)
    (pk : Party → G) (i₀ : Party) {S : ℕ} (hS : Fintype.card (ZMod q) ≤ 2 ^ S) :
    SaltedPVSSDealSoundAdversary (Salt := Unit) setup S where
  preprocess H :=
    open scoped Classical in
    let c : ZMod q :=
      if h : ∃ c : ZMod q, H (dealOracleInput () pk (invalidDealing setup i₀)
          (badDealCommit setup i₀ c)) = c
      then Classical.choose h else 0
    BitString.fintypeEncodingOfCardLe (ZMod q) hS c
  online σ _ :=
    open scoped Classical in
    let c : ZMod q := Function.invFun (BitString.fintypeEncodingOfCardLe (ZMod q) hS) σ
    pure (invalidDealing setup i₀, ⟨badDealCommit setup i₀ c, fun _ => 0⟩)

omit [Fintype G] [DecidableEq G] in
/-- `unsaltedDealSoundAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedDealSoundAdversary (setup : PVSS.Setup q Party G)
    (pk : Party → G) (i₀ : Party) {S : ℕ} (hS : Fintype.card (ZMod q) ≤ 2 ^ S) :
    (unsaltedDealSoundAdversary setup pk i₀ hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 0

/-- **Unsalted Malicious-Dealer Soundness Break.** Without salt (`Salt = Unit`), whenever
`q <= 2 ^ S`, `setup.g != 0`, and `i0 in s`, `unsaltedDealSoundAdversary` breaks soundness with
probability at least `1 - (1 - 1 / q) ^ q` using zero online random-oracle queries. -/
public theorem succProbability_unsaltedDealSoundAdversary_ge (setup : PVSS.Setup q Party G)
    (hg : setup.g ≠ 0) (pk : Party → G) {s : Finset Party} {i₀ : Party} (hi₀ : i₀ ∈ s)
    {S : ℕ} (hS : Fintype.card (ZMod q) ≤ 2 ^ S) :
    1 - (1 - 1 / (q : ℝ)) ^ q ≤
      (Game.succProbability (saltedPvssDealSoundGame (Salt := Unit) setup pk s
        (unsaltedDealSoundAdversary setup pk i₀ hS)) : ℝ) := by
  classical
  let emb : ZMod q → SaltedPVSSDomain Unit Party G setup.shamir.threshold :=
    fun c => dealOracleInput () pk (invalidDealing setup i₀) (badDealCommit setup i₀ c)
  have hemb : Function.Injective emb := by
    intro c₁ c₂ h
    simp only [emb, dealOracleInput, Prod.mk.injEq, Sum.inl.injEq,
      SaltedPVSSDealInput.mk.injEq] at h
    have hi := Prod.mk.inj (congrFun h.2.2.2.2 i₀)
    have hsmul : c₁ • setup.g = c₂ • setup.g := by
      simpa [badDealCommit, invalidDealing] using congrArg Neg.neg hi.2
    exact smul_left_injective (ZMod q) hg hsmul
  rw [saltedPvssDealSoundGame]
  refine succProbability_unsalted_zmod_ge hS emb hemb _ _ fun H hex hc hinv => ?_
  dsimp only [emb] at hex hc
  have hchk : ∀ i ∈ s, PVSS.dealCheck (Function.Embedding.refl (ZMod q)) setup pk
      (invalidDealing setup i₀) i
      ⟨badDealCommit setup i₀ (Classical.choose hex) i,
        H (dealOracleInput () pk (invalidDealing setup i₀)
          (badDealCommit setup i₀ (Classical.choose hex))), 0⟩ =
      true := fun i _ => by
    rw [hc]
    simp [PVSS.dealCheck, PVSS.dleqCheck, PVSS.dealStatement, PVSS.evalCommit,
      invalidDealing, badDealCommit]
  have hnv : ¬ (invalidDealing setup i₀).ValidOn pk s := not_validOn_invalidDealing setup hg pk hi₀
  simp only [saltedPvssDealSoundExp, saltedPvssDealSoundWin, unsaltedDealSoundAdversary, run_bind,
    run_sample, run_pure, run_query, pure_bind, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure]
  refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun () _ => ?_).trans
    (PMF.bind_const _ _)
  simp only [hex, ↓reduceDIte, hinv]
  rw [decide_eq_true ⟨hchk, hnv⟩]

private def badDecCommit (pk : G) (β c : ZMod q) : G × G :=
  (-(c • pk), -(c • (β • pk)))

/-- `unsaltedDecSoundAdversary` outputs `(beta + 1) * h` with `z = 0` at a preprocessed fixed point.
-/
public noncomputable def unsaltedDecSoundAdversary (setup : PVSS.Setup q Party G)
    (pk : G) (β : ZMod q) {S : ℕ} (hS : Fintype.card (ZMod q) ≤ 2 ^ S) :
    SaltedPVSSDecSoundAdversary q Unit Party G setup.shamir.threshold S where
  preprocess H :=
    open scoped Classical in
    let c : ZMod q :=
      if h : ∃ c : ZMod q, H (decOracleInput setup.shamir.threshold () pk (β • pk)
          ((β + 1) • setup.h) (badDecCommit pk β c)) = c
      then Classical.choose h else 0
    BitString.fintypeEncodingOfCardLe (ZMod q) hS c
  online σ _ :=
    open scoped Classical in
    let c : ZMod q := Function.invFun (BitString.fintypeEncodingOfCardLe (ZMod q) hS) σ
    pure ((β + 1) • setup.h, ⟨badDecCommit pk β c, 0⟩)

omit [DecidableEq Party] [Fintype G] [DecidableEq G] in
/-- `unsaltedDecSoundAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedDecSoundAdversary (setup : PVSS.Setup q Party G)
    (pk : G) (β : ZMod q) {S : ℕ} (hS : Fintype.card (ZMod q) ≤ 2 ^ S) :
    (unsaltedDecSoundAdversary setup pk β hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 0

/-- **Unsalted Malicious-Decryptor Soundness Break.** Without salt (`Salt = Unit`), whenever
`q <= 2 ^ S`, `setup.h != 0`, and `pk != 0`, `unsaltedDecSoundAdversary` breaks decryption
soundness with probability at least `1 - (1 - 1 / q) ^ q` using zero online random-oracle queries.
-/
public theorem succProbability_unsaltedDecSoundAdversary_ge (setup : PVSS.Setup q Party G)
    (hh : setup.h ≠ 0) {pk : G} (hpk : pk ≠ 0) (β : ZMod q)
    {S : ℕ} (hS : Fintype.card (ZMod q) ≤ 2 ^ S) :
    1 - (1 - 1 / (q : ℝ)) ^ q ≤
      (Game.succProbability (saltedPvssDecSoundGame (Salt := Unit) setup pk β
        (unsaltedDecSoundAdversary setup pk β hS)) : ℝ) := by
  classical
  let emb : ZMod q → SaltedPVSSDomain Unit Party G setup.shamir.threshold :=
    fun c => decOracleInput setup.shamir.threshold () pk (β • pk) ((β + 1) • setup.h)
      (badDecCommit pk β c)
  have hemb : Function.Injective emb := by
    intro c₁ c₂ h
    simp only [emb, decOracleInput, Prod.mk.injEq, Sum.inr.injEq,
      SaltedPVSSDecInput.mk.injEq] at h
    have hsmul : c₁ • pk = c₂ • pk := by
      simpa [badDecCommit] using congrArg Neg.neg (Prod.mk.inj h.2.2.2.2).1
    exact smul_left_injective (ZMod q) hpk hsmul
  have hne : (β + 1) • setup.h ≠ β • setup.h := by
    intro heq
    have h0 := congrArg (· - β • setup.h) heq
    simp only [add_smul, one_smul, add_sub_cancel_left, sub_self] at h0
    exact hh h0
  rw [saltedPvssDecSoundGame]
  refine succProbability_unsalted_zmod_ge hS emb hemb _ _ fun H hex hc hinv => ?_
  dsimp only [emb] at hex hc
  have hchk : PVSS.decryptCheck (Function.Embedding.refl (ZMod q)) setup pk (β • pk)
      ((β + 1) • setup.h) ⟨badDecCommit pk β (Classical.choose hex),
        H (decOracleInput setup.shamir.threshold () pk (β • pk) ((β + 1) • setup.h)
          (badDecCommit pk β (Classical.choose hex))), 0⟩ = true := by
    rw [hc]
    simp [PVSS.decryptCheck, PVSS.dleqCheck, PVSS.decryptStatement, badDecCommit]
  simp only [saltedPvssDecSoundExp, unsaltedDecSoundAdversary, run_bind, run_sample, run_pure,
    run_query, pure_bind, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun () _ => ?_).trans
    (PMF.bind_const _ _)
  simp only [hex, ↓reduceDIte, hinv]
  rw [decide_eq_true ⟨hchk, hne⟩]

end UnsaltedSoundness

/-! ### Concrete Salted-vs-Unsalted Soundness Separation Witnesses -/

section ConcreteSeparation

private theorem salted17_upper_lt {x : ℝ}
    (hx : x ≤ 2 * ((18 : ℝ) / (Fintype.card (BitString 12) : ℝ) + ((0 + 1 : ℕ) : ℝ) / (17 : ℝ)) +
      (2 : ℝ) ^ (-(4 : ℝ))) : x < 1 / 4 := by
  have hSalt : Fintype.card (BitString 12) = 2 ^ 12 := by simp [BitString]
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  rw [hSalt, h2pow] at hx
  exact lt_of_le_of_lt hx (by norm_num)

/-- Concrete 2-out-of-3 `ZMod 17` (`S = 5`, `T = 0`) dealer soundness separation: `> 1 / 2`
unsalted (`Salt = Unit`) vs. `< 1 / 4` salted (`Salt = BitString 12`). -/
public theorem salted_vs_unsalted_pvss_deal_soundness_separation :
    haveI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let shamir := Shamir.zmodShamirParams (t := 1) (k := 3) (p := 17) (by decide) (by decide)
    let setup : PVSS.Setup 17 (Fin 3) (ZMod 17) := ⟨shamir, 1, 1⟩
    let pk : Fin 3 → ZMod 17 := fun _ => 1
    (∃ (hS : Fintype.card (ZMod 17) ≤ 2 ^ 5),
      (unsaltedDealSoundAdversary setup pk 0 hS).IsQueryBounded 0 ∧
      1 / 2 < (Game.succProbability (saltedPvssDealSoundGame (Salt := Unit) setup pk Finset.univ
        (unsaltedDealSoundAdversary setup pk 0 hS)) : ℝ)) ∧
    (∀ (A : SaltedPVSSDealSoundAdversary (Salt := BitString 12) setup 5),
      A.IsQueryBounded 0 →
      (Game.succProbability (saltedPvssDealSoundGame setup pk Finset.univ A) : ℝ) < 1 / 4) := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  intro shamir setup pk
  refine ⟨?_, fun A hA => salted17_upper_lt (airom_saltedPvssDealSound_le_two (S := 5) (T := 0)
    (P := 18) (slack := 4) setup one_ne_zero pk
    (by simp [Shamir.authorized, setup, shamir, Shamir.zmodShamirParams]) A hA
    (by norm_num) (by norm_num))⟩
  have hS : Fintype.card (ZMod 17) ≤ 2 ^ 5 := by simp [ZMod.card]
  exact ⟨hS, isQueryBounded_unsaltedDealSoundAdversary setup pk 0 hS,
    lt_of_lt_of_le (by norm_num : (1 : ℝ) / 2 < 1 - (1 - 1 / (17 : ℝ)) ^ 17)
      (succProbability_unsaltedDealSoundAdversary_ge setup one_ne_zero pk (Finset.mem_univ 0) hS)⟩

/-- Concrete 2-out-of-3 `ZMod 17` (`S = 5`, `T = 0`) decryptor soundness separation: `> 1 / 2`
unsalted (`Salt = Unit`) vs. `< 1 / 4` salted (`Salt = BitString 12`). -/
public theorem salted_vs_unsalted_pvss_dec_soundness_separation :
    haveI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let shamir := Shamir.zmodShamirParams (t := 1) (k := 3) (p := 17) (by decide) (by decide)
    let setup : PVSS.Setup 17 (Fin 3) (ZMod 17) := ⟨shamir, 1, 1⟩
    (∃ (hS : Fintype.card (ZMod 17) ≤ 2 ^ 5),
      (unsaltedDecSoundAdversary setup (1 : ZMod 17) 1 hS).IsQueryBounded 0 ∧
      1 / 2 < (Game.succProbability (saltedPvssDecSoundGame (Salt := Unit) setup (1 : ZMod 17) 1
        (unsaltedDecSoundAdversary setup (1 : ZMod 17) 1 hS)) : ℝ)) ∧
    (∀ (A : SaltedPVSSDecSoundAdversary 17 (BitString 12) (Fin 3) (ZMod 17)
        setup.shamir.threshold 5),
      A.IsQueryBounded 0 →
      (Game.succProbability (saltedPvssDecSoundGame setup (1 : ZMod 17) 1 A) : ℝ) < 1 / 4) := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  intro shamir setup
  refine ⟨?_, fun A hA => salted17_upper_lt (airom_saltedPvssDecSound_le_two (S := 5) (T := 0)
    (P := 18) (slack := 4) setup (pk := (1 : ZMod 17)) one_ne_zero 1 A hA
    (by norm_num) (by norm_num))⟩
  have hS : Fintype.card (ZMod 17) ≤ 2 ^ 5 := by simp [ZMod.card]
  exact ⟨hS, isQueryBounded_unsaltedDecSoundAdversary setup (1 : ZMod 17) 1 hS,
    lt_of_lt_of_le (by norm_num : (1 : ℝ) / 2 < 1 - (1 - 1 / (17 : ℝ)) ^ 17)
      (succProbability_unsaltedDecSoundAdversary_ge setup one_ne_zero (pk := (1 : ZMod 17))
        one_ne_zero 1 hS)⟩

end ConcreteSeparation

/-! ### Unbounded Discrete-Log IND1 / DDH Distinguisher and Non-Vacuity Witnesses -/

section DlogDistinguisher

variable {q : ℕ} [Fact q.Prime] {Salt Party G : Type}
  [Fintype Party] [AddCommGroup G] [Module (ZMod q) G]

private noncomputable def invSmul (g : G) (y : G) : ZMod q :=
  @Function.invFun (ZMod q) G ⟨0⟩ (fun k : ZMod q => k • g) y

private theorem invSmul_smul {g : G} (hg : g ≠ 0) (k : ZMod q) : invSmul g (k • g) = k :=
  Function.leftInverse_invFun (smul_left_injective (ZMod q) hg) k

/-- Zero-RO-query unbounded discrete-log IND1 / DDH distinguisher: recovers `x = log_g(ch.h)` and
tests `ch.secretChallenge = x * ch.commit 0`. -/
public noncomputable def pvssInd1DlogOnline [DecidableEq G]
    (shamir : Shamir.Params (ZMod q) Party) (I : Finset Party) (g : G) :
    SaltedPVSSInd1Online q Party G Salt shamir I :=
  fun ch => pure (decide (ch.secretChallenge = invSmul (q := q) g ch.h • ch.commit 0))

/-- `(S, 0)`-`AI-ROM` wrapper around `pvssInd1DlogOnline`. -/
public noncomputable def pvssInd1DlogAdversary [DecidableEq G]
    (shamir : Shamir.Params (ZMod q) Party) (I : Finset Party) (g : G) (S : ℕ) :
    SaltedPVSSInd1Adversary q Party G Salt shamir I S where
  preprocess _ _ := false
  online _ := pvssInd1DlogOnline shamir I g

/-- `pvssInd1DlogAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_pvssInd1DlogAdversary [DecidableEq G]
    (shamir : Shamir.Params (ZMod q) Party) (I : Finset Party) (g : G) (S : ℕ) :
    (pvssInd1DlogAdversary (Salt := Salt) shamir I g S).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 0

private theorem interpCoeffCommitOfShares_zero [DecidableEq Party]
    (shamir : Shamir.Params (ZMod q) Party) (g : G) (J : Finset Party) (A : G)
    (σJ : J → ZMod q) :
    Shamir.Feldman.interpCoeffCommitOfShares shamir g J A σJ 0 = A := by
  have hnone : none ∈ Finset.insertNone J := Finset.mem_insertNone.mpr (by simp)
  have h0_none : (Lagrange.basis (Finset.insertNone J) shamir.pointOrZero none).coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, ← shamir.pointOrZero_none]
    exact Lagrange.eval_basis_self shamir.pointOrZero_injective.injOn hnone
  have h0_some (l : Party) :
      (Lagrange.basis (Finset.insertNone J) shamir.pointOrZero (some l)).coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simpa only [shamir.pointOrZero_none] using
      Lagrange.eval_basis_of_ne (v := shamir.pointOrZero) (Option.some_ne_none l) hnone
  simp only [Shamir.Feldman.interpCoeffCommitOfShares, Shamir.Feldman.interpCoeffCommit,
    Fin.val_zero, h0_none, one_smul]
  have hsum : ∑ l ∈ J,
      (Lagrange.basis (Finset.insertNone J) shamir.pointOrZero (some l)).coeff 0 •
        (if hl : l ∈ J then σJ ⟨l, hl⟩ • g else 0) = 0 :=
    Finset.sum_eq_zero fun l _ => by rw [h0_some l, zero_smul]
  rw [hsum, add_zero]

private theorem pmf_bind_true_of_const {α : Type} (μ : PMF α) (f : α → PMF Bool) {c : ENNReal}
    (h : ∀ a, f a true = c) : (μ.bind f) true = c := by
  rw [PMF.bind_apply]
  simp_rw [h, ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]

section DlogBounds

variable [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [DecidableEq Party] [Fintype G] [DecidableEq G]

/-- `pvssInd1DlogAdversary` accepts with exact probability `1` in `saltedPvssInd1RealGame`. -/
public theorem succProbability_pvssInd1Real_dlog_eq_one (shamir : Shamir.Params (ZMod q) Party)
    (I : Finset Party) (g : G) (hg : g ≠ 0) (S : ℕ) :
    Game.succProbability (saltedPvssInd1RealGame (Salt := Salt) shamir I g
      (pvssInd1DlogAdversary shamir I g S)) = 1 := by
  have hgame : saltedPvssInd1RealGame (Salt := Salt) shamir I g
      (pvssInd1DlogAdversary shamir I g S) = PMF.pure true := by
    simp only [saltedPvssInd1RealGame, airomGame, saltedPvssInd1RealExp, pvssInd1DlogAdversary,
      pvssInd1DlogOnline, run_bind, run_sample, run_query, run_pure, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure, PVSS.deal, PVSS.dealCommit, PVSS.polyVec,
      Fin.cases_zero, invSmul_smul hg, smul_smul, mul_comm, decide_true, PMF.bind_const]
  rw [hgame]
  simp [Game.succProbability]

/-- `pvssInd1DlogAdversary` accepts with exact probability `1 / q` in `saltedPvssInd1RandGame`. -/
public theorem succProbability_pvssInd1Rand_dlog_eq (shamir : Shamir.Params (ZMod q) Party)
    (I : Finset Party) (g : G) (hg : g ≠ 0) (S : ℕ) :
    (Game.succProbability (saltedPvssInd1RandGame (Salt := Salt) shamir I g
      (pvssInd1DlogAdversary shamir I g S)) : ℝ) = 1 / (q : ℝ) := by
  have hinner (x : (ZMod q)ˣ) (s : ZMod q) :
      ((PMF.uniformOfFintype (ZMod q)).bind fun u =>
        PMF.pure (decide (u • ((x : ZMod q) • g) =
          invSmul (q := q) g ((x : ZMod q) • g) • (s • g)))) true = (q : ENNReal)⁻¹ := by
    rw [invSmul_smul hg]
    have hiff (u : ZMod q) :
        u • ((x : ZMod q) • g) = (x : ZMod q) • (s • g) ↔ u = s := by
      simp only [smul_smul, (smul_left_injective (ZMod q) hg).eq_iff, mul_comm u (x : ZMod q),
        mul_right_inj' x.ne_zero]
    simp_rw [hiff]
    rw [PMF.bind_apply, tsum_eq_single s]
    · simp [PMF.uniformOfFintype_apply, ZMod.card]
    · intro u hu
      simp [hu]
  rw [Game.coe_succProbability, saltedPvssInd1RandGame, airomGame]
  have heq : (uniformOracle (SaltedPVSSDomain Salt Party G shamir.threshold) (ZMod q)).bind
      (fun H => ProbComp.eval ((saltedPvssInd1RandExp shamir I g
        ((pvssInd1DlogAdversary shamir I g S).online
          ((pvssInd1DlogAdversary shamir I g S).preprocess H))).run fun q => pure (H q))) true =
      (q : ENNReal)⁻¹ := by
    simp only [saltedPvssInd1RandExp, pvssInd1DlogAdversary, pvssInd1DlogOnline, run_bind,
      run_sample, run_query, run_pure, pure_bind, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, PVSS.deal, PVSS.dealCommit, PVSS.polyVec, Fin.cases_zero]
    exact pmf_bind_true_of_const _ _ fun _ =>
      pmf_bind_true_of_const _ _ fun _ =>
      pmf_bind_true_of_const _ _ fun x =>
      pmf_bind_true_of_const _ _ fun _ =>
      pmf_bind_true_of_const _ _ fun s =>
      pmf_bind_true_of_const _ _ fun _ =>
      pmf_bind_true_of_const _ _ fun _ => hinner x s
  rw [heq, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]

/-- Exact IND1 distinguishing advantage `1 - 1 / q` of `pvssInd1DlogAdversary`. -/
public theorem advantage_pvssInd1_dlog_eq (shamir : Shamir.Params (ZMod q) Party)
    (I : Finset Party) (g : G) (hg : g ≠ 0) (S : ℕ) :
    (Game.advantage
      (saltedPvssInd1RealGame (Salt := Salt) shamir I g (pvssInd1DlogAdversary shamir I g S))
      (saltedPvssInd1RandGame (Salt := Salt) shamir I g (pvssInd1DlogAdversary shamir I g S)) :
        ℝ) = 1 - 1 / (q : ℝ) := by
  have hq : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime q).one_le
  rw [Game.coe_advantage, succProbability_pvssInd1Real_dlog_eq_one shamir I g hg S,
    succProbability_pvssInd1Rand_dlog_eq shamir I g hg S, NNReal.coe_one, abs_of_nonneg]
  have : 1 / (q : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr hq
  linarith

/-- `pvssInd1DlogOnline` accepts with exact probability `1` in `saltedPvssDDHRealGame`. -/
public theorem succProbability_pvssDDHReal_dlog_eq_one {P : ℕ}
    (shamir : Shamir.Params (ZMod q) Party) (I J : Finset Party) (g : G) (hg : g ≠ 0)
    (O : BitFixingOracle (SaltedPVSSDomain Salt Party G shamir.threshold) (ZMod q) P) :
    Game.succProbability (saltedPvssDDHRealGame shamir I J g O (pvssInd1DlogOnline shamir I g)) =
      1 := by
  have hbody (x : (ZMod q)ˣ) (s : ZMod q) :
      saltedPvssDDHBody shamir I J g O (pvssInd1DlogOnline shamir I g)
        ((x : ZMod q) • g) (s • g) (((x : ZMod q) * s) • g) = PMF.pure true := by
    simp only [saltedPvssDDHBody, pvssInd1DlogOnline, run_pure, ProbComp.eval_pure,
      interpCoeffCommitOfShares_zero, invSmul_smul hg, smul_smul, decide_true, PMF.bind_const]
  have hgame : saltedPvssDDHRealGame shamir I J g O (pvssInd1DlogOnline shamir I g) =
      PMF.pure true := by
    simp only [saltedPvssDDHRealGame, hbody, PMF.bind_const]
  rw [hgame]
  simp [Game.succProbability]

/-- `pvssInd1DlogOnline` accepts with exact probability `1 / q` in `saltedPvssDDHRandGame`. -/
public theorem succProbability_pvssDDHRand_dlog_eq {P : ℕ}
    (shamir : Shamir.Params (ZMod q) Party) (I J : Finset Party) (g : G) (hg : g ≠ 0)
    (O : BitFixingOracle (SaltedPVSSDomain Salt Party G shamir.threshold) (ZMod q) P) :
    (Game.succProbability (saltedPvssDDHRandGame shamir I J g O (pvssInd1DlogOnline shamir I g)) :
      ℝ) = 1 / (q : ℝ) := by
  have hbody (x : (ZMod q)ˣ) (s u : ZMod q) :
      saltedPvssDDHBody shamir I J g O (pvssInd1DlogOnline shamir I g)
        ((x : ZMod q) • g) (s • g) (u • g) = PMF.pure (decide (u = (x : ZMod q) * s)) := by
    simp only [saltedPvssDDHBody, pvssInd1DlogOnline, run_pure, ProbComp.eval_pure,
      interpCoeffCommitOfShares_zero, invSmul_smul hg, smul_smul,
      (smul_left_injective (ZMod q) hg).eq_iff, PMF.bind_const]
  have hinner (x : (ZMod q)ˣ) (s : ZMod q) :
      ((PMF.uniformOfFintype (ZMod q)).bind fun u =>
        PMF.pure (decide (u = (x : ZMod q) * s))) true = (q : ENNReal)⁻¹ := by
    rw [PMF.bind_apply, tsum_eq_single ((x : ZMod q) * s)]
    · simp [PMF.uniformOfFintype_apply, ZMod.card]
    · intro u hu
      simp [hu]
  rw [Game.coe_succProbability, saltedPvssDDHRandGame]
  have heq : ((PMF.uniformOfFintype (ZMod q)ˣ).bind fun x =>
      (PMF.uniformOfFintype (ZMod q)).bind fun s =>
        (PMF.uniformOfFintype (ZMod q)).bind fun u =>
          saltedPvssDDHBody shamir I J g O (pvssInd1DlogOnline shamir I g)
            ((x : ZMod q) • g) (s • g) (u • g)) true = (q : ENNReal)⁻¹ :=
    pmf_bind_true_of_const _ _ fun x =>
      pmf_bind_true_of_const _ _ fun s => by
        simp_rw [hbody]
        exact hinner x s
  rw [heq, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]

/-- Exact DDH distinguishing advantage `1 - 1 / q` of `pvssInd1DlogOnline`. -/
public theorem advantage_pvssDDH_dlog_eq {P : ℕ}
    (shamir : Shamir.Params (ZMod q) Party) (I J : Finset Party) (g : G) (hg : g ≠ 0)
    (O : BitFixingOracle (SaltedPVSSDomain Salt Party G shamir.threshold) (ZMod q) P) :
    (Game.advantage
      (saltedPvssDDHRealGame shamir I J g O (pvssInd1DlogOnline shamir I g))
      (saltedPvssDDHRandGame shamir I J g O (pvssInd1DlogOnline shamir I g)) : ℝ) =
      1 - 1 / (q : ℝ) := by
  have hq : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime q).one_le
  rw [Game.coe_advantage, succProbability_pvssDDHReal_dlog_eq_one shamir I J g hg O,
    succProbability_pvssDDHRand_dlog_eq shamir I J g hg O, NNReal.coe_one, abs_of_nonneg]
  have : 1 / (q : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr hq
  linarith

end DlogBounds

end DlogDistinguisher

/-! ### Closed Winning / Distinguishing Witnesses for Every Security Game -/

/-- Closed negative witnesses for `saltedPvssInd1RealGame`, `saltedPvssInd1RandGame`,
`saltedPvssDDHRealGame`, and `saltedPvssDDHRandGame` on `ZMod 17`. -/
private example :
    haveI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let shamir := Shamir.zmodShamirParams (t := 1) (k := 3) (p := 17) (by decide) (by decide)
    let I : Finset (Fin 3) := {0}
    let A := pvssInd1DlogAdversary (Salt := BitString 8) shamir I (1 : ZMod 17) 0
    let O : BitFixingOracle (SaltedPVSSDomain (BitString 8) (Fin 3) (ZMod 17) shamir.threshold)
        (ZMod 17) 0 := ⟨∅, le_rfl, fun _ => 0⟩
    let B := pvssInd1DlogOnline (Salt := BitString 8) shamir I (1 : ZMod 17)
    (Game.succProbability (saltedPvssInd1RealGame shamir I (1 : ZMod 17) A) = 1 ∧
      0 < (Game.succProbability (saltedPvssInd1RandGame shamir I (1 : ZMod 17) A) : ℝ) ∧
      0 < (Game.advantage (saltedPvssInd1RealGame shamir I (1 : ZMod 17) A)
        (saltedPvssInd1RandGame shamir I (1 : ZMod 17) A) : ℝ)) ∧
    (Game.succProbability (saltedPvssDDHRealGame shamir I I (1 : ZMod 17) O B) = 1 ∧
      0 < (Game.succProbability (saltedPvssDDHRandGame shamir I I (1 : ZMod 17) O B) : ℝ) ∧
      0 < (Game.advantage (saltedPvssDDHRealGame shamir I I (1 : ZMod 17) O B)
        (saltedPvssDDHRandGame shamir I I (1 : ZMod 17) O B) : ℝ)) := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  intro shamir I A O B
  refine ⟨⟨succProbability_pvssInd1Real_dlog_eq_one shamir I (1 : ZMod 17) one_ne_zero 0, ?_, ?_⟩,
    ⟨succProbability_pvssDDHReal_dlog_eq_one shamir I I (1 : ZMod 17) one_ne_zero O, ?_, ?_⟩⟩
  · rw [succProbability_pvssInd1Rand_dlog_eq shamir I (1 : ZMod 17) one_ne_zero 0]
    norm_num
  · rw [advantage_pvssInd1_dlog_eq shamir I (1 : ZMod 17) one_ne_zero 0]
    norm_num
  · rw [succProbability_pvssDDHRand_dlog_eq shamir I I (1 : ZMod 17) one_ne_zero O]
    norm_num
  · rw [advantage_pvssDDH_dlog_eq shamir I I (1 : ZMod 17) one_ne_zero O]
    norm_num

end Cslib.Crypto.AIROM.SaltedPVSS
