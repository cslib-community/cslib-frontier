/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ProxyReEncryption.Scheme
public import CslibFrontier.Crypto.Computational.DiffieHellman.Decodable
public import CslibFrontier.Crypto.Computational.ElGamal.Decodable
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.PPT

/-!
# Asymptotic IND-CPA and PRE-CPA Security of `BBS` and `AFGH` Proxy Re-Encryption

This module proves asymptotic concrete-parameter word-level security for the `BBS` and `AFGH` proxy
re-encryption schemes defined in `CslibFrontier.Crypto.Computational.ProxyReEncryption.Scheme`:

1. **`BBS` (`Cslib.Crypto.PrimeOrderGroupFamily.DDH`)**: solely under `PrimeOrderGroupFamily.DDH`,
   we prove `INDCPAOn` (arbitrary polytime-recognizable encoded domains and
   `DecodablePrimeOrderGroupFamily.isElem`), `INDCPA`, `WordINDCPA`, and `WordINDCPAOracle` for
   single-key encryption, as well as honest-delegatee PRE-CPA (`bbsPreKeyGen`,
   `bbsPreEncryptEncoded`, `bbsPreEncryptBit`, bitwise words) exposing `(pkA, pkB, rk_{A → B})`.
2. **`AFGH` Level 1 (`Cslib.Crypto.PairingGroupFamily.DecisionBDH`)**: for symmetric pairings
   `P.G₁ = P.G₀.self`, solely under `PairingGroupFamily.DecisionBDH`, we prove `INDCPAOn`,
   `INDCPA`, `WordINDCPA`, and `WordINDCPAOracle` for level-1 encryption, together with
   corrupt-delegator level-1 PRE-CPA (`afghLevel1PreKeyGen`, `afghLevel1PreEncryptEncoded`,
   `afghLevel1PreEncryptBit`) exposing `(pkB, skC, pkC, rk_{C → B})`.
3. **`AFGH` Level 2 (`Cslib.Crypto.ProxyReEncryption.InvDBDH`)**: for symmetric pairings
   `P.G₁ = P.G₀.self`, under the novel inverse-exponent assumption `InvDBDH`
   (`(1ⁿ, d, α • g₀, α⁻¹ • gT)` vs `(1ⁿ, d, α • g₀, δ • gT)`), we prove `INDCPAOn`, `INDCPA`,
   `WordINDCPA`, and `WordINDCPAOracle` for level-2 encryption, together with honest-delegatee
   level-2 PRE-CPA (`afghLevel2PreKeyGen`, `afghLevel2PreEncryptEncoded`, `afghLevel2PreEncryptBit`)
   exposing `(pkA, pkB, rk_{A → B})`.

Free `1 / order` negligibility lemmas (`DDH.negligible_inv_order`,
`DecisionBDH.negligible_inv_order`, `InvDBDH.negligible_inv_order`) eliminate separate group-order
decay hypotheses from every asymptotic security endpoint.
-/

public section

namespace Cslib.Crypto.ProxyReEncryption

open Probability Turing.MultiTapeTM Encryption
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Shared `zeroNonZero`, uniform-bijection, and `INDCPAOn` reduction helpers -/

section Helpers

/-- Shared two-draw event `a = 0 ∧ b ≠ 0` on `ZMod q` (probability `(q - 1) / q²`). -/
noncomputable def zeroAndNeZeroPMF (q : ℕ) [NeZero q] : Game :=
  (PMF.uniformOfFintype (ZMod q)).bind fun a : ZMod q =>
    (PMF.uniformOfFintype (ZMod q)).bind fun b : ZMod q =>
      PMF.pure (decide (a = 0) && decide (b ≠ 0))

private theorem zeroAndNeZeroPMF_apply_true (q : ℕ) [NeZero q] :
    (zeroAndNeZeroPMF q) true = ((1 : ℝ≥0∞) / q) * (((q - 1 : ℕ) : ℝ≥0∞) / q) := by
  simp only [zeroAndNeZeroPMF, PMF.bind_apply, PMF.uniformOfFintype_apply, ZMod.card,
    PMF.pure_apply, tsum_fintype]
  rw [Finset.sum_eq_single (0 : ZMod q)]
  · rw [one_div, Finset.mul_sum]
    trans ∑ x : ZMod q, if x ≠ 0 then (q : ℝ≥0∞)⁻¹ * (q : ℝ≥0∞)⁻¹ else 0
    · refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x = 0 <;> simp [hx]
    · classical
      simp [Finset.sum_ite, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _),
        ZMod.card, div_eq_mul_inv]
      ring
  · intro b _ hb
    trans (q : ℝ≥0∞)⁻¹ * 0
    · congr 1
      exact Finset.sum_eq_zero fun x _ => by simp [hb]
    · simp
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- `Game.succProbability (zeroAndNeZeroPMF q)` equals `(q - 1 : ℝ≥0) / q ^ 2`. -/
theorem succProbability_zeroAndNeZeroPMF (q : ℕ) [NeZero q] :
    Game.succProbability (zeroAndNeZeroPMF q) = ((q - 1 : ℕ) : ℝ≥0) / (q : ℝ≥0) ^ 2 := by
  rw [Game.succProbability, zeroAndNeZeroPMF_apply_true, ENNReal.toNNReal_mul,
    ENNReal.toNNReal_div, ENNReal.toNNReal_div, ENNReal.toNNReal_one, ENNReal.toNNReal_natCast,
    ENNReal.toNNReal_natCast]
  ring

private theorem inv_order_le_two_mul_zeroAndNeZeroPMF {q : ℕ} [NeZero q] (hq : q.Prime) :
    (q : ℝ≥0)⁻¹ ≤ 2 * Game.succProbability (zeroAndNeZeroPMF q) := by
  rw [succProbability_zeroAndNeZeroPMF, ← NNReal.coe_le_coe]
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
  have hm1 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by rw [Nat.cast_sub hq.pos, Nat.cast_one]
  rw [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_natCast,
    NNReal.coe_inv, NNReal.coe_natCast, hm1, mul_div_assoc', le_div_iff₀ (by positivity)]
  calc (q : ℝ)⁻¹ * (q : ℝ) ^ 2 = (q : ℝ) := by field_simp
    _ ≤ 2 * ((q : ℝ) - 1) := by linarith

private theorem negligible_inv_order_of_zero_and_ne_zero {D : Type*} {d : ℕ → D}
    {order : D → ℕ} (hprime : ∀ x : D, (order x).Prime) {realG randG : ℕ → Game}
    (hzero : ∀ n, Game.succProbability (realG n) = 0)
    (hrand : ∀ n, Game.succProbability (randG n) =
      ((order (d n) - 1 : ℕ) : ℝ≥0) / (order (d n) : ℝ≥0) ^ 2)
    (hneg : Negligible fun n => Game.advantage (realG n) (randG n)) :
    Negligible fun n => (order (d n) : ℝ≥0)⁻¹ := by
  have hadv : ∀ n, Game.succProbability (randG n) = Game.advantage (realG n) (randG n) := fun n =>
    by simp [Game.advantage, hzero n]
  negligible using fun n => by
    have : NeZero (order (d n)) := ⟨(hprime (d n)).ne_zero⟩
    exact (inv_order_le_two_mul_zeroAndNeZeroPMF (hprime (d n))).trans_eq (by
      rw [succProbability_zeroAndNeZeroPMF, ← hrand n, hadv n])

private theorem isPPTOn_zeroAndNeZeroTest {α : Type} {enc : α ↪ List Bool}
    {u z u0 z0 : α → List Bool}
    (hu : ComputableInPolyTime u enc encBits) (hz : ComputableInPolyTime z enc encBits)
    (hu0 : ComputableInPolyTime u0 enc encBits) (hz0 : ComputableInPolyTime z0 enc encBits) :
    IsPPTOn enc encBool fun a => pure (decide (u a = u0 a) && decide (z a ≠ z0 a)) :=
  ((hu.decide_eq' hu0).bool_and' (hz.decide_ne hz0)).isPPTOn

private theorem bind_uniform_mul_left {q : ℕ} [Fact q.Prime] {a : ZMod q} (ha : a ≠ 0)
    (f : ZMod q → Game) :
    (PMF.uniformOfFintype (ZMod q)).bind (fun x => f (a * x)) =
      (PMF.uniformOfFintype (ZMod q)).bind f :=
  Probability.PMF.uniformOfFintype_bind_bijective (mul_right_injective₀ ha).bijective_of_finite
    fun _ => rfl

private theorem smul_generator_eq_zero_iff (F : PrimeOrderGroupFamily) (d : F.Desc)
    (α : ZMod (F.order d)) :
    α • F.generator d = 0 ↔ α = 0 := by
  simpa only [zero_smul] using (F.smul_generator_injective d).eq_iff (a := α) (b := 0)

private theorem bind_uniform_add_mul_smul_eq (q : ℕ) [Fact q.Prime] {G : Type} [AddCommGroup G]
    [Module (ZMod q) G] (g m : G) (hm : ∃ x₀ : ZMod q, x₀ • g = m) {c : ZMod q} (hc : c ≠ 0)
    (k : G → Game) :
    (PMF.uniformOfFintype (ZMod q)).bind (fun x => k (m + (c * x) • g)) =
      (PMF.uniformOfFintype (ZMod q)).bind (fun y => k (y • g)) := by
  obtain ⟨x₀, rfl⟩ := hm
  have hinj : Function.Injective (fun x : ZMod q => x₀ + c * x) := fun x y h =>
    mul_left_cancel₀ hc (add_left_cancel h)
  refine Probability.PMF.uniformOfFintype_bind_bijective hinj.bijective_of_finite fun x => ?_
  rw [add_smul]

/-- Generic bit-guessing reduction wrapper: runs `adversary.choose n pk`, filters by `valid`,
constructs a challenge ciphertext via `mkCt` on `if bit then m₁ else m₀`, and runs
`adversary.guess`. -/
private noncomputable def runCPAOnReduction {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool) (bit : Bool)
    (adversary : AdversaryOf Msg) (pk : List Bool) (n : ℕ)
    (mkCt : Msg → ProbComp (List Bool)) : ProbComp Bool := do
  let choice ← adversary.choose n pk
  if valid n pk (ChoiceOut.msg₀ choice) (ChoiceOut.msg₁ choice) then
    let ct ← mkCt (if bit then ChoiceOut.msg₁ choice else ChoiceOut.msg₀ choice)
    adversary.guess n (ChoiceOut.state choice) ct
  else pure false

private noncomputable def runCPAOnGame {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool) (bit : Bool)
    (adversary : AdversaryOf Msg) (pk : List Bool) (n : ℕ)
    (ctLaw : Msg → PMF (List Bool)) : Game :=
  (ProbComp.eval (adversary.choose n pk)).bind fun choice =>
    if valid n pk (ChoiceOut.msg₀ choice) (ChoiceOut.msg₁ choice) then
      (ctLaw (if bit then ChoiceOut.msg₁ choice else ChoiceOut.msg₀ choice)).bind fun ct =>
        ProbComp.eval (adversary.guess n (ChoiceOut.state choice) ct)
    else PMF.pure false

private theorem eval_runCPAOnReduction {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool) (bit : Bool)
    (adversary : AdversaryOf Msg) (pk : List Bool) (n : ℕ)
    (mkCt : Msg → ProbComp (List Bool)) :
    ProbComp.eval (runCPAOnReduction valid bit adversary pk n mkCt) =
      runCPAOnGame valid bit adversary pk n (fun m => ProbComp.eval (mkCt m)) := by
  simp only [runCPAOnReduction, runCPAOnGame, pmf_norm, apply_ite ProbComp.eval]

private theorem eval_gameOn_eq_bind_runCPAOnGame {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (adversary : AdversaryOf Msg) (bit : Bool) (n : ℕ) :
    ProbComp.eval (gameOn valid keyGen encrypt adversary bit n) =
      ((ProbComp.eval (keyGen n)).map Prod.fst).bind fun pk =>
        runCPAOnGame valid bit adversary pk n fun m => ProbComp.eval (encrypt n pk m) := by
  simp only [gameOn, runCPAOnGame, pmf_norm, apply_ite ProbComp.eval]

private theorem runCPAOnGame_bind_right {Msg α : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool) (bit : Bool)
    (adversary : AdversaryOf Msg) (pk : List Bool) (n : ℕ)
    (p : PMF α) (ctLaw : Msg → α → PMF (List Bool)) :
    runCPAOnGame valid bit adversary pk n (fun m => p.bind (ctLaw m)) =
      p.bind fun x => runCPAOnGame valid bit adversary pk n (fun m => ctLaw m x) := by
  simp only [runCPAOnGame]
  rw [PMF.bind_comm]
  refine PMF.bind_congr_on_support _ _ _ fun choice _ => ?_
  by_cases hv : valid n pk (ChoiceOut.msg₀ choice) (ChoiceOut.msg₁ choice) = true
  · simp only [hv, ↓reduceIte, PMF.bind_bind]
  · simp [hv, PMF.bind_const]

private theorem runCPAOnGame_bind_uniform_hide (F : PrimeOrderGroupFamily) (d : F.Desc)
    {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    (adversary : AdversaryOf (List Bool)) (pk : List Bool) (n : ℕ)
    (hsound : ∀ m₀ m₁, valid n pk m₀ m₁ = true →
      m₀ ∈ Set.range (F.encode d) ∧ m₁ ∈ Set.range (F.encode d))
    {c : ZMod (F.order d)} (hc : c ≠ 0) (wrap : List Bool → PMF (List Bool)) (bit : Bool) :
    have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
    (PMF.uniformOfFintype (ZMod (F.order d))).bind (fun x =>
      runCPAOnGame valid bit adversary pk n fun m =>
        wrap (F.add (d, m, F.encode d ((c * x) • F.generator d)))) =
      (ProbComp.eval (adversary.choose n pk)).bind fun choice =>
        if valid n pk (ChoiceOut.msg₀ choice) (ChoiceOut.msg₁ choice) then
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun y =>
            (wrap (F.encode d (y • F.generator d))).bind fun ct =>
              ProbComp.eval (adversary.guess n (ChoiceOut.state choice) ct)
        else PMF.pure false := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  simp only [runCPAOnGame]
  rw [PMF.bind_comm]
  refine PMF.bind_congr_on_support _ _ _ fun choice _ => ?_
  by_cases hv : valid n pk (ChoiceOut.msg₀ choice) (ChoiceOut.msg₁ choice) = true
  · simp only [hv, ↓reduceIte]
    obtain ⟨⟨e₀, he₀⟩, ⟨e₁, he₁⟩⟩ :=
      hsound (ChoiceOut.msg₀ choice) (ChoiceOut.msg₁ choice) hv
    let e := if bit then e₁ else e₀
    have he :
        (if bit then ChoiceOut.msg₁ choice else ChoiceOut.msg₀ choice) = F.encode d e := by
      cases bit <;> simp [e, he₀, he₁]
    simp only [he, F.add_encode]
    exact bind_uniform_add_mul_smul_eq (F.order d) (F.generator d) e
      (F.smul_generator_surjective d e) hc fun g =>
        (wrap (F.encode d g)).bind fun ct =>
          ProbComp.eval (adversary.guess n (ChoiceOut.state choice) ct)
  · simp [hv, PMF.bind_const]

private theorem isPPTOn_runCPAOnReduction {Chall Msg : Type} {encC : Chall ↪ List Bool}
    {encMsg : Msg ↪ List Bool}
    {sec : Chall → ℕ} {pk : Chall → List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool} {bit : Bool}
    {adversary : AdversaryOf Msg}
    {mkCt : Chall → Msg → ProbComp (List Bool)}
    (hsec : ComputableInPolyTime sec encC encUnary)
    (hpk : ComputableInPolyTime pk encC encBits)
    (hvalid : ComputableInPolyTime
      (fun p : ℕ × List Bool × Msg × Msg => valid p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encChallengePairInput encMsg) encBool)
    (hmkCt : IsPPTOn (encProd encC encMsg) encBits fun x => mkCt x.1 x.2)
    (hA : adversary.IsPPT encMsg) :
    IsPPTOn encC encBool fun x =>
      runCPAOnReduction valid bit adversary (pk x) (sec x) (mkCt x) := by
  let EMid := encProd encC (encChoiceOut encMsg)
  have hchoose : IsPPTOn encC (encChoiceOut encMsg) fun x => adversary.choose (sec x) (pk x) :=
    hA.choose.on.preprocess (hsec.prod hpk)
  have hsec1 : ComputableInPolyTime (fun q : Chall × ChoiceOut Msg => sec q.1) EMid encUnary :=
    hsec.comp (ComputableInPolyTime.fst _ _)
  have hpk1 : ComputableInPolyTime (fun q : Chall × ChoiceOut Msg => pk q.1) EMid encBits :=
    hpk.comp (ComputableInPolyTime.fst _ _)
  have hm₀ : ComputableInPolyTime
      (fun q : Chall × ChoiceOut Msg => ChoiceOut.msg₀ q.2) EMid encMsg := by
    dsimp only [EMid, encChoiceOut]; fun_prop
  have hm₁ : ComputableInPolyTime
      (fun q : Chall × ChoiceOut Msg => ChoiceOut.msg₁ q.2) EMid encMsg := by
    dsimp only [EMid, encChoiceOut]; fun_prop
  have hst : ComputableInPolyTime
      (fun q : Chall × ChoiceOut Msg => ChoiceOut.state q.2) EMid encBits := by
    dsimp only [EMid, encChoiceOut]; fun_prop
  have hcond := hvalid.comp (hsec1.prod (hpk1.prod (hm₀.prod hm₁)))
  have hmsg : ComputableInPolyTime
      (fun q : Chall × ChoiceOut Msg =>
        if bit then ChoiceOut.msg₁ q.2 else ChoiceOut.msg₀ q.2) EMid encMsg := by
    cases bit
    · simpa only [Bool.false_eq_true, ↓reduceIte] using hm₀
    · simpa only [↓reduceIte] using hm₁
  have hct : IsPPTOn EMid encBits fun q =>
      mkCt q.1 (if bit then ChoiceOut.msg₁ q.2 else ChoiceOut.msg₀ q.2) :=
    hmkCt.preprocess ((ComputableInPolyTime.fst encC _).prod hmsg)
  have hguess : IsPPTOn (encProd EMid encBits) encBool fun r =>
      adversary.guess (sec r.1.1) (ChoiceOut.state r.1.2) r.2 :=
    hA.guess.preprocess
      ((hsec1.comp (ComputableInPolyTime.fst _ _)).prod
        ((hst.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _)))
  have hbranch : IsPPTOn EMid encBool fun q =>
      mkCt q.1 (if bit then ChoiceOut.msg₁ q.2 else ChoiceOut.msg₀ q.2) >>= fun ct =>
        adversary.guess (sec q.1) (ChoiceOut.state q.2) ct :=
    hct.bind_with (second := fun q ct => adversary.guess (sec q.1) (ChoiceOut.state q.2) ct) hguess
  exact hchoose.bind_with ((IsPPTOn.cond hcond hbranch
    (ComputableInPolyTime.const false).isPPTOn).congr fun _ => by
      simp only [apply_ite ProbComp.eval, Function.comp_apply, pmf_norm])

private theorem advantage_indcpaOn_of_symmetric_hop (gF gT rF rT iF iT : Game)
    {B R : ℝ≥0} (hRF : Game.advantage gF rF ≤ B) (hRT : Game.advantage gT rT ≤ B)
    (hI : Game.advantage iF iT ≤ R) :
    Game.advantage gF gT ≤ Game.advantage rF iF + Game.advantage rT iT + (R + (B + B)) := by
  have h1 : Game.advantage gF rT ≤
      Game.advantage gF iF + (Game.advantage iF iT + Game.advantage iT rT) :=
    (Game.advantage_triangle gF iF rT).trans (add_le_add le_rfl (Game.advantage_triangle iF iT rT))
  have h2 : Game.advantage gF gT ≤ Game.advantage gF rT + Game.advantage rT gT :=
    Game.advantage_triangle gF rT gT
  have h3 : Game.advantage gF iF ≤ B + Game.advantage rF iF :=
    (Game.advantage_triangle gF rF iF).trans (add_le_add hRF le_rfl)
  rw [Game.advantage_comm iT rT] at h1
  rw [Game.advantage_comm rT gT] at h2
  calc Game.advantage gF gT
      ≤ Game.advantage gF rT + Game.advantage gT rT := h2
    _ ≤ (Game.advantage gF iF + (Game.advantage iF iT + Game.advantage rT iT)) + B :=
          add_le_add h1 hRT
    _ ≤ ((B + Game.advantage rF iF) + (R + Game.advantage rT iT)) + B :=
          add_le_add (add_le_add h3 (add_le_add hI le_rfl)) le_rfl
    _ = Game.advantage rF iF + Game.advantage rT iT + (R + (B + B)) := by ring

private theorem negligible_const_zero : Negligible (fun _ => (0 : ℝ≥0)) := fun p => by
  simp

private theorem indcpaOn_of_symmetric_reduction
    {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    (adv : AdversaryOf (List Bool))
    (realG randG : Bool → ℕ → Game) {B R : ℕ → ℝ≥0}
    (hB : Negligible B) (hR : Negligible R)
    (hReal : ∀ bit n, Game.advantage (ProbComp.eval (gameOn valid keyGen encrypt adv bit n))
      (realG bit n) ≤ B n)
    (hRand : ∀ n, Game.advantage (randG false n) (randG true n) ≤ R n)
    (hF : Negligible fun n => Game.advantage (realG false n) (randG false n))
    (hT : Negligible fun n => Game.advantage (realG true n) (randG true n)) :
    Negligible (Encryption.advantage (gameOn valid keyGen encrypt adv)) := by
  negligible using fun n =>
    advantage_indcpaOn_of_symmetric_hop _ _ _ _ _ _ (hReal false n) (hReal true n) (hRand n)

private theorem bbs_rekey_natCast_val_eq (q : ℕ) (hq : q.Prime) {a t : ZMod q} (ha : a ≠ 0) :
    BinaryGcd.modInv a.val q * (a * t).val % q = t.val := by
  have : Fact q.Prime := ⟨hq⟩
  have ha0 : 0 < a.val := ZMod.val_pos.mpr ha
  have halt : a.val < q := ZMod.val_lt a
  have hinv := natCast_modInv_eq_inv hq ha0 halt
  have h1 : ((BinaryGcd.modInv a.val q * (a * t).val % q : ℕ) : ZMod q) = t := by
    push_cast [ZMod.natCast_mod, hinv, ZMod.natCast_zmod_val]
    rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
  calc BinaryGcd.modInv a.val q * (a * t).val % q
      = ((BinaryGcd.modInv a.val q * (a * t).val % q : ℕ) : ZMod q).val :=
          (ZMod.val_cast_of_lt (Nat.mod_lt _ hq.pos)).symm
    _ = t.val := congrArg ZMod.val h1

private def validGroupBit (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) (n : ℕ) (_ : List Bool)
    (m₀ m₁ : List Bool) : Bool :=
  decide (m₀ = F.encode (d n) 0 ∨ m₀ = F.encode (d n) (F.generator (d n))) &&
    decide (m₁ = F.encode (d n) 0 ∨ m₁ = F.encode (d n) (F.generator (d n)))

private theorem computableInPolyTime_validGroupBit {F : PrimeOrderGroupFamily} {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    ComputableInPolyTime (fun p : ℕ × List Bool × List Bool × List Bool =>
      validGroupBit F d p.1 p.2.1 p.2.2.1 p.2.2.2) (encChallengePairInput encBits) encBool := by
  let E := encChallengePairInput encBits
  have hn : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool × List Bool => p.1)
      E encUnary := ComputableInPolyTime.fst _ _
  have hrest := ComputableInPolyTime.snd encUnary (encProd encBits (encProd encBits encBits))
  have hm₀ : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool × List Bool => p.2.2.1)
      E encBits := hrest.snd'.fst'
  have hm₁ : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool × List Bool => p.2.2.2)
      E encBits := hrest.snd'.snd'
  have hd1 := hd.comp hn
  have hz := F.computableInPolyTime_encode_zero hd1
  have hg := F.computableInPolyTime_encode_generator hd1
  exact ((hm₀.decide_eq' hz).decide_or (hm₀.decide_eq' hg)).bool_and'
    ((hm₁.decide_eq' hz).decide_or (hm₁.decide_eq' hg))

private theorem sound_validGroupBit {F : PrimeOrderGroupFamily} (d : ℕ → F.Desc)
    (n : ℕ) (pk m₀ m₁ : List Bool) (hv : validGroupBit F d n pk m₀ m₁ = true) :
    m₀ ∈ Set.range (F.encode (d n)) ∧ m₁ ∈ Set.range (F.encode (d n)) := by
  simp only [validGroupBit, Bool.and_eq_true, decide_eq_true_eq] at hv
  constructor
  · rcases hv.1 with rfl | rfl <;> exact ⟨_, rfl⟩
  · rcases hv.2 with rfl | rfl <;> exact ⟨_, rfl⟩

private theorem indcpaBit_of_indcpaOn_encoded
    {F : PrimeOrderGroupFamily} {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encEncoded : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    (henc : ∀ valid : ℕ → List Bool → List Bool → List Bool → Bool,
      ComputableInPolyTime (fun p : ℕ × List Bool × List Bool × List Bool =>
        valid p.1 p.2.1 p.2.2.1 p.2.2.2) (encChallengePairInput encBits) encBool →
      (∀ n pk m₀ m₁, valid n pk m₀ m₁ = true →
        m₀ ∈ Set.range (F.encode (d n)) ∧ m₁ ∈ Set.range (F.encode (d n))) →
      INDCPAOn valid encBits keyGen encEncoded) :
    INDCPA keyGen (fun n pk b => encEncoded n pk (encodeGroupBit F (d n) b)) := by
  have hEnc := henc (validGroupBit F d) (computableInPolyTime_validGroupBit hd)
    (sound_validGroupBit d)
  intro adv hA
  let advEnc : AdversaryOf (List Bool) :=
    { choose := fun n pk => (fun c => ((encodeGroupBit F (d n) (ChoiceOut.msg₀ c),
          encodeGroupBit F (d n) (ChoiceOut.msg₁ c)), ChoiceOut.state c)) <$> adv.choose n pk
      guess := adv.guess }
  have hAEnc : advEnc.IsPPT encBits := by
    refine ⟨?_, hA.guess⟩
    have hin := ComputableInPolyTime.fst (encProd encUnary encBits) (encChoiceOut encBool)
    have hd1 := hd.comp hin.fst'
    have hm₀ : ComputableInPolyTime (fun q : (ℕ × List Bool) × ChoiceOut Bool =>
        ChoiceOut.msg₀ q.2) (encProd (encProd encUnary encBits) (encChoiceOut encBool)) encBool :=
      by dsimp only [encChoiceOut]; fun_prop
    have hm₁ : ComputableInPolyTime (fun q : (ℕ × List Bool) × ChoiceOut Bool =>
        ChoiceOut.msg₁ q.2) (encProd (encProd encUnary encBits) (encChoiceOut encBool)) encBool :=
      by dsimp only [encChoiceOut]; fun_prop
    have hst : ComputableInPolyTime (fun q : (ℕ × List Bool) × ChoiceOut Bool =>
        ChoiceOut.state q.2) (encProd (encProd encUnary encBits) (encChoiceOut encBool)) encBits :=
      by dsimp only [encChoiceOut]; fun_prop
    exact hA.choose.on.map_with (((computableInPolyTime_encodeGroupBit hd1 hm₀).prod
      (computableInPolyTime_encodeGroupBit hd1 hm₁)).prod hst)
  have hgame (bit : Bool) (n : ℕ) :
      ProbComp.eval (game keyGen (fun n pk b => encEncoded n pk (encodeGroupBit F (d n) b))
        adv bit n) =
        ProbComp.eval (gameOn (validGroupBit F d) keyGen encEncoded advEnc bit n) := by
    simp only [game, gameOn, advEnc, pmf_norm, apply_ite ProbComp.eval]
    refine PMF.bind_congr_on_support _ _ _ fun keys _ =>
      PMF.bind_congr_on_support _ _ _ fun choice _ => ?_
    have hv : validGroupBit F d n keys.1 (encodeGroupBit F (d n) (ChoiceOut.msg₀ choice))
        (encodeGroupBit F (d n) (ChoiceOut.msg₁ choice)) = true := by
      cases hm0 : ChoiceOut.msg₀ choice <;> cases hm1 : ChoiceOut.msg₁ choice <;>
        simp [validGroupBit, encodeGroupBit]
    cases bit <;> simp [hv]
  simpa only [Encryption.advantage, hgame false, hgame true] using hEnc advEnc hAEnc

end Helpers

/-! ### Novel inverse-exponent assumption `InvDBDH` for `AFGH` level-2 security -/

/-- The input of an `InvDBDH` distinguisher: security parameter `n`, group parameters `d`, base
public key element `u₀ : P.G₀.Carrier d`, and candidate target element `z : P.GT.Carrier d`. -/
structure InvDBDHInput (P : PairingGroupFamily) where
  /-- Security parameter passed in unary. -/
  secParam : ℕ
  /-- Pairing group description. -/
  groupParameters : P.G₀.Desc
  /-- Public element `α • g₀`. -/
  basePublic : P.G₀.Carrier groupParameters
  /-- Candidate target element (`α⁻¹ • gT` in real, independent `δ • gT` in random). -/
  candidateTarget : P.GT.Carrier groupParameters

/-- Framing encoding of `InvDBDHInput P`. -/
enc_structure encInvDBDHInput (P : PairingGroupFamily) : InvDBDHInput P where
  secParam : encUnary, groupParameters : P.G₀.encDesc,
  basePublic : (P.G₀.encode groupParameters) using (P.G₀.encode_injective groupParameters),
  candidateTarget : (P.GT.encode groupParameters) using (P.GT.encode_injective groupParameters)

/-- Distinguisher for `InvDBDH`. -/
abbrev InvDBDHDistinguisher (P : PairingGroupFamily) : Type :=
  ℕ → (d : P.G₀.Desc) → P.G₀.Carrier d → P.GT.Carrier d → ProbComp Bool

/-- Uniform strict-PPT predicate on `InvDBDHDistinguisher P`. -/
def InvDBDHDistinguisher.IsPPT {P : PairingGroupFamily}
    (distinguisher : InvDBDHDistinguisher P) : Prop :=
  IsPPTOn (encInvDBDHInput P) encBool fun x =>
    distinguisher x.secParam x.groupParameters x.basePublic x.candidateTarget

/-- Composition lemma: an `InvDBDHDistinguisher.IsPPT` distinguisher run on polytime-computed
inputs is uniform strict PPT. -/
theorem InvDBDHDistinguisher.IsPPT.comp {P : PairingGroupFamily}
    {distinguisher : InvDBDHDistinguisher P} (hD : distinguisher.IsPPT)
    {α : Type} {enc : α ↪ List Bool} {n : α → ℕ} {d : α → P.G₀.Desc}
    {u : (a : α) → P.G₀.Carrier (d a)} {z : (a : α) → P.GT.Carrier (d a)}
    (hn : ComputableInPolyTime n enc encUnary)
    (hd : ComputableInPolyTime d enc P.G₀.encDesc)
    (hu : ComputableInPolyTime (fun a => P.G₀.encode (d a) (u a)) enc encBits)
    (hz : ComputableInPolyTime (fun a => P.GT.encode (d a) (z a)) enc encBits) :
    IsPPTOn enc encBool fun a => distinguisher (n a) (d a) (u a) (z a) :=
  IsPPTOn.preprocess hD (encInvDBDHInput_mk_polyTime P hn hd hu hz)

/-- Real experiment of `InvDBDH` inside one group `d`: draws `α ← ZMod (P.G₀.order d)` uniformly
and runs `D` on `(α • g₀, α⁻¹ • gT)` (where `0⁻¹ = 0`). -/
noncomputable def invDbdhRealExperiment (P : PairingGroupFamily) (d : P.G₀.Desc)
    (D : P.G₀.Carrier d → P.GT.Carrier d → ProbComp Bool) : Game :=
  (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
    ProbComp.eval (D (α • P.G₀.generator d) (α⁻¹ • P.GT.generator d))

/-- Random experiment of `InvDBDH` inside one group `d`: draws independent `α, δ ← ZMod q` and
runs `D` on `(α • g₀, δ • gT)`. -/
noncomputable def invDbdhRandomExperiment (P : PairingGroupFamily) (d : P.G₀.Desc)
    (D : P.G₀.Carrier d → P.GT.Carrier d → ProbComp Bool) : Game :=
  (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
    (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun δ =>
      ProbComp.eval (D (α • P.G₀.generator d) (δ • P.GT.generator d))

/-- Real `InvDBDH` game averaged over `setup n`. -/
noncomputable def invDbdhRealGame (P : PairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc)
    (D : InvDBDHDistinguisher P) (n : ℕ) : Game :=
  (setup n).bind fun d => invDbdhRealExperiment P d (D n d)

/-- Random `InvDBDH` game averaged over `setup n`. -/
noncomputable def invDbdhRandomGame (P : PairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc)
    (D : InvDBDHDistinguisher P) (n : ℕ) : Game :=
  (setup n).bind fun d => invDbdhRandomExperiment P d (D n d)

/-- The Decisional Inverse Bilinear Diffie–Hellman assumption (`InvDBDH`) for pairing family `P`
and setup law `setup`: every uniform strict-PPT distinguisher has negligible advantage separating
`(1ⁿ, d, α • g₀, α⁻¹ • gT)` from `(1ⁿ, d, α • g₀, δ • gT)` for uniform `α, δ ← ZMod (order d)`.
This assumption is novel to this library; it adapts the `1`-DBDHI target assumption used for
level-2 ciphertext security in the AFGH pairing-based proxy re-encryption scheme over symmetric
bilinear groups. -/
def InvDBDH (P : PairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc) : Prop :=
  Game.Indistinguishable (invDbdhRealGame P setup) (invDbdhRandomGame P setup)
    InvDBDHDistinguisher.IsPPT

/-! ### Free `1 / order` negligibility for `DDH`, `DecisionBDH`, and `InvDBDH` -/

/-- Uniform strict-PPT `InvDBDH` distinguisher accepting iff `u₀ = 0 ∧ z ≠ 0`. -/
def invDbdhZeroNonZeroTest (P : PairingGroupFamily) : InvDBDHDistinguisher P :=
  fun _ _ u z => pure (decide (u = 0) && decide (z ≠ 0))

/-- `invDbdhZeroNonZeroTest` is uniform strict PPT. -/
theorem isPPT_invDbdhZeroNonZeroTest (P : PairingGroupFamily) :
    (invDbdhZeroNonZeroTest P).IsPPT := by
  have hid := ComputableInPolyTime.id' (encIn := encInvDBDHInput P)
  have hd := encInvDBDHInput_groupParameters_polyTime P hid
  exact (isPPTOn_zeroAndNeZeroTest (encInvDBDHInput_basePublic_polyTime P hid)
    (encInvDBDHInput_candidateTarget_polyTime P hid) (P.G₀.computableInPolyTime_encode_zero hd)
    (P.GT.toFamily.computableInPolyTime_encode_zero hd)).congr fun x => by
    simp only [invDbdhZeroNonZeroTest, ProbComp.eval_pure, ne_eq,
      (P.G₀.encode_injective _).eq_iff, (P.GT.encode_injective _).eq_iff]

/-- On the real `InvDBDH` game, `invDbdhZeroNonZeroTest` succeeds with probability `0` because
`α = 0` forces `α⁻¹ = 0`. -/
theorem succProbability_invDbdhRealGame_zeroNonZero (P : PairingGroupFamily)
    (d : P.G₀.Desc) (n : ℕ) :
    Game.succProbability (invDbdhRealGame P (fun _ => PMF.pure d)
      (invDbdhZeroNonZeroTest P) n) = 0 := by
  have hcond : ∀ α : ZMod (P.G₀.order d),
      (decide (α • P.G₀.generator d = 0) && decide (α⁻¹ • P.GT.generator d ≠ 0)) = false := by
    intro α
    simp only [ne_eq, smul_generator_eq_zero_iff P.G₀, smul_generator_eq_zero_iff P.GT.toFamily]
    by_cases ha : α = 0 <;> simp [ha]
  simp only [invDbdhRealGame, PMF.pure_bind, invDbdhRealExperiment,
    invDbdhZeroNonZeroTest, ProbComp.eval_pure, hcond, PMF.bind_const]
  simp [Game.succProbability]

/-- On random `InvDBDH`, `invDbdhZeroNonZeroTest` has probability `(q - 1) / q²`. -/
theorem succProbability_invDbdhRandomGame_zeroNonZero (P : PairingGroupFamily)
    (d : P.G₀.Desc) (n : ℕ) :
    Game.succProbability (invDbdhRandomGame P (fun _ => PMF.pure d)
      (invDbdhZeroNonZeroTest P) n) =
      ((P.G₀.order d - 1 : ℕ) : ℝ≥0) / (P.G₀.order d : ℝ≥0) ^ 2 := by
  have hpmf : invDbdhRandomGame P (fun _ => PMF.pure d) (invDbdhZeroNonZeroTest P) n =
      zeroAndNeZeroPMF (P.G₀.order d) := by
    have hcond : ∀ α δ : ZMod (P.G₀.order d),
        (decide (α • P.G₀.generator d = 0) && decide (δ • P.GT.generator d ≠ 0)) =
          (decide (α = 0) && decide (δ ≠ 0)) := fun α δ => by
      simp only [ne_eq, smul_generator_eq_zero_iff P.G₀, smul_generator_eq_zero_iff P.GT.toFamily]
    simp only [invDbdhRandomGame, PMF.pure_bind, invDbdhRandomExperiment,
      invDbdhZeroNonZeroTest, ProbComp.eval_pure, hcond, zeroAndNeZeroPMF]
  rw [hpmf, succProbability_zeroAndNeZeroPMF]

/-- Under `InvDBDH` on `fun n => PMF.pure (d n)`, `(P.G₀.order (d n))⁻¹` is negligible. -/
theorem InvDBDH.negligible_inv_order {P : PairingGroupFamily} {d : ℕ → P.G₀.Desc}
    (hInv : InvDBDH P fun n => PMF.pure (d n)) :
    Negligible fun n => (P.G₀.order (d n) : ℝ≥0)⁻¹ :=
  negligible_inv_order_of_zero_and_ne_zero P.G₀.prime_order
    (fun n => succProbability_invDbdhRealGame_zeroNonZero P (d n) n)
    (fun n => succProbability_invDbdhRandomGame_zeroNonZero P (d n) n)
    (hInv _ (isPPT_invDbdhZeroNonZeroTest P))

private noncomputable def ddhZeroNonZeroTest (F : PrimeOrderGroupFamily) : F.DDHDistinguisher :=
  fun _ _ u _ w => pure (decide (u = 0) && decide (w ≠ 0))

private theorem isPPT_ddhZeroNonZeroTest (F : PrimeOrderGroupFamily) :
    (ddhZeroNonZeroTest F).IsPPT := by
  have hid := ComputableInPolyTime.id' (encIn := F.encDDHInput)
  have hd := F.encDDHInput_groupParameters_polyTime hid
  exact (isPPTOn_zeroAndNeZeroTest (F.encDDHInput_leftPublic_polyTime hid)
    (F.encDDHInput_candidateShared_polyTime hid) (F.computableInPolyTime_encode_zero hd)
    (F.computableInPolyTime_encode_zero hd)).congr fun x => by
    simp only [ddhZeroNonZeroTest, ProbComp.eval_pure, ne_eq, (F.encode_injective _).eq_iff]

private theorem succProbability_ddhRealGame_zeroNonZero (F : PrimeOrderGroupFamily)
    (d : F.Desc) (n : ℕ) :
    Game.succProbability (F.ddhRealGame (fun _ => PMF.pure d) (ddhZeroNonZeroTest F) n) = 0 := by
  have hcond : ∀ α β : ZMod (F.order d),
      (decide (α • F.generator d = 0) && decide ((α * β) • F.generator d ≠ 0)) = false := by
    intro α β
    simp only [ne_eq, smul_generator_eq_zero_iff F]
    by_cases ha : α = 0 <;> simp [ha]
  simp only [PrimeOrderGroupFamily.ddhRealGame, Game.withSetup_pure, eval_ddhRealExperiment,
    ddhZeroNonZeroTest, ProbComp.eval_pure, hcond, PMF.bind_const]
  simp [Game.succProbability]

private noncomputable def dbdhZeroNonZeroTest (P : PairingGroupFamily) : P.DBDHDistinguisher :=
  fun _ _ u₀ _ _ _ z => pure (decide (u₀ = 0) && decide (z ≠ 0))

private theorem isPPT_dbdhZeroNonZeroTest (P : PairingGroupFamily) :
    (dbdhZeroNonZeroTest P).IsPPT := by
  have hid := ComputableInPolyTime.id' (encIn := P.encDBDHInput)
  have hd := P.encDBDHInput_groupParameters_polyTime hid
  exact (isPPTOn_zeroAndNeZeroTest (P.encDBDHInput_leftZero_polyTime hid)
    (P.encDBDHInput_candidateTarget_polyTime hid) (P.G₀.computableInPolyTime_encode_zero hd)
    (P.GT.toFamily.computableInPolyTime_encode_zero hd)).congr fun x => by
    simp only [dbdhZeroNonZeroTest, ProbComp.eval_pure, ne_eq,
      (P.G₀.encode_injective _).eq_iff, (P.GT.encode_injective _).eq_iff]

private theorem succProbability_dbdhRealGame_zeroNonZero (P : PairingGroupFamily)
    (d : P.G₀.Desc) (n : ℕ) :
    Game.succProbability (P.dbdhRealGame (fun _ => PMF.pure d)
      (dbdhZeroNonZeroTest P) n) = 0 := by
  have hcond : ∀ α β γ : ZMod (P.G₀.order d),
      (decide (α • P.G₀.generator d = 0) &&
        decide ((α * β * γ) • P.GT.generator d ≠ 0)) = false := by
    intro α β γ
    simp only [ne_eq, smul_generator_eq_zero_iff P.G₀, smul_generator_eq_zero_iff P.GT.toFamily]
    by_cases ha : α = 0 <;> simp [ha]
  simp only [PairingGroupFamily.dbdhRealGame, Game.withSetup_pure, eval_dbdhRealExperiment,
    dbdhZeroNonZeroTest, ProbComp.eval_pure, hcond, PMF.bind_const]
  simp [Game.succProbability]

end Cslib.Crypto.ProxyReEncryption

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Turing.MultiTapeTM ProxyReEncryption
open scoped ENNReal NNReal Cslib.Probability.PMF

/-- Under `DDH` on `fun n => PMF.pure (d n)`, `(F.order (d n))⁻¹` is negligible. -/
theorem DDH.negligible_inv_order {F : PrimeOrderGroupFamily} {d : ℕ → F.Desc}
    (hDDH : F.DDH fun n => PMF.pure (d n)) :
    Negligible fun n => (F.order (d n) : ℝ≥0)⁻¹ := by
  have hrand : ∀ n, Game.succProbability
      (F.ddhRandomGame (fun _ => PMF.pure (d n)) (ddhZeroNonZeroTest F) n) =
      ((F.order (d n) - 1 : ℕ) : ℝ≥0) / (F.order (d n) : ℝ≥0) ^ 2 := fun n => by
    have : NeZero (F.order (d n)) := ⟨(F.prime_order (d n)).ne_zero⟩
    have hpmf : F.ddhRandomGame (fun _ => PMF.pure (d n)) (ddhZeroNonZeroTest F) n =
        zeroAndNeZeroPMF (F.order (d n)) := by
      have hcond : ∀ α c : ZMod (F.order (d n)),
          (decide (α • F.generator (d n) = 0) && decide (c • F.generator (d n) ≠ 0)) =
            (decide (α = 0) && decide (c ≠ 0)) := fun α c => by
        simp only [ne_eq, smul_generator_eq_zero_iff F]
      simp only [PrimeOrderGroupFamily.ddhRandomGame, Game.withSetup_pure, eval_ddhRandomExperiment,
        ddhZeroNonZeroTest, ProbComp.eval_pure, hcond, PMF.bind_const]
      unfold zeroAndNeZeroPMF
      convert rfl
    rw [hpmf, succProbability_zeroAndNeZeroPMF]
  exact ProxyReEncryption.negligible_inv_order_of_zero_and_ne_zero F.prime_order
    (fun n => succProbability_ddhRealGame_zeroNonZero F (d n) n) hrand
    (hDDH _ (isPPT_ddhZeroNonZeroTest F))

end Cslib.Crypto.PrimeOrderGroupFamily

namespace Cslib.Crypto.PairingGroupFamily

open Probability Turing.MultiTapeTM ProxyReEncryption
open scoped ENNReal NNReal Cslib.Probability.PMF

/-- Under `DecisionBDH` on `fun n => PMF.pure (d n)`, `(P.G₀.order (d n))⁻¹` is negligible. -/
theorem DecisionBDH.negligible_inv_order {P : PairingGroupFamily} {d : ℕ → P.G₀.Desc}
    (hDBDH : P.DecisionBDH fun n => PMF.pure (d n)) :
    Negligible fun n => (P.G₀.order (d n) : ℝ≥0)⁻¹ := by
  have hrand : ∀ n, Game.succProbability
      (P.dbdhRandomGame (fun _ => PMF.pure (d n)) (dbdhZeroNonZeroTest P) n) =
      ((P.G₀.order (d n) - 1 : ℕ) : ℝ≥0) / (P.G₀.order (d n) : ℝ≥0) ^ 2 := fun n => by
    have : NeZero (P.G₀.order (d n)) := ⟨(P.G₀.prime_order (d n)).ne_zero⟩
    have hpmf : P.dbdhRandomGame (fun _ => PMF.pure (d n)) (dbdhZeroNonZeroTest P) n =
        zeroAndNeZeroPMF (P.G₀.order (d n)) := by
      have hcond : ∀ α δ : ZMod (P.G₀.order (d n)),
          (decide (α • P.G₀.generator (d n) = 0) && decide (δ • P.GT.generator (d n) ≠ 0)) =
            (decide (α = 0) && decide (δ ≠ 0)) := fun α δ => by
        simp only [ne_eq, smul_generator_eq_zero_iff P.G₀, smul_generator_eq_zero_iff P.GT.toFamily]
      simp only [PairingGroupFamily.dbdhRandomGame, Game.withSetup_pure, eval_dbdhRandomExperiment,
        dbdhZeroNonZeroTest, ProbComp.eval_pure, hcond, PMF.bind_const]
      unfold zeroAndNeZeroPMF
      convert rfl
    rw [hpmf, succProbability_zeroAndNeZeroPMF]
  exact ProxyReEncryption.negligible_inv_order_of_zero_and_ne_zero P.G₀.prime_order
    (fun n => succProbability_dbdhRealGame_zeroNonZero P (d n) n) hrand
    (hDBDH _ (isPPT_dbdhZeroNonZeroTest P))

end Cslib.Crypto.PairingGroupFamily

/-! ### `BBS` IND-CPA and PRE-CPA security under `DDH` -/

namespace Cslib.Crypto.ProxyReEncryption

open Probability Turing.MultiTapeTM Encryption
open scoped ENNReal NNReal Cslib.Probability.PMF

section BBS

private theorem pmf_bind_swap_third {α β γ δ : Type*} (p : PMF α) (q : PMF β)
    (r : PMF γ) (f : α → β → γ → PMF δ) :
    (p.bind fun a => q.bind fun b => r.bind fun c => f a b c) =
      r.bind fun c => p.bind fun a => q.bind fun b => f a b c := by
  trans p.bind fun a => r.bind fun c => q.bind fun b => f a b c
  · refine PMF.bind_congr_on_support _ _ _ fun a _ => PMF.bind_comm _ _ _
  · exact PMF.bind_comm _ _ _

private noncomputable def bbsDDHDistinguisherWith (F : PrimeOrderGroupFamily)
    (mkPk : ℕ → (d : F.Desc) → F.Carrier d → ProbComp (List Bool))
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (adversary : AdversaryOf (List Bool)) (bit : Bool) : F.DDHDistinguisher :=
  fun n d u v w => do
    let pk ← mkPk n d u
    runCPAOnReduction valid bit adversary pk n fun m =>
      pure (encProd encBits encBits (F.encode d w, F.add (d, m, F.encode d v)))

private noncomputable def bbsSingleMkPk (F : PrimeOrderGroupFamily)
    (_n : ℕ) (d : F.Desc) (u : F.Carrier d) : ProbComp (List Bool) :=
  pure (encProd F.encDesc encBits (d, F.encode d u))

private noncomputable def bbsPreMkPk (F : PrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (u : F.Carrier d) : ProbComp (List Bool) := do
  let rkRaw ← F.sampleExp n d
  let rkMod := rkRaw % F.order d
  let pkA := encProd F.encDesc encBits (d, F.encode d u)
  let pkB := encProd F.encDesc encBits (d, F.smul (d, rkMod, F.encode d u))
  return encProd encBits (encProd encBits encBits) (pkA, pkB, encNat rkMod)

private theorem isPPTOn_bbsSingleMkPk (F : PrimeOrderGroupFamily) :
    IsPPTOn F.encDDHInput encBits fun x =>
      bbsSingleMkPk F x.secParam x.groupParameters x.leftPublic := by
  have hid := ComputableInPolyTime.id' (encIn := F.encDDHInput)
  have hd := F.encDDHInput_groupParameters_polyTime hid
  have hu := F.encDDHInput_leftPublic_polyTime hid
  exact (hd.prod hu).encoding_comp.isPPTOn

private theorem isPPTOn_bbsPreMkPk (F : PrimeOrderGroupFamily) :
    IsPPTOn F.encDDHInput encBits fun x =>
      bbsPreMkPk F x.secParam x.groupParameters x.leftPublic := by
  unfold bbsPreMkPk
  have hid := ComputableInPolyTime.id' (encIn := F.encDDHInput)
  have hsec := F.encDDHInput_secParam_polyTime hid
  have hd := F.encDDHInput_groupParameters_polyTime hid
  have hx := ComputableInPolyTime.fst F.encDDHInput encNat
  have hr := ComputableInPolyTime.snd F.encDDHInput encNat
  have hd1 := F.encDDHInput_groupParameters_polyTime hx
  have hu1 := F.encDDHInput_leftPublic_polyTime hx
  have hord := F.computableInPolyTime_order.comp hd1
  have hmod := ComputableInPolyTime.binary_mod' hr hord
  have hpkA := (hd1.prod hu1).encoding_comp
  have hpkB :=
    (hd1.prod (F.computableInPolyTime_smul.comp (hd1.prod (hmod.prod hu1)))).encoding_comp
  exact (F.isPPTOn_sampleExp hsec hd).bind_with
    (hpkA.prod (hpkB.prod hmod.encoding_comp).encoding_comp).encoding_comp.isPPTOn

private theorem isPPT_bbsDDHDistinguisherWith (F : PrimeOrderGroupFamily)
    {mkPk : ℕ → (d : F.Desc) → F.Carrier d → ProbComp (List Bool)}
    {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    {adversary : AdversaryOf (List Bool)} {bit : Bool}
    (hmkPk : IsPPTOn F.encDDHInput encBits fun x =>
      mkPk x.secParam x.groupParameters x.leftPublic)
    (hvalid : ComputableInPolyTime
      (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encBits) encBool)
    (hA : adversary.IsPPT encBits) :
    (bbsDDHDistinguisherWith F mkPk valid adversary bit).IsPPT := by
  let EMid := encProd F.encDDHInput encBits
  have hid := ComputableInPolyTime.id' (encIn := F.encDDHInput)
  have hsec1 : ComputableInPolyTime (fun q : F.DDHInput × List Bool => q.1.secParam)
      EMid encUnary :=
    (F.encDDHInput_secParam_polyTime hid).comp (ComputableInPolyTime.fst _ _)
  have hpk1 : ComputableInPolyTime (fun q : F.DDHInput × List Bool => q.2) EMid encBits :=
    ComputableInPolyTime.snd _ _
  have hmkCt : IsPPTOn (encProd EMid encBits) encBits fun r =>
      pure (encProd encBits encBits (F.encode r.1.1.groupParameters r.1.1.candidateShared,
        F.add (r.1.1.groupParameters, r.2,
          F.encode r.1.1.groupParameters r.1.1.rightPublic))) := by
    have hx := (ComputableInPolyTime.fst EMid encBits).fst'
    have hd := F.encDDHInput_groupParameters_polyTime hx
    have hw := F.encDDHInput_candidateShared_polyTime hx
    have hv := F.encDDHInput_rightPublic_polyTime hx
    have hm := ComputableInPolyTime.snd EMid encBits
    exact (hw.prod (F.computableInPolyTime_add.comp (hd.prod (hm.prod hv)))).encoding_comp.isPPTOn
  exact hmkPk.bind_with (isPPTOn_runCPAOnReduction hsec1 hpk1 hvalid hmkCt hA)

private theorem ddhRandomGame_bbsDDHDistinguisherWith_eq (F : PrimeOrderGroupFamily)
    (mkPk : ℕ → (d : F.Desc) → F.Carrier d → ProbComp (List Bool))
    {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    {d : ℕ → F.Desc}
    (hsound : ∀ n pk m₀ m₁, valid n pk m₀ m₁ = true →
      m₀ ∈ Set.range (F.encode (d n)) ∧ m₁ ∈ Set.range (F.encode (d n)))
    (adversary : AdversaryOf (List Bool)) (n : ℕ) :
    F.ddhRandomGame (fun k => PMF.pure (d k))
      (bbsDDHDistinguisherWith F mkPk valid adversary false) n =
    F.ddhRandomGame (fun k => PMF.pure (d k))
      (bbsDDHDistinguisherWith F mkPk valid adversary true) n := by
  have : Fact (F.order (d n)).Prime := ⟨F.prime_order (d n)⟩
  have hside (bit : Bool) :
      F.ddhRandomGame (fun k => PMF.pure (d k))
        (bbsDDHDistinguisherWith F mkPk valid adversary bit) n =
      (PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun α =>
        (PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun γ =>
          (ProbComp.eval (mkPk n (d n) (α • F.generator (d n)))).bind fun pk =>
            (ProbComp.eval (adversary.choose n pk)).bind fun choice =>
              if valid n pk (ChoiceOut.msg₀ choice) (ChoiceOut.msg₁ choice) then
                (PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun y =>
                  ProbComp.eval (adversary.guess n (ChoiceOut.state choice)
                    (encProd encBits encBits
                      (F.encode (d n) (γ • F.generator (d n)),
                        F.encode (d n) (y • F.generator (d n)))))
              else PMF.pure false := by
    simp only [PrimeOrderGroupFamily.ddhRandomGame, Game.withSetup_pure,
      eval_ddhRandomExperiment, bbsDDHDistinguisherWith, pmf_norm, eval_runCPAOnReduction]
    refine PMF.bind_congr_on_support _ _ _ fun α _ => ?_
    rw [PMF.bind_comm]
    refine PMF.bind_congr_on_support _ _ _ fun γ _ => ?_
    rw [PMF.bind_comm]
    refine PMF.bind_congr_on_support _ _ _ fun pk _ => ?_
    simpa only [one_mul, PMF.pure_bind] using
      runCPAOnGame_bind_uniform_hide F (d n) adversary pk n (hsound n pk)
        (c := (1 : ZMod (F.order (d n)))) one_ne_zero
        (fun c₂ => PMF.pure (encProd encBits encBits
          (F.encode (d n) (γ • F.generator (d n)), c₂))) bit
  rw [hside false, hside true]

private noncomputable def bbsSingleKernel (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (adversary : AdversaryOf (List Bool)) (bit : Bool) (n : ℕ)
    (α β : ZMod (F.order (d n))) : Game :=
  runCPAOnGame valid bit adversary
    (encProd F.encDesc encBits (d n, F.encode (d n) (α • F.generator (d n)))) n
    fun m => PMF.pure (encProd encBits encBits
      (F.encode (d n) ((α * β) • F.generator (d n)),
        F.add (d n, m, F.encode (d n) (β • F.generator (d n)))))

private theorem eval_bbsSingle_gameOn_eq (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (adversary : AdversaryOf (List Bool)) (bit : Bool) (n : ℕ) :
    ProbComp.eval
      (gameOn valid (BBS.bbsKeyGen F d) (BBS.bbsEncryptEncoded F d) adversary bit n) =
      (ProbComp.eval (F.sampleExp n (d n))).bind fun r =>
        (ProbComp.eval (sampleNonzeroExp F n (d n))).bind fun a =>
          bbsSingleKernel F d valid adversary bit n
            (a : ZMod (F.order (d n))) (r : ZMod (F.order (d n))) := by
  rw [eval_gameOn_eq_bind_runCPAOnGame, BBS.eval_bbsKeyGen_fst, PMF.bind_bind]
  simp only [PMF.pure_bind]
  refine (PMF.bind_congr_on_support _ _ _ fun a _ => ?_).trans (PMF.bind_comm _ _ _)
  trans runCPAOnGame valid bit adversary
      (encProd F.encDesc encBits
        (d n, F.encode (d n) ((a : ZMod (F.order (d n))) • F.generator (d n)))) n fun m =>
      (ProbComp.eval (F.sampleExp n (d n))).bind fun r =>
        PMF.pure (encProd encBits encBits
          (F.encode (d n)
            (((a : ZMod (F.order (d n))) * (r : ZMod (F.order (d n)))) • F.generator (d n)),
            F.add (d n, m,
              F.encode (d n) ((r : ZMod (F.order (d n))) • F.generator (d n)))))
  · congr 1
    funext m
    exact BBS.eval_bbsEncryptEncoded d n (a : ZMod (F.order (d n))) m
  · exact runCPAOnGame_bind_right valid bit adversary _ n (ProbComp.eval (F.sampleExp n (d n))) _

private theorem advantage_bbsSingle_ddhReal_le (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (adversary : AdversaryOf (List Bool)) (bit : Bool) (n : ℕ) :
    Game.advantage
      (ProbComp.eval
        (gameOn valid (BBS.bbsKeyGen F d) (BBS.bbsEncryptEncoded F d) adversary bit n))
      (F.ddhRealGame (fun k => PMF.pure (d k))
        (bbsDDHDistinguisherWith F (bbsSingleMkPk F) valid adversary bit) n) ≤
      1 / 2 ^ n + ((F.order (d n) : ℝ≥0)⁻¹ + 1 / 2 ^ n) := by
  let K := bbsSingleKernel F d valid adversary bit n
  have hreal :
      ProbComp.eval
        (gameOn valid (BBS.bbsKeyGen F d) (BBS.bbsEncryptEncoded F d) adversary bit n) =
        (ProbComp.eval (F.sampleExp n (d n))).bind fun r =>
          (ProbComp.eval (sampleNonzeroExp F n (d n))).bind fun a =>
            K (a : ZMod (F.order (d n))) (r : ZMod (F.order (d n))) :=
    eval_bbsSingle_gameOn_eq F d valid adversary bit n
  have hideal :
      F.ddhRealGame (fun k => PMF.pure (d k))
        (bbsDDHDistinguisherWith F (bbsSingleMkPk F) valid adversary bit) n =
      (PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun β =>
        (PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun α => K α β := by
    simp only [PrimeOrderGroupFamily.ddhRealGame, Game.withSetup_pure, eval_ddhRealExperiment,
      bbsDDHDistinguisherWith, bbsSingleMkPk, pmf_norm, eval_runCPAOnReduction, K, bbsSingleKernel]
    exact PMF.bind_comm _ _ _
  rw [hreal, hideal]
  let mid : Game := (PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun β =>
    (ProbComp.eval (sampleNonzeroExp F n (d n))).bind fun a => K (a : ZMod (F.order (d n))) β
  refine (Game.advantage_triangle _ mid _).trans (add_le_add ?_ ?_)
  · exact F.advantage_bind_sampleExp_le n (d n)
      fun β => (ProbComp.eval (sampleNonzeroExp F n (d n))).bind fun a =>
        K (a : ZMod (F.order (d n))) β
  · have hswap1 :
        mid = (ProbComp.eval (sampleNonzeroExp F n (d n))).bind fun a =>
          (PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun β =>
            K (a : ZMod (F.order (d n))) β := PMF.bind_comm _ _ _
    have hswap2 :
        ((PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun β =>
            (PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun α => K α β) =
          (PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun α =>
            (PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun β => K α β :=
      PMF.bind_comm _ _ _
    rw [hswap1, hswap2]
    exact advantage_bind_sampleNonzeroExp_le F n (d n) fun α =>
      (PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun β => K α β

private noncomputable def bbsPreKernel (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (adversary : AdversaryOf (List Bool)) (bit : Bool) (n : ℕ)
    (α : ZMod (F.order (d n))) (rkMod : ℕ) (β : ZMod (F.order (d n))) : Game :=
  let pkA := encProd F.encDesc encBits (d n, F.encode (d n) (α • F.generator (d n)))
  let pkB := encProd F.encDesc encBits
    (d n, F.encode (d n) ((rkMod : ZMod (F.order (d n))) • (α • F.generator (d n))))
  let pkBundle := encProd encBits (encProd encBits encBits) (pkA, pkB, encNat rkMod)
  runCPAOnGame valid bit adversary pkBundle n fun m => PMF.pure (encProd encBits encBits
    (F.encode (d n) ((α * β) • F.generator (d n)),
      F.add (d n, m, F.encode (d n) (β • F.generator (d n)))))

private theorem eval_bbsPre_gameOn_eq (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (adversary : AdversaryOf (List Bool)) (bit : Bool) (n : ℕ) :
    ProbComp.eval
      (gameOn valid (BBS.bbsPreKeyGen F d) (BBS.bbsPreEncryptEncoded F d) adversary bit n) =
    (ProbComp.eval (F.sampleExp n (d n))).bind fun r =>
      (ProbComp.eval (sampleNonzeroExp F n (d n))).bind fun a =>
        (ProbComp.eval (sampleNonzeroExp F n (d n))).bind fun b =>
          let pkA := encProd F.encDesc encBits
            (d n, F.encode (d n) ((a : ZMod (F.order (d n))) • F.generator (d n)))
          let pkB := encProd F.encDesc encBits
            (d n, F.encode (d n) ((b : ZMod (F.order (d n))) • F.generator (d n)))
          let rk := encNat (BinaryGcd.modInv a (F.order (d n)) * b % F.order (d n))
          runCPAOnGame valid bit adversary
            (encProd encBits (encProd encBits encBits) (pkA, pkB, rk)) n fun m =>
            PMF.pure (encProd encBits encBits
              (F.encode (d n)
                (((a : ZMod (F.order (d n))) * (r : ZMod (F.order (d n)))) • F.generator (d n)),
                F.add (d n, m,
                  F.encode (d n) ((r : ZMod (F.order (d n))) • F.generator (d n))))) := by
  rw [eval_gameOn_eq_bind_runCPAOnGame, BBS.eval_bbsPreKeyGen_fst, PMF.bind_bind]
  simp only [PMF.bind_bind, PMF.pure_bind]
  trans (ProbComp.eval (sampleNonzeroExp F n (d n))).bind fun a =>
      (ProbComp.eval (sampleNonzeroExp F n (d n))).bind fun b =>
        (ProbComp.eval (F.sampleExp n (d n))).bind fun r =>
          let pkA := encProd F.encDesc encBits
            (d n, F.encode (d n) ((a : ZMod (F.order (d n))) • F.generator (d n)))
          let pkB := encProd F.encDesc encBits
            (d n, F.encode (d n) ((b : ZMod (F.order (d n))) • F.generator (d n)))
          let rk := encNat (BinaryGcd.modInv a (F.order (d n)) * b % F.order (d n))
          runCPAOnGame valid bit adversary
            (encProd encBits (encProd encBits encBits) (pkA, pkB, rk)) n fun m =>
            PMF.pure (encProd encBits encBits
              (F.encode (d n)
                (((a : ZMod (F.order (d n))) * (r : ZMod (F.order (d n)))) • F.generator (d n)),
                F.add (d n, m,
                  F.encode (d n) ((r : ZMod (F.order (d n))) • F.generator (d n)))))
  · refine PMF.bind_congr_on_support _ _ _ fun a _ =>
      PMF.bind_congr_on_support _ _ _ fun b _ => ?_
    let pkA := encProd F.encDesc encBits
      (d n, F.encode (d n) ((a : ZMod (F.order (d n))) • F.generator (d n)))
    let pkB := encProd F.encDesc encBits
      (d n, F.encode (d n) ((b : ZMod (F.order (d n))) • F.generator (d n)))
    let rk := encNat (BinaryGcd.modInv a (F.order (d n)) * b % F.order (d n))
    let pkBundle := encProd encBits (encProd encBits encBits) (pkA, pkB, rk)
    trans runCPAOnGame valid bit adversary pkBundle n fun m =>
        (ProbComp.eval (F.sampleExp n (d n))).bind fun r =>
          PMF.pure (encProd encBits encBits
            (F.encode (d n)
              (((a : ZMod (F.order (d n))) * (r : ZMod (F.order (d n)))) • F.generator (d n)),
              F.add (d n, m,
                F.encode (d n) ((r : ZMod (F.order (d n))) • F.generator (d n)))))
    · congr 1
      funext m
      rw [BBS.eval_bbsPreEncryptEncoded_bundle,
        BBS.eval_bbsEncryptEncoded d n (a : ZMod (F.order (d n))) m]
    · exact runCPAOnGame_bind_right valid bit adversary pkBundle n
        (ProbComp.eval (F.sampleExp n (d n))) _
  · exact pmf_bind_swap_third _ _ _ _

private theorem bbsPre_uniform_rekey_bijection (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (adversary : AdversaryOf (List Bool)) (bit : Bool) (n : ℕ)
    {a : ℕ} (ha0 : 0 < a) (haq : a < F.order (d n)) (β : ZMod (F.order (d n))) :
    (PMF.uniformOfFintype (ZMod (F.order (d n)))).bind (fun bZ : ZMod (F.order (d n)) =>
      let pkA := encProd F.encDesc encBits
        (d n, F.encode (d n) ((a : ZMod (F.order (d n))) • F.generator (d n)))
      let pkB := encProd F.encDesc encBits (d n, F.encode (d n) (bZ • F.generator (d n)))
      let rk := encNat (BinaryGcd.modInv a (F.order (d n)) * bZ.val % F.order (d n))
      runCPAOnGame valid bit adversary
        (encProd encBits (encProd encBits encBits) (pkA, pkB, rk)) n fun m =>
        PMF.pure (encProd encBits encBits
          (F.encode (d n) (((a : ZMod (F.order (d n))) * β) • F.generator (d n)),
            F.add (d n, m, F.encode (d n) (β • F.generator (d n)))))) =
    (PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun t =>
      bbsPreKernel F d valid adversary bit n (a : ZMod (F.order (d n))) t.val β := by
  have : Fact (F.order (d n)).Prime := ⟨F.prime_order (d n)⟩
  let aZ : ZMod (F.order (d n)) := a
  have ha : aZ ≠ 0 := natCast_ne_zero_of_pos_lt ha0 haq
  have haVal : aZ.val = a := ZMod.val_cast_of_lt haq
  rw [← bind_uniform_mul_left ha]
  refine PMF.bind_congr_on_support _ _ _ fun t _ => ?_
  have hrk : BinaryGcd.modInv a (F.order (d n)) * (aZ * t).val % F.order (d n) = t.val := by
    rw [← haVal]
    exact bbs_rekey_natCast_val_eq (F.order (d n)) (F.prime_order (d n)) ha
  have hpkB : (aZ * t) • F.generator (d n) =
      (t.val : ZMod (F.order (d n))) • (aZ • F.generator (d n)) := by
    rw [ZMod.natCast_zmod_val, mul_comm aZ t, mul_smul]
  dsimp only [bbsPreKernel]
  rw [hrk, hpkB]

private noncomputable def bbsPreMidB (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (adversary : AdversaryOf (List Bool)) (bit : Bool) (n : ℕ)
    (a : ℕ) (bZ β : ZMod (F.order (d n))) : Game :=
  let pkA := encProd F.encDesc encBits
    (d n, F.encode (d n) ((a : ZMod (F.order (d n))) • F.generator (d n)))
  let pkB := encProd F.encDesc encBits (d n, F.encode (d n) (bZ • F.generator (d n)))
  let rk := encNat (BinaryGcd.modInv a (F.order (d n)) * bZ.val % F.order (d n))
  runCPAOnGame valid bit adversary
    (encProd encBits (encProd encBits encBits) (pkA, pkB, rk)) n fun m =>
    PMF.pure (encProd encBits encBits
      (F.encode (d n) (((a : ZMod (F.order (d n))) * β) • F.generator (d n)),
        F.add (d n, m, F.encode (d n) (β • F.generator (d n)))))

private noncomputable def bbsPreG1 (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (adversary : AdversaryOf (List Bool)) (bit : Bool) (n : ℕ) : Game :=
  (PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun β =>
    (ProbComp.eval (sampleNonzeroExp F n (d n))).bind fun a =>
      (ProbComp.eval (sampleNonzeroExp F n (d n))).bind fun b =>
        bbsPreMidB F d valid adversary bit n a (b : ZMod (F.order (d n))) β

private noncomputable def bbsPreG2 (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (adversary : AdversaryOf (List Bool)) (bit : Bool) (n : ℕ) : Game :=
  (PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun β =>
    (ProbComp.eval (sampleNonzeroExp F n (d n))).bind fun a =>
      (PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun bZ =>
        bbsPreMidB F d valid adversary bit n a bZ β

private noncomputable def bbsPreG3 (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (adversary : AdversaryOf (List Bool)) (bit : Bool) (n : ℕ) : Game :=
  (ProbComp.eval (F.sampleExp n (d n))).bind fun rkRaw =>
    (ProbComp.eval (sampleNonzeroExp F n (d n))).bind fun a =>
      (PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun β =>
        bbsPreKernel F d valid adversary bit n
          (a : ZMod (F.order (d n))) (rkRaw % F.order (d n)) β

private theorem advantage_bbsPre_hop1 (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (adversary : AdversaryOf (List Bool)) (bit : Bool) (n : ℕ) :
    Game.advantage
      (ProbComp.eval
        (gameOn valid (BBS.bbsPreKeyGen F d) (BBS.bbsPreEncryptEncoded F d) adversary bit n))
      (bbsPreG1 F d valid adversary bit n) ≤ 1 / 2 ^ n := by
  have hcongr :
      (ProbComp.eval (F.sampleExp n (d n))).bind (fun r =>
        (ProbComp.eval (sampleNonzeroExp F n (d n))).bind fun a =>
          (ProbComp.eval (sampleNonzeroExp F n (d n))).bind fun b =>
            bbsPreMidB F d valid adversary bit n a
              (b : ZMod (F.order (d n))) (r : ZMod (F.order (d n)))) =
      ProbComp.eval
        (gameOn valid (BBS.bbsPreKeyGen F d) (BBS.bbsPreEncryptEncoded F d) adversary bit n) := by
    rw [eval_bbsPre_gameOn_eq]
    refine PMF.bind_congr_on_support _ _ _ fun r _ =>
      PMF.bind_congr_on_support _ _ _ fun a _ =>
        PMF.bind_congr_on_support _ _ _ fun b hb => ?_
    have hblt := (sampleNonzeroExp_pos_lt F n (d n) hb).2
    simp only [bbsPreMidB, ZMod.val_cast_of_lt hblt]
  rw [← hcongr]
  exact F.advantage_bind_sampleExp_le n (d n) fun β =>
    (ProbComp.eval (sampleNonzeroExp F n (d n))).bind fun a =>
      (ProbComp.eval (sampleNonzeroExp F n (d n))).bind fun b =>
        bbsPreMidB F d valid adversary bit n a (b : ZMod (F.order (d n))) β

private theorem advantage_bbsPre_hop2 (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (adversary : AdversaryOf (List Bool)) (bit : Bool) (n : ℕ) :
    Game.advantage (bbsPreG1 F d valid adversary bit n) (bbsPreG2 F d valid adversary bit n) ≤
      (F.order (d n) : ℝ≥0)⁻¹ + 1 / 2 ^ n := by
  have hG1 : bbsPreG1 F d valid adversary bit n =
      (ProbComp.eval (sampleNonzeroExp F n (d n))).bind fun b =>
        (PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun β =>
          (ProbComp.eval (sampleNonzeroExp F n (d n))).bind fun a =>
            bbsPreMidB F d valid adversary bit n a (b : ZMod (F.order (d n))) β := by
    dsimp only [bbsPreG1]
    exact pmf_bind_swap_third _ _ _ _
  have hG2 : bbsPreG2 F d valid adversary bit n =
      (PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun bZ =>
        (PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun β =>
          (ProbComp.eval (sampleNonzeroExp F n (d n))).bind fun a =>
            bbsPreMidB F d valid adversary bit n a bZ β := by
    dsimp only [bbsPreG2]
    exact pmf_bind_swap_third _ _ _ _
  rw [hG1, hG2]
  exact advantage_bind_sampleNonzeroExp_le F n (d n) fun bZ =>
    (PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun β =>
      (ProbComp.eval (sampleNonzeroExp F n (d n))).bind fun a =>
        bbsPreMidB F d valid adversary bit n a bZ β

private theorem advantage_bbsPre_hop3 (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (adversary : AdversaryOf (List Bool)) (bit : Bool) (n : ℕ) :
    Game.advantage (bbsPreG2 F d valid adversary bit n) (bbsPreG3 F d valid adversary bit n) ≤
      1 / 2 ^ n := by
  have hG2 : bbsPreG2 F d valid adversary bit n =
      (PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun t =>
        (ProbComp.eval (sampleNonzeroExp F n (d n))).bind fun a =>
          (PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun β =>
            bbsPreKernel F d valid adversary bit n (a : ZMod (F.order (d n))) t.val β := by
    have hstep : bbsPreG2 F d valid adversary bit n =
        (PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun β =>
          (ProbComp.eval (sampleNonzeroExp F n (d n))).bind fun a =>
            (PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun t =>
              bbsPreKernel F d valid adversary bit n (a : ZMod (F.order (d n))) t.val β := by
      refine PMF.bind_congr_on_support _ _ _ fun β _ =>
        PMF.bind_congr_on_support _ _ _ fun a ha => ?_
      obtain ⟨ha0, haq⟩ := sampleNonzeroExp_pos_lt F n (d n) ha
      exact bbsPre_uniform_rekey_bijection F d valid adversary bit n ha0 haq β
    rw [pmf_bind_swap_third] at hstep
    rw [hstep]
    exact PMF.bind_congr_on_support _ _ _ fun t _ => PMF.bind_comm _ _ _
  have hG3 : bbsPreG3 F d valid adversary bit n =
      (ProbComp.eval (F.sampleExp n (d n))).bind fun rkRaw =>
        (ProbComp.eval (sampleNonzeroExp F n (d n))).bind fun a =>
          (PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun β =>
            bbsPreKernel F d valid adversary bit n (a : ZMod (F.order (d n)))
              ((rkRaw : ZMod (F.order (d n))).val) β := by
    refine PMF.bind_congr_on_support _ _ _ fun rkRaw _ => ?_
    simp only [ZMod.val_natCast]
  rw [hG2, hG3, Game.advantage_comm]
  exact F.advantage_bind_sampleExp_le n (d n) fun t =>
    (ProbComp.eval (sampleNonzeroExp F n (d n))).bind fun a =>
      (PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun β =>
        bbsPreKernel F d valid adversary bit n (a : ZMod (F.order (d n))) t.val β

private theorem advantage_bbsPre_hop4 (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (adversary : AdversaryOf (List Bool)) (bit : Bool) (n : ℕ) :
    Game.advantage (bbsPreG3 F d valid adversary bit n)
      (F.ddhRealGame (fun k => PMF.pure (d k))
        (bbsDDHDistinguisherWith F (bbsPreMkPk F) valid adversary bit) n) ≤
      (F.order (d n) : ℝ≥0)⁻¹ + 1 / 2 ^ n := by
  have hideal :
      F.ddhRealGame (fun k => PMF.pure (d k))
        (bbsDDHDistinguisherWith F (bbsPreMkPk F) valid adversary bit) n =
      (ProbComp.eval (F.sampleExp n (d n))).bind fun rkRaw =>
        (PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun α =>
          (PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun β =>
            bbsPreKernel F d valid adversary bit n α (rkRaw % F.order (d n)) β := by
    simp only [PrimeOrderGroupFamily.ddhRealGame, Game.withSetup_pure, eval_ddhRealExperiment,
      bbsDDHDistinguisherWith, bbsPreMkPk, pmf_norm, eval_runCPAOnReduction, F.smul_encode,
      bbsPreKernel]
    exact pmf_bind_swap_third _ _ _ _
  have hG3 : bbsPreG3 F d valid adversary bit n =
      (ProbComp.eval (sampleNonzeroExp F n (d n))).bind fun a =>
        (ProbComp.eval (F.sampleExp n (d n))).bind fun rkRaw =>
          (PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun β =>
            bbsPreKernel F d valid adversary bit n (a : ZMod (F.order (d n)))
              (rkRaw % F.order (d n)) β := by
    dsimp only [bbsPreG3]
    exact PMF.bind_comm _ _ _
  have hideal2 :
      F.ddhRealGame (fun k => PMF.pure (d k))
        (bbsDDHDistinguisherWith F (bbsPreMkPk F) valid adversary bit) n =
      (PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun α =>
        (ProbComp.eval (F.sampleExp n (d n))).bind fun rkRaw =>
          (PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun β =>
            bbsPreKernel F d valid adversary bit n α (rkRaw % F.order (d n)) β := by
    rw [hideal]
    exact PMF.bind_comm _ _ _
  rw [hG3, hideal2]
  exact advantage_bind_sampleNonzeroExp_le F n (d n) fun α =>
    (ProbComp.eval (F.sampleExp n (d n))).bind fun rkRaw =>
      (PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun β =>
        bbsPreKernel F d valid adversary bit n α (rkRaw % F.order (d n)) β

private theorem advantage_bbsPre_ddhReal_le (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (adversary : AdversaryOf (List Bool)) (bit : Bool) (n : ℕ) :
    Game.advantage
      (ProbComp.eval
        (gameOn valid (BBS.bbsPreKeyGen F d) (BBS.bbsPreEncryptEncoded F d) adversary bit n))
      (F.ddhRealGame (fun k => PMF.pure (d k))
        (bbsDDHDistinguisherWith F (bbsPreMkPk F) valid adversary bit) n) ≤
      (1 / 2 ^ n + ((F.order (d n) : ℝ≥0)⁻¹ + 1 / 2 ^ n)) +
        (1 / 2 ^ n + ((F.order (d n) : ℝ≥0)⁻¹ + 1 / 2 ^ n)) :=
  (Game.advantage_triangle _ (bbsPreG2 F d valid adversary bit n) _).trans (add_le_add
    ((Game.advantage_triangle _ (bbsPreG1 F d valid adversary bit n) _).trans
      (add_le_add (advantage_bbsPre_hop1 F d valid adversary bit n)
        (advantage_bbsPre_hop2 F d valid adversary bit n)))
    ((Game.advantage_triangle _ (bbsPreG3 F d valid adversary bit n) _).trans
      (add_le_add (advantage_bbsPre_hop3 F d valid adversary bit n)
        (advantage_bbsPre_hop4 F d valid adversary bit n))))

private theorem decodable_elemGuard_sound (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) :
    ∀ n (_pk m₀ m₁ : List Bool), F.elGamalGroupValid d n _pk m₀ m₁ = true →
      m₀ ∈ Set.range (F.encode (d n)) ∧ m₁ ∈ Set.range (F.encode (d n)) := by
  intro n _ m₀ m₁ h
  simp only [DecodablePrimeOrderGroupFamily.elGamalGroupValid, Bool.and_eq_true] at h
  obtain ⟨x₀, _, hx₀⟩ := F.exists_decode_eq_some_of_isElem h.1
  obtain ⟨x₁, _, hx₁⟩ := F.exists_decode_eq_some_of_isElem h.2
  exact ⟨⟨x₀, hx₀⟩, ⟨x₁, hx₁⟩⟩

/-- **Encoded group-element IND-CPA security for `BBS` under `DDH`**: for any deterministic
polynomial-time group schedule `d` satisfying `F.DDH (fun n => PMF.pure (d n))` and any
polynomial-time admissibility predicate `valid` admitting only group elements in
`Set.range (F.encode (d n))`, `(bbsKeyGen F d, bbsEncryptEncoded F d)` satisfies `INDCPAOn`. -/
theorem indcpaOn_bbsEncryptEncoded {F : PrimeOrderGroupFamily} {d : ℕ → F.Desc}
    (hDDH : F.DDH (fun n => PMF.pure (d n)))
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    (hvalid : ComputableInPolyTime (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encBits) encBool)
    (hsound : ∀ n pk m₀ m₁, valid n pk m₀ m₁ = true →
      m₀ ∈ Set.range (F.encode (d n)) ∧ m₁ ∈ Set.range (F.encode (d n))) :
    INDCPAOn valid encBits (BBS.bbsKeyGen F d) (BBS.bbsEncryptEncoded F d) := by
  have _ := hd
  intro adv hA
  exact indcpaOn_of_symmetric_reduction adv
    (fun bit n => F.ddhRealGame (fun k => PMF.pure (d k))
      (bbsDDHDistinguisherWith F (bbsSingleMkPk F) valid adv bit) n)
    (fun bit n => F.ddhRandomGame (fun k => PMF.pure (d k))
      (bbsDDHDistinguisherWith F (bbsSingleMkPk F) valid adv bit) n)
    (negligible_one_div_two_pow.add (hDDH.negligible_inv_order.add negligible_one_div_two_pow))
    negligible_const_zero
    (fun bit n => advantage_bbsSingle_ddhReal_le F d valid adv bit n)
    (fun n => by
      rw [ddhRandomGame_bbsDDHDistinguisherWith_eq F (bbsSingleMkPk F) hsound adv n,
        Game.advantage_self])
    (hDDH _ (isPPT_bbsDDHDistinguisherWith F (bit := false) (isPPTOn_bbsSingleMkPk F) hvalid hA))
    (hDDH _ (isPPT_bbsDDHDistinguisherWith F (bit := true) (isPPTOn_bbsSingleMkPk F) hvalid hA))

/-- **`BBS` satisfies `INDCPAOn` over any `DecodablePrimeOrderGroupFamily`** under `DDH` with
admissibility predicate `F.elGamalGroupValid d`. -/
theorem indcpaOn_bbsGroupEncrypt {F : DecodablePrimeOrderGroupFamily} {d : ℕ → F.Desc}
    (hDDH : F.toPrimeOrderGroupFamily.DDH (fun n => PMF.pure (d n)))
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    INDCPAOn (F.elGamalGroupValid d) encBits
      (BBS.bbsKeyGen F.toPrimeOrderGroupFamily d)
      (BBS.bbsEncryptEncoded F.toPrimeOrderGroupFamily d) :=
  indcpaOn_bbsEncryptEncoded hDDH hd (F.computableInPolyTime_elGamalGroupValid hd)
    (decodable_elemGuard_sound F d)

/-- **Single-bit IND-CPA security for `BBS` under `DDH`**. -/
theorem indcpa_bbsEncryptBit {F : PrimeOrderGroupFamily} {d : ℕ → F.Desc}
    (hDDH : F.DDH (fun n => PMF.pure (d n)))
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    INDCPA (BBS.bbsKeyGen F d) (BBS.bbsEncryptBit F d) :=
  indcpaBit_of_indcpaOn_encoded hd fun _ hv hs => indcpaOn_bbsEncryptEncoded hDDH hd hv hs

/-- **Multi-bit word IND-CPA security for `BBS` (`bbsWordEncrypt`) under `DDH`**. -/
theorem wordINDCPA_bbsWordEncrypt {F : PrimeOrderGroupFamily} {d : ℕ → F.Desc}
    (hDDH : F.DDH (fun n => PMF.pure (d n)))
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    WordINDCPA (BBS.bbsKeyGen F d) (BBS.bbsWordEncrypt F d) :=
  (indcpa_bbsEncryptBit hDDH hd).wordINDCPA_bitwiseEncrypt
    (BBS.isPPTOn_bbsKeyGen hd) (BBS.isPPTOn_bbsEncryptBit hd)

/-- **Multi-challenge CPA-oracle word security for `BBS` (`bbsWordEncrypt`) under `DDH`**. -/
theorem wordINDCPAOracle_bbsWordEncrypt {F : PrimeOrderGroupFamily} {d : ℕ → F.Desc}
    (hDDH : F.DDH (fun n => PMF.pure (d n)))
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    WordINDCPAOracle (BBS.bbsKeyGen F d) (BBS.bbsWordEncrypt F d) :=
  (wordINDCPA_bbsWordEncrypt hDDH hd).wordINDCPAOracle (BBS.isPPTOn_bbsWordEncrypt hd)

/-- Multi-bit honest-delegatee PRE encryption for `BBS` under `bbsPreKeyGen` bundles. -/
noncomputable abbrev bbsPreWordEncrypt (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) :
    ℕ → List Bool → List Bool → ProbComp (List Bool) :=
  bitwiseEncrypt (BBS.bbsPreEncryptBit F d)

/-- **Encoded group-element PRE-CPA security for `BBS` under `DDH`**: `(bbsPreKeyGen F d,
bbsPreEncryptEncoded F d)` hides the plaintext even against adversaries given `(pkA, pkB, rkAB)`. -/
theorem indcpaOn_bbsPreEncryptEncoded {F : PrimeOrderGroupFamily} {d : ℕ → F.Desc}
    (hDDH : F.DDH (fun n => PMF.pure (d n)))
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    (hvalid : ComputableInPolyTime (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encBits) encBool)
    (hsound : ∀ n pk m₀ m₁, valid n pk m₀ m₁ = true →
      m₀ ∈ Set.range (F.encode (d n)) ∧ m₁ ∈ Set.range (F.encode (d n))) :
    INDCPAOn valid encBits (BBS.bbsPreKeyGen F d) (BBS.bbsPreEncryptEncoded F d) := by
  have _ := hd
  intro adv hA
  have hB : Negligible fun n =>
      (1 / 2 ^ n + ((F.order (d n) : ℝ≥0)⁻¹ + 1 / 2 ^ n)) +
        (1 / 2 ^ n + ((F.order (d n) : ℝ≥0)⁻¹ + 1 / 2 ^ n)) :=
    (negligible_one_div_two_pow.add (hDDH.negligible_inv_order.add negligible_one_div_two_pow)).add
      (negligible_one_div_two_pow.add (hDDH.negligible_inv_order.add negligible_one_div_two_pow))
  exact indcpaOn_of_symmetric_reduction adv
    (fun bit n => F.ddhRealGame (fun k => PMF.pure (d k))
      (bbsDDHDistinguisherWith F (bbsPreMkPk F) valid adv bit) n)
    (fun bit n => F.ddhRandomGame (fun k => PMF.pure (d k))
      (bbsDDHDistinguisherWith F (bbsPreMkPk F) valid adv bit) n)
    hB negligible_const_zero
    (fun bit n => advantage_bbsPre_ddhReal_le F d valid adv bit n)
    (fun n => by
      rw [ddhRandomGame_bbsDDHDistinguisherWith_eq F (bbsPreMkPk F) hsound adv n,
        Game.advantage_self])
    (hDDH _ (isPPT_bbsDDHDistinguisherWith F (bit := false) (isPPTOn_bbsPreMkPk F) hvalid hA))
    (hDDH _ (isPPT_bbsDDHDistinguisherWith F (bit := true) (isPPTOn_bbsPreMkPk F) hvalid hA))

/-- **`BBS` satisfies PRE-CPA `INDCPAOn` over any `DecodablePrimeOrderGroupFamily`** under `DDH`
with `F.elGamalGroupValid d`. -/
theorem indcpaOn_bbsGroupPreEncrypt {F : DecodablePrimeOrderGroupFamily} {d : ℕ → F.Desc}
    (hDDH : F.toPrimeOrderGroupFamily.DDH (fun n => PMF.pure (d n)))
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    INDCPAOn (F.elGamalGroupValid d) encBits
      (BBS.bbsPreKeyGen F.toPrimeOrderGroupFamily d)
      (BBS.bbsPreEncryptEncoded F.toPrimeOrderGroupFamily d) :=
  indcpaOn_bbsPreEncryptEncoded hDDH hd (F.computableInPolyTime_elGamalGroupValid hd)
    (decodable_elemGuard_sound F d)

/-- **Single-bit honest-delegatee PRE-CPA security for `BBS` under `DDH`**. -/
theorem indcpa_bbsPreEncryptBit {F : PrimeOrderGroupFamily} {d : ℕ → F.Desc}
    (hDDH : F.DDH (fun n => PMF.pure (d n)))
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    INDCPA (BBS.bbsPreKeyGen F d) (BBS.bbsPreEncryptBit F d) :=
  indcpaBit_of_indcpaOn_encoded hd fun _ hv hs => indcpaOn_bbsPreEncryptEncoded hDDH hd hv hs

/-- **Multi-bit word honest-delegatee PRE-CPA security for `BBS` under `DDH`**. -/
theorem wordINDCPA_bbsPreWordEncrypt {F : PrimeOrderGroupFamily} {d : ℕ → F.Desc}
    (hDDH : F.DDH (fun n => PMF.pure (d n)))
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    WordINDCPA (BBS.bbsPreKeyGen F d) (bbsPreWordEncrypt F d) :=
  (indcpa_bbsPreEncryptBit hDDH hd).wordINDCPA_bitwiseEncrypt
    (BBS.isPPTOn_bbsPreKeyGen hd) (BBS.isPPTOn_bbsPreEncryptBit hd)

/-- **Multi-challenge CPA-oracle honest-delegatee PRE-CPA security for `BBS` under `DDH`**. -/
theorem wordINDCPAOracle_bbsPreWordEncrypt {F : PrimeOrderGroupFamily} {d : ℕ → F.Desc}
    (hDDH : F.DDH (fun n => PMF.pure (d n)))
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    WordINDCPAOracle (BBS.bbsPreKeyGen F d) (bbsPreWordEncrypt F d) :=
  (wordINDCPA_bbsPreWordEncrypt hDDH hd).wordINDCPAOracle
    (isPPTOn_bitwiseEncrypt (BBS.isPPTOn_bbsPreEncryptBit hd))

end BBS

/-! ### `AFGH` Level-1 IND-CPA and Corrupt-Delegator PRE-CPA security under `DecisionBDH` -/

section AFGHLevel1

private theorem advantage_bind_sampleExp_uniform_mul_le (F : PrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (k : ZMod (F.order d) → Game) :
    Game.advantage
      ((ProbComp.eval (F.sampleExp n d)).bind fun r => k (r : ZMod (F.order d)))
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun β =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun γ => k (β * γ)) ≤
      1 / 2 ^ n + (F.order d : ℝ≥0)⁻¹ := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  refine (Game.advantage_triangle _ ((PMF.uniformOfFintype (ZMod (F.order d))).bind k) _).trans
    (add_le_add (F.advantage_bind_sampleExp_le n d k) ?_)
  rw [Game.advantage_comm]
  have hconst : (PMF.uniformOfFintype (ZMod (F.order d))).bind k =
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun _ : ZMod (F.order d) =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind k := (PMF.bind_const _ _).symm
  rw [hconst]
  simpa only [ZMod.card] using
    advantage_bind_uniformOfFintype_congr_ne_le (0 : ZMod (F.order d))
      (fun β => (PMF.uniformOfFintype (ZMod (F.order d))).bind fun γ => k (β * γ))
      (fun _ => (PMF.uniformOfFintype (ZMod (F.order d))).bind k)
      fun β hβ => bind_uniform_mul_left hβ k

private theorem computableInPolyTime_targetElemValid (P : PairingGroupFamily)
    {isElem : P.G₀.Desc × List Bool → Bool} {d : ℕ → P.G₀.Desc}
    (hElem : ComputableInPolyTime isElem (encProd P.G₀.encDesc encBits) encBool)
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    ComputableInPolyTime
      (fun ⟨n, _, m₀, m₁⟩ => isElem (d n, m₀) && isElem (d n, m₁))
      (encChallengePairInput encBits) encBool := by
  have hd1 := hd.comp
    (ComputableInPolyTime.fst encUnary (encProd encBits (encProd encBits encBits)))
  have hrest := ComputableInPolyTime.snd encUnary (encProd encBits (encProd encBits encBits))
  exact (hElem.comp (hd1.prod hrest.snd'.fst')).bool_and' (hElem.comp (hd1.prod hrest.snd'.snd'))

private noncomputable def afghL1DBDHDistinguisherWith (P : PairingGroupFamily)
    (mkPk : ℕ → (d : P.G₀.Desc) → P.G₀.Carrier d → ProbComp (List Bool))
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (adversary : AdversaryOf (List Bool)) (bit : Bool) : P.DBDHDistinguisher :=
  fun n d u₀ _ v₀ w₁ z => do
    let pk ← mkPk n d u₀
    runCPAOnReduction valid bit adversary pk n fun m =>
      pure (encProd encBits encBits
        (P.GT.encode d z,
          P.GT.toFamily.add (d, m, P.pairEncoded (d, P.G₀.encode d v₀, P.G₁.encode d w₁))))

private noncomputable def afghL1SingleMkPk (P : PairingGroupFamily)
    (_n : ℕ) (d : P.G₀.Desc) (u₀ : P.G₀.Carrier d) : ProbComp (List Bool) :=
  pure (encProd P.G₀.encDesc encBits (d, P.G₀.encode d u₀))

private noncomputable def afghL1PreMkPk (P : PairingGroupFamily)
    (n : ℕ) (d : P.G₀.Desc) (u₀ : P.G₀.Carrier d) : ProbComp (List Bool) := do
  let c ← sampleNonzeroExp P.G₀ n d
  let invC := BinaryGcd.modInv c (P.G₀.order d)
  let pkB := encProd P.G₀.encDesc encBits (d, P.G₀.encode d u₀)
  let pkC := encProd P.G₀.encDesc encBits
    (d, P.G₀.smul (d, c, P.G₀.encode d (P.G₀.generator d)))
  let rkCB := P.G₀.smul (d, invC, P.G₀.encode d u₀)
  return encProd encBits (encProd encBits (encProd encBits encBits)) (pkB, encNat c, pkC, rkCB)

private theorem isPPTOn_afghL1SingleMkPk (P : PairingGroupFamily) :
    IsPPTOn P.encDBDHInput encBits fun x =>
      afghL1SingleMkPk P x.secParam x.groupParameters x.leftZero := by
  have hid := ComputableInPolyTime.id' (encIn := P.encDBDHInput)
  exact ((P.encDBDHInput_groupParameters_polyTime hid).prod
    (P.encDBDHInput_leftZero_polyTime hid)).encoding_comp.isPPTOn

private theorem isPPTOn_afghL1PreMkPk (P : PairingGroupFamily) :
    IsPPTOn P.encDBDHInput encBits fun x =>
      afghL1PreMkPk P x.secParam x.groupParameters x.leftZero := by
  unfold afghL1PreMkPk
  have hid := ComputableInPolyTime.id' (encIn := P.encDBDHInput)
  have hsec := P.encDBDHInput_secParam_polyTime hid
  have hd := P.encDBDHInput_groupParameters_polyTime hid
  have hx := ComputableInPolyTime.fst P.encDBDHInput encNat
  have hc := ComputableInPolyTime.snd P.encDBDHInput encNat
  have hd1 := P.encDBDHInput_groupParameters_polyTime hx
  have hu1 := P.encDBDHInput_leftZero_polyTime hx
  have hinv := ComputableInPolyTime.binary_modInv' hc (P.G₀.computableInPolyTime_order.comp hd1)
  have hpkB := (hd1.prod hu1).encoding_comp
  have hpkC := (hd1.prod (P.G₀.computableInPolyTime_smul.comp
    (hd1.prod (hc.prod (P.G₀.computableInPolyTime_encode_generator hd1))))).encoding_comp
  have hrk := P.G₀.computableInPolyTime_smul.comp (hd1.prod (hinv.prod hu1))
  have hbundle :=
    (hpkB.prod (hc.encoding_comp.prod (hpkC.prod hrk).encoding_comp).encoding_comp).encoding_comp
  exact (isPPTOn_sampleNonzeroExp hsec hd).bind_with hbundle.isPPTOn

private theorem isPPT_afghL1DBDHDistinguisherWith (P : PairingGroupFamily)
    {mkPk : ℕ → (d : P.G₀.Desc) → P.G₀.Carrier d → ProbComp (List Bool)}
    {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    {adversary : AdversaryOf (List Bool)} {bit : Bool}
    (hmkPk : IsPPTOn P.encDBDHInput encBits fun x =>
      mkPk x.secParam x.groupParameters x.leftZero)
    (hvalid : ComputableInPolyTime
      (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁) (encChallengePairInput encBits) encBool)
    (hA : adversary.IsPPT encBits) :
    (afghL1DBDHDistinguisherWith P mkPk valid adversary bit).IsPPT := by
  let EMid := encProd P.encDBDHInput encBits
  have hid := ComputableInPolyTime.id' (encIn := P.encDBDHInput)
  have hsec1 : ComputableInPolyTime (fun q : P.DBDHInput × List Bool => q.1.secParam)
      EMid encUnary :=
    (P.encDBDHInput_secParam_polyTime hid).comp (ComputableInPolyTime.fst _ _)
  have hpk1 : ComputableInPolyTime (fun q : P.DBDHInput × List Bool => q.2) EMid encBits :=
    ComputableInPolyTime.snd _ _
  have hmkCt : IsPPTOn (encProd EMid encBits) encBits fun r =>
      pure (encProd encBits encBits
        (P.GT.encode r.1.1.groupParameters r.1.1.candidateTarget,
          P.GT.toFamily.add (r.1.1.groupParameters, r.2,
            P.pairEncoded (r.1.1.groupParameters,
              P.G₀.encode r.1.1.groupParameters r.1.1.rightZero,
              P.G₁.encode r.1.1.groupParameters r.1.1.thirdOne)))) := by
    have hx := (ComputableInPolyTime.fst EMid encBits).fst'
    have hd := P.encDBDHInput_groupParameters_polyTime hx
    have hz := P.encDBDHInput_candidateTarget_polyTime hx
    have hv := P.encDBDHInput_rightZero_polyTime hx
    have hw := P.encDBDHInput_thirdOne_polyTime hx
    have hm := ComputableInPolyTime.snd EMid encBits
    have hpair := P.computableInPolyTime_pairEncoded.comp (hd.prod (hv.prod hw))
    exact (hz.prod (P.GT.toFamily.computableInPolyTime_add.comp
      (hd.prod (hm.prod hpair)))).encoding_comp.isPPTOn
  exact hmkPk.bind_with (isPPTOn_runCPAOnReduction hsec1 hpk1 hvalid hmkCt hA)

private theorem pairEncoded_smul_smul_dbdh (P : PairingGroupFamily) (d : P.G₀.Desc)
    (β γ : ZMod (P.G₀.order d)) :
    P.pairEncoded (d, P.G₀.encode d (β • P.G₀.generator d), P.G₁.encode d (γ • P.G₁.generator d)) =
      P.GT.encode d ((β * γ) • P.GT.generator d) := by
  rw [P.pairEncoded_encode, P.pair_smul_generator_smul_generator]

private theorem advantage_dbdhRandomGame_afghL1_le (P : PairingGroupFamily)
    (mkPk : ℕ → (d : P.G₀.Desc) → P.G₀.Carrier d → ProbComp (List Bool))
    {valid : ℕ → List Bool → List Bool → List Bool → Bool} {d : ℕ → P.G₀.Desc}
    (hsound : ∀ n pk m₀ m₁, valid n pk m₀ m₁ = true →
      m₀ ∈ Set.range (P.GT.encode (d n)) ∧ m₁ ∈ Set.range (P.GT.encode (d n)))
    (adversary : AdversaryOf (List Bool)) (n : ℕ) :
    Game.advantage
      (P.dbdhRandomGame (fun k => PMF.pure (d k))
        (afghL1DBDHDistinguisherWith P mkPk valid adversary false) n)
      (P.dbdhRandomGame (fun k => PMF.pure (d k))
        (afghL1DBDHDistinguisherWith P mkPk valid adversary true) n) ≤
      (P.G₀.order (d n) : ℝ≥0)⁻¹ := by
  have : Fact (P.G₀.order (d n)).Prime := ⟨P.G₀.prime_order (d n)⟩
  let q := P.G₀.order (d n)
  let G (bit : Bool) (β : ZMod q) : Game :=
    (PMF.uniformOfFintype (ZMod q)).bind fun α =>
      (PMF.uniformOfFintype (ZMod q)).bind fun δ =>
        (ProbComp.eval (mkPk n (d n) (α • P.G₀.generator (d n)))).bind fun pk =>
          (PMF.uniformOfFintype (ZMod q)).bind fun γ =>
            runCPAOnGame valid bit adversary pk n fun m =>
              PMF.pure (encProd encBits encBits
                (P.GT.encode (d n) (δ • P.GT.generator (d n)),
                  P.GT.toFamily.add (d n, m,
                    P.GT.encode (d n) ((β * γ) • P.GT.generator (d n)))))
  have hside (bit : Bool) :
      P.dbdhRandomGame (fun k => PMF.pure (d k))
        (afghL1DBDHDistinguisherWith P mkPk valid adversary bit) n =
      (PMF.uniformOfFintype (ZMod q)).bind (G bit) := by
    simp only [PairingGroupFamily.dbdhRandomGame, Game.withSetup_pure, eval_dbdhRandomExperiment,
      afghL1DBDHDistinguisherWith, pmf_norm, eval_runCPAOnReduction, pairEncoded_smul_smul_dbdh]
    rw [PMF.bind_comm]
    refine PMF.bind_congr_on_support _ _ _ fun β _ =>
      PMF.bind_congr_on_support _ _ _ fun α _ => ?_
    rw [PMF.bind_comm]
    refine PMF.bind_congr_on_support _ _ _ fun δ _ => ?_
    exact PMF.bind_comm _ _ _
  rw [hside false, hside true]
  simpa only [ZMod.card] using
    advantage_bind_uniformOfFintype_congr_ne_le (0 : ZMod q) (G false) (G true) fun β hβ => by
      dsimp only [G]
      refine PMF.bind_congr_on_support _ _ _ fun α _ =>
        PMF.bind_congr_on_support _ _ _ fun δ _ =>
          PMF.bind_congr_on_support _ _ _ fun pk _ => ?_
      have h0 := runCPAOnGame_bind_uniform_hide P.GT.toFamily (d n) adversary pk n (hsound n pk)
        hβ (fun c₂ => PMF.pure (encProd encBits encBits
          (P.GT.encode (d n) (δ • P.GT.generator (d n)), c₂))) false
      have h1 := runCPAOnGame_bind_uniform_hide P.GT.toFamily (d n) adversary pk n (hsound n pk)
        hβ (fun c₂ => PMF.pure (encProd encBits encBits
          (P.GT.encode (d n) (δ • P.GT.generator (d n)), c₂))) true
      exact h0.trans h1.symm

private theorem advantage_afghL1_mkPk_dbdhReal_le (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (mkPk : ℕ → (d : P.G₀.Desc) → P.G₀.Carrier d → ProbComp (List Bool))
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (adversary : AdversaryOf (List Bool)) (bit : Bool) (n : ℕ) :
    Game.advantage
      ((ProbComp.eval (sampleNonzeroExp P.G₀ n (d n))).bind fun b =>
        (ProbComp.eval (P.G₀.sampleExp n (d n))).bind fun r =>
          (ProbComp.eval
              (mkPk n (d n) ((b : ZMod (P.G₀.order (d n))) • P.G₀.generator (d n)))).bind
            fun pk =>
              runCPAOnGame valid bit adversary pk n fun m => PMF.pure (encProd encBits encBits
                (P.GT.encode (d n)
                  (((b : ZMod (P.G₀.order (d n))) * (r : ZMod (P.G₀.order (d n)))) •
                    P.GT.generator (d n)),
                  P.GT.toFamily.add (d n, m,
                    P.GT.encode (d n) ((r : ZMod (P.G₀.order (d n))) • P.GT.generator (d n))))))
      (P.dbdhRealGame (fun k => PMF.pure (d k))
        (afghL1DBDHDistinguisherWith P mkPk valid adversary bit) n) ≤
      (1 / 2 ^ n + (P.G₀.order (d n) : ℝ≥0)⁻¹) + ((P.G₀.order (d n) : ℝ≥0)⁻¹ + 1 / 2 ^ n) := by
  let K (α r : ZMod (P.G₀.order (d n))) : Game :=
    (ProbComp.eval (mkPk n (d n) (α • P.G₀.generator (d n)))).bind fun pk =>
      runCPAOnGame valid bit adversary pk n fun m => PMF.pure (encProd encBits encBits
        (P.GT.encode (d n) ((α * r) • P.GT.generator (d n)),
          P.GT.toFamily.add (d n, m, P.GT.encode (d n) (r • P.GT.generator (d n)))))
  let mid : Game :=
    (ProbComp.eval (sampleNonzeroExp P.G₀ n (d n))).bind fun b =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order (d n)))).bind fun β =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order (d n)))).bind fun γ =>
          K (b : ZMod (P.G₀.order (d n))) (β * γ)
  have h1 : Game.advantage ((ProbComp.eval (sampleNonzeroExp P.G₀ n (d n))).bind fun b =>
        (ProbComp.eval (P.G₀.sampleExp n (d n))).bind fun r =>
          K (b : ZMod (P.G₀.order (d n))) (r : ZMod (P.G₀.order (d n)))) mid ≤
      1 / 2 ^ n + (P.G₀.order (d n) : ℝ≥0)⁻¹ := by
    rw [PMF.bind_comm, show mid =
        (PMF.uniformOfFintype (ZMod (P.G₀.order (d n)))).bind fun β =>
          (PMF.uniformOfFintype (ZMod (P.G₀.order (d n)))).bind fun γ =>
            (ProbComp.eval (sampleNonzeroExp P.G₀ n (d n))).bind fun b =>
              K (b : ZMod (P.G₀.order (d n))) (β * γ) from by
      dsimp only [mid]
      rw [PMF.bind_comm]
      refine PMF.bind_congr_on_support _ _ _ fun β _ => PMF.bind_comm _ _ _]
    exact advantage_bind_sampleExp_uniform_mul_le P.G₀ n (d n) fun r =>
      (ProbComp.eval (sampleNonzeroExp P.G₀ n (d n))).bind fun b =>
        K (b : ZMod (P.G₀.order (d n))) r
  have h2 : Game.advantage mid (P.dbdhRealGame (fun k => PMF.pure (d k))
      (afghL1DBDHDistinguisherWith P mkPk valid adversary bit) n) ≤
      (P.G₀.order (d n) : ℝ≥0)⁻¹ + 1 / 2 ^ n := by
    have hideal :
        P.dbdhRealGame (fun k => PMF.pure (d k))
          (afghL1DBDHDistinguisherWith P mkPk valid adversary bit) n =
        (PMF.uniformOfFintype (ZMod (P.G₀.order (d n)))).bind fun α =>
          (PMF.uniformOfFintype (ZMod (P.G₀.order (d n)))).bind fun β =>
            (PMF.uniformOfFintype (ZMod (P.G₀.order (d n)))).bind fun γ =>
              K α (β * γ) := by
      simp only [PairingGroupFamily.dbdhRealGame, Game.withSetup_pure, eval_dbdhRealExperiment,
        afghL1DBDHDistinguisherWith, pmf_norm, eval_runCPAOnReduction, pairEncoded_smul_smul_dbdh,
        mul_assoc, K]
    rw [hideal]
    exact advantage_bind_sampleNonzeroExp_le P.G₀ n (d n) fun α =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order (d n)))).bind fun β =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order (d n)))).bind fun γ => K α (β * γ)
  exact (Game.advantage_triangle _ mid _).trans (add_le_add h1 h2)

private theorem eval_afghL1Single_gameOn_eq (P : PairingGroupFamily) (hsym : P.G₁ = P.G₀.self)
    (d : ℕ → P.G₀.Desc) (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (adversary : AdversaryOf (List Bool)) (bit : Bool) (n : ℕ) :
    ProbComp.eval
      (gameOn valid (AFGH.afghKeyGen P d) (AFGH.afghEncrypt₁Encoded P d) adversary bit n) =
    (ProbComp.eval (sampleNonzeroExp P.G₀ n (d n))).bind fun b =>
      (ProbComp.eval (P.G₀.sampleExp n (d n))).bind fun r =>
        (ProbComp.eval (afghL1SingleMkPk P n (d n)
            ((b : ZMod (P.G₀.order (d n))) • P.G₀.generator (d n)))).bind
          fun pk =>
            runCPAOnGame valid bit adversary pk n fun m => PMF.pure (encProd encBits encBits
              (P.GT.encode (d n)
                (((b : ZMod (P.G₀.order (d n))) * (r : ZMod (P.G₀.order (d n)))) •
                  P.GT.generator (d n)),
                P.GT.toFamily.add (d n, m,
                  P.GT.encode (d n) ((r : ZMod (P.G₀.order (d n))) • P.GT.generator (d n))))) := by
  rw [eval_gameOn_eq_bind_runCPAOnGame]
  simp only [AFGH.afghKeyGen, BBS.eval_bbsKeyGen_fst, afghL1SingleMkPk, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun b _ => ?_
  trans runCPAOnGame valid bit adversary
      (encProd P.G₀.encDesc encBits
        (d n, P.G₀.encode (d n) ((b : ZMod (P.G₀.order (d n))) • P.G₀.generator (d n)))) n fun m =>
      (ProbComp.eval (P.G₀.sampleExp n (d n))).bind fun r =>
        PMF.pure (encProd encBits encBits
          (P.GT.encode (d n)
            (((b : ZMod (P.G₀.order (d n))) * (r : ZMod (P.G₀.order (d n)))) •
              P.GT.generator (d n)),
            P.GT.toFamily.add (d n, m,
              P.GT.encode (d n) ((r : ZMod (P.G₀.order (d n))) • P.GT.generator (d n)))))
  · congr 1
    funext m
    exact AFGH.eval_afghEncrypt₁Encoded hsym d n (b : ZMod (P.G₀.order (d n))) m
  · exact runCPAOnGame_bind_right valid bit adversary _ n (ProbComp.eval (P.G₀.sampleExp n (d n))) _

private theorem eval_afghL1Pre_gameOn_eq (P : PairingGroupFamily) (hsym : P.G₁ = P.G₀.self)
    (d : ℕ → P.G₀.Desc) (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (adversary : AdversaryOf (List Bool)) (bit : Bool) (n : ℕ) :
    ProbComp.eval (gameOn valid (AFGH.afghLevel1PreKeyGen P d)
      (AFGH.afghLevel1PreEncryptEncoded P d) adversary bit n) =
    (ProbComp.eval (sampleNonzeroExp P.G₀ n (d n))).bind fun b =>
      (ProbComp.eval (P.G₀.sampleExp n (d n))).bind fun r =>
        (ProbComp.eval
            (afghL1PreMkPk P n (d n) ((b : ZMod (P.G₀.order (d n))) • P.G₀.generator (d n)))).bind
          fun pk =>
            runCPAOnGame valid bit adversary pk n fun m => PMF.pure (encProd encBits encBits
              (P.GT.encode (d n)
                (((b : ZMod (P.G₀.order (d n))) * (r : ZMod (P.G₀.order (d n)))) •
                  P.GT.generator (d n)),
                P.GT.toFamily.add (d n, m,
                  P.GT.encode (d n) ((r : ZMod (P.G₀.order (d n))) • P.GT.generator (d n))))) := by
  rw [eval_gameOn_eq_bind_runCPAOnGame, AFGH.eval_afghLevel1PreKeyGen_fst, PMF.bind_bind]
  simp only [afghL1PreMkPk, pmf_norm, P.G₀.smul_encode, smul_smul]
  refine PMF.bind_congr_on_support _ _ _ fun b _ => ?_
  rw [PMF.bind_comm]
  refine PMF.bind_congr_on_support _ _ _ fun c hc => ?_
  obtain ⟨hc0, hcq⟩ := sampleNonzeroExp_pos_lt P.G₀ n (d n) hc
  have hinv := natCast_modInv_eq_inv (P.G₀.prime_order (d n)) hc0 hcq
  rw [hinv]
  let pkB := encProd P.G₀.encDesc encBits
    (d n, P.G₀.encode (d n) ((b : ZMod (P.G₀.order (d n))) • P.G₀.generator (d n)))
  let pkC := encProd P.G₀.encDesc encBits
    (d n, P.G₀.encode (d n) ((c : ZMod (P.G₀.order (d n))) • P.G₀.generator (d n)))
  let rk := P.G₀.encode (d n)
    (((c : ZMod (P.G₀.order (d n)))⁻¹ * (b : ZMod (P.G₀.order (d n)))) • P.G₀.generator (d n))
  let pkBundle := encProd encBits (encProd encBits (encProd encBits encBits))
    (pkB, encNat c, pkC, rk)
  trans runCPAOnGame valid bit adversary pkBundle n fun m =>
      (ProbComp.eval (P.G₀.sampleExp n (d n))).bind fun r =>
        PMF.pure (encProd encBits encBits
          (P.GT.encode (d n)
            (((b : ZMod (P.G₀.order (d n))) * (r : ZMod (P.G₀.order (d n)))) •
              P.GT.generator (d n)),
            P.GT.toFamily.add (d n, m,
              P.GT.encode (d n) ((r : ZMod (P.G₀.order (d n))) • P.GT.generator (d n)))))
  · congr 1
    funext m
    rw [AFGH.eval_afghLevel1PreEncryptEncoded_bundle,
      AFGH.eval_afghEncrypt₁Encoded hsym d n (b : ZMod (P.G₀.order (d n))) m]
  · exact runCPAOnGame_bind_right valid bit adversary pkBundle n
      (ProbComp.eval (P.G₀.sampleExp n (d n))) _

/-- **Encoded target-group IND-CPA security for `AFGH` level 1 under `DecisionBDH`**. -/
theorem indcpaOn_afghEncrypt₁Encoded {P : PairingGroupFamily} {d : ℕ → P.G₀.Desc}
    (hDBDH : P.DecisionBDH (fun n => PMF.pure (d n))) (hsym : P.G₁ = P.G₀.self)
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    (hvalid : ComputableInPolyTime (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encBits) encBool)
    (hsound : ∀ n pk m₀ m₁, valid n pk m₀ m₁ = true →
      m₀ ∈ Set.range (P.GT.encode (d n)) ∧ m₁ ∈ Set.range (P.GT.encode (d n))) :
    INDCPAOn valid encBits (AFGH.afghKeyGen P d) (AFGH.afghEncrypt₁Encoded P d) := by
  have _ := hd
  intro adv hA
  have hB : Negligible fun n =>
      (1 / 2 ^ n + (P.G₀.order (d n) : ℝ≥0)⁻¹) + ((P.G₀.order (d n) : ℝ≥0)⁻¹ + 1 / 2 ^ n) :=
    (negligible_one_div_two_pow.add hDBDH.negligible_inv_order).add
      (hDBDH.negligible_inv_order.add negligible_one_div_two_pow)
  exact indcpaOn_of_symmetric_reduction adv
    (fun bit n => P.dbdhRealGame (fun k => PMF.pure (d k))
      (afghL1DBDHDistinguisherWith P (afghL1SingleMkPk P) valid adv bit) n)
    (fun bit n => P.dbdhRandomGame (fun k => PMF.pure (d k))
      (afghL1DBDHDistinguisherWith P (afghL1SingleMkPk P) valid adv bit) n)
    hB hDBDH.negligible_inv_order
    (fun bit n => by
      rw [eval_afghL1Single_gameOn_eq P hsym d valid adv bit n]
      exact advantage_afghL1_mkPk_dbdhReal_le P d (afghL1SingleMkPk P) valid adv bit n)
    (fun n => advantage_dbdhRandomGame_afghL1_le P (afghL1SingleMkPk P) hsound adv n)
    (hDBDH _ (isPPT_afghL1DBDHDistinguisherWith P (bit := false)
      (isPPTOn_afghL1SingleMkPk P) hvalid hA))
    (hDBDH _ (isPPT_afghL1DBDHDistinguisherWith P (bit := true)
      (isPPTOn_afghL1SingleMkPk P) hvalid hA))

/-- **`AFGH` level 1 satisfies `INDCPAOn` over any polytime target-group recognizer**. -/
theorem indcpaOn_afghGroupEncrypt₁ {P : PairingGroupFamily} {d : ℕ → P.G₀.Desc}
    (hDBDH : P.DecisionBDH (fun n => PMF.pure (d n))) (hsym : P.G₁ = P.G₀.self)
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    {isElem : P.G₀.Desc × List Bool → Bool}
    (hElem : ComputableInPolyTime isElem (encProd P.G₀.encDesc encBits) encBool)
    (hsoundElem : ∀ desc w, isElem (desc, w) = true → w ∈ Set.range (P.GT.encode desc)) :
    INDCPAOn (fun n _ m₀ m₁ => isElem (d n, m₀) && isElem (d n, m₁)) encBits
      (AFGH.afghKeyGen P d) (AFGH.afghEncrypt₁Encoded P d) :=
  indcpaOn_afghEncrypt₁Encoded hDBDH hsym hd
    (computableInPolyTime_targetElemValid P hElem hd) fun n _ m₀ m₁ h => by
      simp only [Bool.and_eq_true] at h
      exact ⟨hsoundElem (d n) m₀ h.1, hsoundElem (d n) m₁ h.2⟩

/-- **Single-bit IND-CPA security for `AFGH` level 1 under `DecisionBDH`**. -/
theorem indcpa_afghEncryptBit₁ {P : PairingGroupFamily} {d : ℕ → P.G₀.Desc}
    (hDBDH : P.DecisionBDH (fun n => PMF.pure (d n))) (hsym : P.G₁ = P.G₀.self)
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    INDCPA (AFGH.afghKeyGen P d) (AFGH.afghEncryptBit₁ P d) :=
  indcpaBit_of_indcpaOn_encoded (F := P.GT.toFamily) hd fun _ hv hs =>
    indcpaOn_afghEncrypt₁Encoded hDBDH hsym hd hv hs

/-- **Multi-bit word IND-CPA security for `AFGH` level 1 (`afghWordEncrypt₁`)** under
`DecisionBDH`. -/
theorem wordINDCPA_afghWordEncrypt₁ {P : PairingGroupFamily} {d : ℕ → P.G₀.Desc}
    (hDBDH : P.DecisionBDH (fun n => PMF.pure (d n))) (hsym : P.G₁ = P.G₀.self)
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    WordINDCPA (AFGH.afghKeyGen P d) (AFGH.afghWordEncrypt₁ P d) :=
  (indcpa_afghEncryptBit₁ hDBDH hsym hd).wordINDCPA_bitwiseEncrypt
    (BBS.isPPTOn_bbsKeyGen (F := P.G₀) hd) (AFGH.isPPTOn_afghEncryptBit₁ hd)

/-- **Multi-challenge CPA-oracle word security for `AFGH` level 1 (`afghWordEncrypt₁`)**. -/
theorem wordINDCPAOracle_afghWordEncrypt₁ {P : PairingGroupFamily} {d : ℕ → P.G₀.Desc}
    (hDBDH : P.DecisionBDH (fun n => PMF.pure (d n))) (hsym : P.G₁ = P.G₀.self)
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    WordINDCPAOracle (AFGH.afghKeyGen P d) (AFGH.afghWordEncrypt₁ P d) :=
  (wordINDCPA_afghWordEncrypt₁ hDBDH hsym hd).wordINDCPAOracle (AFGH.isPPTOn_afghWordEncrypt₁ hd)

/-- Multi-bit corrupt-delegator level-1 PRE encryption for `AFGH`. -/
noncomputable abbrev afghLevel1PreWordEncrypt (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc) :
    ℕ → List Bool → List Bool → ProbComp (List Bool) :=
  bitwiseEncrypt (AFGH.afghLevel1PreEncryptBit P d)

/-- **Encoded corrupt-delegator level-1 PRE-CPA security for `AFGH` under `DecisionBDH`**: holds
even when the adversary sees `(pkB, skC, pkC, rk_{C → B})`. -/
theorem indcpaOn_afghLevel1PreEncryptEncoded {P : PairingGroupFamily} {d : ℕ → P.G₀.Desc}
    (hDBDH : P.DecisionBDH (fun n => PMF.pure (d n))) (hsym : P.G₁ = P.G₀.self)
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    (hvalid : ComputableInPolyTime (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encBits) encBool)
    (hsound : ∀ n pk m₀ m₁, valid n pk m₀ m₁ = true →
      m₀ ∈ Set.range (P.GT.encode (d n)) ∧ m₁ ∈ Set.range (P.GT.encode (d n))) :
    INDCPAOn valid encBits (AFGH.afghLevel1PreKeyGen P d)
      (AFGH.afghLevel1PreEncryptEncoded P d) := by
  have _ := hd
  intro adv hA
  have hB : Negligible fun n =>
      (1 / 2 ^ n + (P.G₀.order (d n) : ℝ≥0)⁻¹) + ((P.G₀.order (d n) : ℝ≥0)⁻¹ + 1 / 2 ^ n) :=
    (negligible_one_div_two_pow.add hDBDH.negligible_inv_order).add
      (hDBDH.negligible_inv_order.add negligible_one_div_two_pow)
  exact indcpaOn_of_symmetric_reduction adv
    (fun bit n => P.dbdhRealGame (fun k => PMF.pure (d k))
      (afghL1DBDHDistinguisherWith P (afghL1PreMkPk P) valid adv bit) n)
    (fun bit n => P.dbdhRandomGame (fun k => PMF.pure (d k))
      (afghL1DBDHDistinguisherWith P (afghL1PreMkPk P) valid adv bit) n)
    hB hDBDH.negligible_inv_order
    (fun bit n => by
      rw [eval_afghL1Pre_gameOn_eq P hsym d valid adv bit n]
      exact advantage_afghL1_mkPk_dbdhReal_le P d (afghL1PreMkPk P) valid adv bit n)
    (fun n => advantage_dbdhRandomGame_afghL1_le P (afghL1PreMkPk P) hsound adv n)
    (hDBDH _ (isPPT_afghL1DBDHDistinguisherWith P (bit := false)
      (isPPTOn_afghL1PreMkPk P) hvalid hA))
    (hDBDH _ (isPPT_afghL1DBDHDistinguisherWith P (bit := true)
      (isPPTOn_afghL1PreMkPk P) hvalid hA))

/-- **`AFGH` level-1 PRE satisfies `INDCPAOn` over any polytime target-group recognizer**. -/
theorem indcpaOn_afghGroupLevel1PreEncrypt {P : PairingGroupFamily} {d : ℕ → P.G₀.Desc}
    (hDBDH : P.DecisionBDH (fun n => PMF.pure (d n))) (hsym : P.G₁ = P.G₀.self)
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    {isElem : P.G₀.Desc × List Bool → Bool}
    (hElem : ComputableInPolyTime isElem (encProd P.G₀.encDesc encBits) encBool)
    (hsoundElem : ∀ desc w, isElem (desc, w) = true → w ∈ Set.range (P.GT.encode desc)) :
    INDCPAOn (fun n _ m₀ m₁ => isElem (d n, m₀) && isElem (d n, m₁)) encBits
      (AFGH.afghLevel1PreKeyGen P d) (AFGH.afghLevel1PreEncryptEncoded P d) :=
  indcpaOn_afghLevel1PreEncryptEncoded hDBDH hsym hd
    (computableInPolyTime_targetElemValid P hElem hd) fun n _ m₀ m₁ h => by
      simp only [Bool.and_eq_true] at h
      exact ⟨hsoundElem (d n) m₀ h.1, hsoundElem (d n) m₁ h.2⟩

/-- **Single-bit corrupt-delegator level-1 PRE-CPA security for `AFGH` under `DecisionBDH`**. -/
theorem indcpa_afghLevel1PreEncryptBit {P : PairingGroupFamily} {d : ℕ → P.G₀.Desc}
    (hDBDH : P.DecisionBDH (fun n => PMF.pure (d n))) (hsym : P.G₁ = P.G₀.self)
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    INDCPA (AFGH.afghLevel1PreKeyGen P d) (AFGH.afghLevel1PreEncryptBit P d) :=
  indcpaBit_of_indcpaOn_encoded (F := P.GT.toFamily) hd fun _ hv hs =>
    indcpaOn_afghLevel1PreEncryptEncoded hDBDH hsym hd hv hs

/-- **Multi-bit word corrupt-delegator level-1 PRE-CPA security for `AFGH` under `DecisionBDH`**. -/
theorem wordINDCPA_afghLevel1PreWordEncrypt {P : PairingGroupFamily} {d : ℕ → P.G₀.Desc}
    (hDBDH : P.DecisionBDH (fun n => PMF.pure (d n))) (hsym : P.G₁ = P.G₀.self)
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    WordINDCPA (AFGH.afghLevel1PreKeyGen P d) (afghLevel1PreWordEncrypt P d) :=
  (indcpa_afghLevel1PreEncryptBit hDBDH hsym hd).wordINDCPA_bitwiseEncrypt
    (AFGH.isPPTOn_afghLevel1PreKeyGen hd) (AFGH.isPPTOn_afghLevel1PreEncryptBit hd)

/-- **Multi-challenge CPA-oracle corrupt-delegator level-1 PRE-CPA security for `AFGH`**. -/
theorem wordINDCPAOracle_afghLevel1PreWordEncrypt {P : PairingGroupFamily} {d : ℕ → P.G₀.Desc}
    (hDBDH : P.DecisionBDH (fun n => PMF.pure (d n))) (hsym : P.G₁ = P.G₀.self)
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    WordINDCPAOracle (AFGH.afghLevel1PreKeyGen P d) (afghLevel1PreWordEncrypt P d) :=
  (wordINDCPA_afghLevel1PreWordEncrypt hDBDH hsym hd).wordINDCPAOracle
    (isPPTOn_bitwiseEncrypt (AFGH.isPPTOn_afghLevel1PreEncryptBit hd))

end AFGHLevel1

/-! ### `AFGH` Level-2 IND-CPA and Honest-Delegatee PRE-CPA security under `InvDBDH` -/

section AFGHLevel2

private noncomputable def afghL2InvDBDHDistinguisherWith (P : PairingGroupFamily)
    (mkPk : ℕ → (d : P.G₀.Desc) → P.G₀.Carrier d → ProbComp (List Bool))
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (adversary : AdversaryOf (List Bool)) (bit : Bool) : InvDBDHDistinguisher P :=
  fun n d u z => do
    let pk ← mkPk n d u
    runCPAOnReduction valid bit adversary pk n fun m => do
      let r ← P.G₀.sampleExp n d
      let c₁ := P.G₀.smul (d, r, P.G₀.encode d (P.G₀.generator d))
      let c₂ := P.GT.toFamily.add (d, m, P.GT.toFamily.smul (d, r, P.GT.encode d z))
      return encProd encBits encBits (c₁, c₂)

private noncomputable def afghL2SingleMkPk (P : PairingGroupFamily)
    (_n : ℕ) (d : P.G₀.Desc) (u : P.G₀.Carrier d) : ProbComp (List Bool) :=
  pure (encProd P.G₀.encDesc encBits (d, P.G₀.encode d u))

private noncomputable def afghL2PreMkPk (P : PairingGroupFamily)
    (n : ℕ) (d : P.G₀.Desc) (u : P.G₀.Carrier d) : ProbComp (List Bool) := do
  let rkRaw ← P.G₀.sampleExp n d
  let rkMod := rkRaw % P.G₀.order d
  let pkA := encProd P.G₀.encDesc encBits (d, P.G₀.encode d u)
  let pkB := encProd P.G₀.encDesc encBits (d, P.G₀.smul (d, rkMod, P.G₀.encode d u))
  let rkAB := P.G₀.smul (d, rkMod, P.G₀.encode d (P.G₀.generator d))
  return encProd encBits (encProd encBits encBits) (pkA, pkB, rkAB)

private theorem isPPTOn_afghL2SingleMkPk (P : PairingGroupFamily) :
    IsPPTOn (encInvDBDHInput P) encBits fun x =>
      afghL2SingleMkPk P x.secParam x.groupParameters x.basePublic := by
  have hid := ComputableInPolyTime.id' (encIn := encInvDBDHInput P)
  exact ((encInvDBDHInput_groupParameters_polyTime P hid).prod
    (encInvDBDHInput_basePublic_polyTime P hid)).encoding_comp.isPPTOn

private theorem isPPTOn_afghL2PreMkPk (P : PairingGroupFamily) :
    IsPPTOn (encInvDBDHInput P) encBits fun x =>
      afghL2PreMkPk P x.secParam x.groupParameters x.basePublic := by
  unfold afghL2PreMkPk
  have hid := ComputableInPolyTime.id' (encIn := encInvDBDHInput P)
  have hsec := encInvDBDHInput_secParam_polyTime P hid
  have hd := encInvDBDHInput_groupParameters_polyTime P hid
  have hx := ComputableInPolyTime.fst (encInvDBDHInput P) encNat
  have hr := ComputableInPolyTime.snd (encInvDBDHInput P) encNat
  have hd1 := encInvDBDHInput_groupParameters_polyTime P hx
  have hu1 := encInvDBDHInput_basePublic_polyTime P hx
  have hmod := ComputableInPolyTime.binary_mod' hr (P.G₀.computableInPolyTime_order.comp hd1)
  have hpkA := (hd1.prod hu1).encoding_comp
  have hpkB := (hd1.prod (P.G₀.computableInPolyTime_smul.comp
    (hd1.prod (hmod.prod hu1)))).encoding_comp
  have hrk := P.G₀.computableInPolyTime_smul.comp
    (hd1.prod (hmod.prod (P.G₀.computableInPolyTime_encode_generator hd1)))
  exact (P.G₀.isPPTOn_sampleExp hsec hd).bind_with
    (hpkA.prod (hpkB.prod hrk).encoding_comp).encoding_comp.isPPTOn

private theorem isPPT_afghL2InvDBDHDistinguisherWith (P : PairingGroupFamily)
    {mkPk : ℕ → (d : P.G₀.Desc) → P.G₀.Carrier d → ProbComp (List Bool)}
    {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    {adversary : AdversaryOf (List Bool)} {bit : Bool}
    (hmkPk : IsPPTOn (encInvDBDHInput P) encBits fun x =>
      mkPk x.secParam x.groupParameters x.basePublic)
    (hvalid : ComputableInPolyTime
      (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁) (encChallengePairInput encBits) encBool)
    (hA : adversary.IsPPT encBits) :
    (afghL2InvDBDHDistinguisherWith P mkPk valid adversary bit).IsPPT := by
  let EMid := encProd (encInvDBDHInput P) encBits
  have hid := ComputableInPolyTime.id' (encIn := encInvDBDHInput P)
  have hsec1 : ComputableInPolyTime (fun q : InvDBDHInput P × List Bool => q.1.secParam)
      EMid encUnary :=
    (encInvDBDHInput_secParam_polyTime P hid).comp (ComputableInPolyTime.fst _ _)
  have hpk1 : ComputableInPolyTime (fun q : InvDBDHInput P × List Bool => q.2) EMid encBits :=
    ComputableInPolyTime.snd _ _
  have hmkCt : IsPPTOn (encProd EMid encBits) encBits fun r => do
      let s ← P.G₀.sampleExp r.1.1.secParam r.1.1.groupParameters
      let c₁ := P.G₀.smul (r.1.1.groupParameters, s,
        P.G₀.encode r.1.1.groupParameters (P.G₀.generator r.1.1.groupParameters))
      let c₂ := P.GT.toFamily.add (r.1.1.groupParameters, r.2,
        P.GT.toFamily.smul (r.1.1.groupParameters, s,
          P.GT.encode r.1.1.groupParameters r.1.1.candidateTarget))
      return encProd encBits encBits (c₁, c₂) := by
    have hx := (ComputableInPolyTime.fst EMid encBits).fst'
    have hs1 := encInvDBDHInput_secParam_polyTime P hx
    have hd1 := encInvDBDHInput_groupParameters_polyTime P hx
    have houter := ComputableInPolyTime.fst (encProd EMid encBits) encNat
    have hr := ComputableInPolyTime.snd (encProd EMid encBits) encNat
    have hx2 := houter.fst'.fst'
    have hd2 := encInvDBDHInput_groupParameters_polyTime P hx2
    have hz2 := encInvDBDHInput_candidateTarget_polyTime P hx2
    have hm2 := houter.snd'
    have hc₁ := P.G₀.computableInPolyTime_smul.comp
      (hd2.prod (hr.prod (P.G₀.computableInPolyTime_encode_generator hd2)))
    have hc₂ := P.GT.toFamily.computableInPolyTime_add.comp
      (hd2.prod (hm2.prod (P.GT.toFamily.computableInPolyTime_smul.comp (hd2.prod (hr.prod hz2)))))
    exact (P.G₀.isPPTOn_sampleExp hs1 hd1).bind_with (hc₁.prod hc₂).encoding_comp.isPPTOn
  exact hmkPk.bind_with (isPPTOn_runCPAOnReduction hsec1 hpk1 hvalid hmkCt hA)

private theorem advantage_invDbdhRandomGame_to_unif_le (P : PairingGroupFamily)
    (mkPk : ℕ → (d : P.G₀.Desc) → P.G₀.Carrier d → ProbComp (List Bool))
    (d : ℕ → P.G₀.Desc) (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (adversary : AdversaryOf (List Bool)) (bit : Bool) (n : ℕ) :
    Game.advantage
      (invDbdhRandomGame P (fun k => PMF.pure (d k))
        (afghL2InvDBDHDistinguisherWith P mkPk valid adversary bit) n)
      ((PMF.uniformOfFintype (ZMod (P.G₀.order (d n)))).bind fun r =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order (d n)))).bind fun α =>
          (ProbComp.eval (mkPk n (d n) (α • P.G₀.generator (d n)))).bind fun pk =>
            (PMF.uniformOfFintype (ZMod (P.G₀.order (d n)))).bind fun δ =>
              runCPAOnGame valid bit adversary pk n fun m =>
                PMF.pure (encProd encBits encBits
                  (P.G₀.encode (d n) (r • P.G₀.generator (d n)),
                    P.GT.toFamily.add (d n, m,
                      P.GT.encode (d n) ((r * δ) • P.GT.generator (d n)))))) ≤ 1 / 2 ^ n := by
  let q := P.G₀.order (d n)
  let K (r : ZMod q) : Game :=
    (PMF.uniformOfFintype (ZMod q)).bind fun α =>
      (ProbComp.eval (mkPk n (d n) (α • P.G₀.generator (d n)))).bind fun pk =>
        (PMF.uniformOfFintype (ZMod q)).bind fun δ =>
          runCPAOnGame valid bit adversary pk n fun m =>
            PMF.pure (encProd encBits encBits
              (P.G₀.encode (d n) (r • P.G₀.generator (d n)),
                P.GT.toFamily.add (d n, m,
                  P.GT.encode (d n) ((r * δ) • P.GT.generator (d n)))))
  have h1 :
      invDbdhRandomGame P (fun k => PMF.pure (d k))
        (afghL2InvDBDHDistinguisherWith P mkPk valid adversary bit) n =
      (ProbComp.eval (P.G₀.sampleExp n (d n))).bind fun r => K (r : ZMod q) := by
    simp only [invDbdhRandomGame, PMF.pure_bind, invDbdhRandomExperiment,
      afghL2InvDBDHDistinguisherWith, pmf_norm, eval_runCPAOnReduction, P.G₀.smul_encode,
      P.GT.smul_encode, PrimeOrderGroupFamily.Companion.toFamily, smul_smul, K]
    trans (PMF.uniformOfFintype (ZMod q)).bind fun α =>
        (ProbComp.eval (mkPk n (d n) (α • P.G₀.generator (d n)))).bind fun pk =>
          (PMF.uniformOfFintype (ZMod q)).bind fun δ =>
            (ProbComp.eval (P.G₀.sampleExp n (d n))).bind fun r =>
              runCPAOnGame valid bit adversary pk n fun m => PMF.pure (encProd encBits encBits
                (P.G₀.encode (d n) ((r : ZMod q) • P.G₀.generator (d n)),
                  P.GT.toFamily.add (d n, m,
                    P.GT.encode (d n) (((r : ZMod q) * δ) • P.GT.generator (d n)))))
    · refine PMF.bind_congr_on_support _ _ _ fun α _ => ?_
      rw [PMF.bind_comm]
      exact PMF.bind_congr_on_support _ _ _ fun pk _ =>
        PMF.bind_congr_on_support _ _ _ fun δ _ =>
          runCPAOnGame_bind_right valid bit adversary pk n
            (ProbComp.eval (P.G₀.sampleExp n (d n))) _
    · trans (PMF.uniformOfFintype (ZMod q)).bind fun α =>
          (ProbComp.eval (P.G₀.sampleExp n (d n))).bind fun r =>
            (ProbComp.eval (mkPk n (d n) (α • P.G₀.generator (d n)))).bind fun pk =>
              (PMF.uniformOfFintype (ZMod q)).bind fun δ =>
                runCPAOnGame valid bit adversary pk n fun m => PMF.pure (encProd encBits encBits
                  (P.G₀.encode (d n) ((r : ZMod q) • P.G₀.generator (d n)),
                    P.GT.toFamily.add (d n, m,
                      P.GT.encode (d n) (((r : ZMod q) * δ) • P.GT.generator (d n)))))
      · exact PMF.bind_congr_on_support _ _ _ fun α _ => pmf_bind_swap_third _ _ _ _
      · exact PMF.bind_comm _ _ _
  rw [h1]
  exact P.G₀.advantage_bind_sampleExp_le n (d n) K

private theorem advantage_invDbdhRandomGame_afghL2_le (P : PairingGroupFamily)
    (mkPk : ℕ → (d : P.G₀.Desc) → P.G₀.Carrier d → ProbComp (List Bool))
    {valid : ℕ → List Bool → List Bool → List Bool → Bool} {d : ℕ → P.G₀.Desc}
    (hsound : ∀ n pk m₀ m₁, valid n pk m₀ m₁ = true →
      m₀ ∈ Set.range (P.GT.encode (d n)) ∧ m₁ ∈ Set.range (P.GT.encode (d n)))
    (adversary : AdversaryOf (List Bool)) (n : ℕ) :
    Game.advantage
      (invDbdhRandomGame P (fun k => PMF.pure (d k))
        (afghL2InvDBDHDistinguisherWith P mkPk valid adversary false) n)
      (invDbdhRandomGame P (fun k => PMF.pure (d k))
        (afghL2InvDBDHDistinguisherWith P mkPk valid adversary true) n) ≤
      1 / 2 ^ n + ((P.G₀.order (d n) : ℝ≥0)⁻¹ + 1 / 2 ^ n) := by
  have : Fact (P.G₀.order (d n)).Prime := ⟨P.G₀.prime_order (d n)⟩
  let q := P.G₀.order (d n)
  let U (bit : Bool) (r : ZMod q) : Game :=
    (PMF.uniformOfFintype (ZMod q)).bind fun α =>
      (ProbComp.eval (mkPk n (d n) (α • P.G₀.generator (d n)))).bind fun pk =>
        (PMF.uniformOfFintype (ZMod q)).bind fun δ =>
          runCPAOnGame valid bit adversary pk n fun m =>
            PMF.pure (encProd encBits encBits
              (P.G₀.encode (d n) (r • P.G₀.generator (d n)),
                P.GT.toFamily.add (d n, m,
                  P.GT.encode (d n) ((r * δ) • P.GT.generator (d n)))))
  have hunif_le : Game.advantage ((PMF.uniformOfFintype (ZMod q)).bind (U false))
      ((PMF.uniformOfFintype (ZMod q)).bind (U true)) ≤ (q : ℝ≥0)⁻¹ := by
    simpa only [ZMod.card] using
      advantage_bind_uniformOfFintype_congr_ne_le (0 : ZMod q) (U false) (U true) fun r hr => by
        dsimp only [U]
        refine PMF.bind_congr_on_support _ _ _ fun α _ =>
          PMF.bind_congr_on_support _ _ _ fun pk _ => ?_
        have h0 := runCPAOnGame_bind_uniform_hide P.GT.toFamily (d n) adversary pk n (hsound n pk)
          hr (fun c₂ => PMF.pure (encProd encBits encBits
            (P.G₀.encode (d n) (r • P.G₀.generator (d n)), c₂))) false
        have h1 := runCPAOnGame_bind_uniform_hide P.GT.toFamily (d n) adversary pk n (hsound n pk)
          hr (fun c₂ => PMF.pure (encProd encBits encBits
            (P.G₀.encode (d n) (r • P.G₀.generator (d n)), c₂))) true
        exact h0.trans h1.symm
  exact (Game.advantage_triangle _ ((PMF.uniformOfFintype (ZMod q)).bind (U false)) _).trans
    (add_le_add (advantage_invDbdhRandomGame_to_unif_le P mkPk d valid adversary false n)
      ((Game.advantage_triangle _ ((PMF.uniformOfFintype (ZMod q)).bind (U true)) _).trans
        (add_le_add hunif_le (by
          rw [Game.advantage_comm]
          exact advantage_invDbdhRandomGame_to_unif_le P mkPk d valid adversary true n))))

private noncomputable def afghL2EncGame (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (mkPk : ℕ → (d : P.G₀.Desc) → P.G₀.Carrier d → ProbComp (List Bool))
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (adversary : AdversaryOf (List Bool)) (bit : Bool) (n : ℕ)
    (α r : ZMod (P.G₀.order (d n))) : Game :=
  (ProbComp.eval (mkPk n (d n) (α • P.G₀.generator (d n)))).bind fun pk =>
    runCPAOnGame valid bit adversary pk n fun m => PMF.pure (encProd encBits encBits
      (P.G₀.encode (d n) (r • (α • P.G₀.generator (d n))),
        P.GT.toFamily.add (d n, m, P.GT.encode (d n) (r • P.GT.generator (d n)))))

private noncomputable def afghL2InvGame (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (mkPk : ℕ → (d : P.G₀.Desc) → P.G₀.Carrier d → ProbComp (List Bool))
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (adversary : AdversaryOf (List Bool)) (bit : Bool) (n : ℕ)
    (α r' : ZMod (P.G₀.order (d n))) : Game :=
  (ProbComp.eval (mkPk n (d n) (α • P.G₀.generator (d n)))).bind fun pk =>
    runCPAOnGame valid bit adversary pk n fun m => PMF.pure (encProd encBits encBits
      (P.G₀.encode (d n) (r' • P.G₀.generator (d n)),
        P.GT.toFamily.add (d n, m, P.GT.encode (d n) (r' • (α⁻¹ • P.GT.generator (d n))))))

private theorem afghL2Enc_uniform_eq_afghL2Inv_uniform (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (mkPk : ℕ → (d : P.G₀.Desc) → P.G₀.Carrier d → ProbComp (List Bool))
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (adversary : AdversaryOf (List Bool)) (bit : Bool) (n : ℕ)
    {a : ℕ} (ha0 : 0 < a) (haq : a < P.G₀.order (d n)) :
    (PMF.uniformOfFintype (ZMod (P.G₀.order (d n)))).bind
        (afghL2EncGame P d mkPk valid adversary bit n (a : ZMod (P.G₀.order (d n)))) =
      (PMF.uniformOfFintype (ZMod (P.G₀.order (d n)))).bind
        (afghL2InvGame P d mkPk valid adversary bit n (a : ZMod (P.G₀.order (d n)))) := by
  have : Fact (P.G₀.order (d n)).Prime := ⟨P.G₀.prime_order (d n)⟩
  have ha : (a : ZMod (P.G₀.order (d n))) ≠ 0 := natCast_ne_zero_of_pos_lt ha0 haq
  rw [← bind_uniform_mul_left (inv_ne_zero ha)]
  refine PMF.bind_congr_on_support _ _ _ fun r' _ => ?_
  dsimp only [afghL2EncGame, afghL2InvGame]
  have hc₁ : ((a : ZMod (P.G₀.order (d n)))⁻¹ * r') •
      ((a : ZMod (P.G₀.order (d n))) • P.G₀.generator (d n)) =
      r' • P.G₀.generator (d n) := by
    rw [smul_smul, mul_assoc, mul_comm r' (a : ZMod (P.G₀.order (d n))), ← mul_assoc,
      inv_mul_cancel₀ ha, one_mul]
  have hc₂ : ((a : ZMod (P.G₀.order (d n)))⁻¹ * r') • P.GT.generator (d n) =
      r' • ((a : ZMod (P.G₀.order (d n)))⁻¹ • P.GT.generator (d n)) := by
    rw [mul_comm (a : ZMod (P.G₀.order (d n)))⁻¹ r', smul_smul]
  rw [hc₁, hc₂]

private theorem eval_invDbdhRealGame_afghL2 (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (mkPk : ℕ → (d : P.G₀.Desc) → P.G₀.Carrier d → ProbComp (List Bool))
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (adversary : AdversaryOf (List Bool)) (bit : Bool) (n : ℕ) :
    invDbdhRealGame P (fun k => PMF.pure (d k))
      (afghL2InvDBDHDistinguisherWith P mkPk valid adversary bit) n =
      (PMF.uniformOfFintype (ZMod (P.G₀.order (d n)))).bind fun α =>
        (ProbComp.eval (P.G₀.sampleExp n (d n))).bind fun r' =>
          afghL2InvGame P d mkPk valid adversary bit n α (r' : ZMod (P.G₀.order (d n))) := by
  simp only [invDbdhRealGame, PMF.pure_bind, invDbdhRealExperiment,
    afghL2InvDBDHDistinguisherWith, pmf_norm, eval_runCPAOnReduction, P.G₀.smul_encode,
    P.GT.smul_encode, PrimeOrderGroupFamily.Companion.toFamily, afghL2InvGame]
  refine PMF.bind_congr_on_support _ _ _ fun α _ => ?_
  exact (PMF.bind_congr_on_support _ _ _ fun pk _ =>
    runCPAOnGame_bind_right valid bit adversary pk n
      (ProbComp.eval (P.G₀.sampleExp n (d n))) _).trans (PMF.bind_comm _ _ _)

private theorem advantage_afghL2_mkPk_invDbdhReal_le (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (mkPk : ℕ → (d : P.G₀.Desc) → P.G₀.Carrier d → ProbComp (List Bool))
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (adversary : AdversaryOf (List Bool)) (bit : Bool) (n : ℕ) :
    Game.advantage
      ((ProbComp.eval (sampleNonzeroExp P.G₀ n (d n))).bind fun a =>
        (ProbComp.eval (P.G₀.sampleExp n (d n))).bind fun r =>
          afghL2EncGame P d mkPk valid adversary bit n
            (a : ZMod (P.G₀.order (d n))) (r : ZMod (P.G₀.order (d n))))
      (invDbdhRealGame P (fun k => PMF.pure (d k))
        (afghL2InvDBDHDistinguisherWith P mkPk valid adversary bit) n) ≤
      (1 / 2 ^ n + 1 / 2 ^ n) + ((P.G₀.order (d n) : ℝ≥0)⁻¹ + 1 / 2 ^ n) := by
  let G1 : Game :=
    (ProbComp.eval (sampleNonzeroExp P.G₀ n (d n))).bind fun a =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order (d n)))).bind
        (afghL2InvGame P d mkPk valid adversary bit n (a : ZMod (P.G₀.order (d n))))
  let G2 : Game :=
    (ProbComp.eval (sampleNonzeroExp P.G₀ n (d n))).bind fun a =>
      (ProbComp.eval (P.G₀.sampleExp n (d n))).bind fun r' =>
        afghL2InvGame P d mkPk valid adversary bit n
          (a : ZMod (P.G₀.order (d n))) (r' : ZMod (P.G₀.order (d n)))
  have h1 :
      Game.advantage
        ((ProbComp.eval (sampleNonzeroExp P.G₀ n (d n))).bind fun a =>
          (ProbComp.eval (P.G₀.sampleExp n (d n))).bind fun r =>
            afghL2EncGame P d mkPk valid adversary bit n
              (a : ZMod (P.G₀.order (d n))) (r : ZMod (P.G₀.order (d n))))
        G1 ≤ 1 / 2 ^ n := by
    have hswap : G1 =
        (ProbComp.eval (sampleNonzeroExp P.G₀ n (d n))).bind fun a =>
          (PMF.uniformOfFintype (ZMod (P.G₀.order (d n)))).bind
            (afghL2EncGame P d mkPk valid adversary bit n (a : ZMod (P.G₀.order (d n)))) := by
      refine PMF.bind_congr_on_support _ _ _ fun a ha => ?_
      obtain ⟨ha0, haq⟩ := sampleNonzeroExp_pos_lt P.G₀ n (d n) ha
      exact (afghL2Enc_uniform_eq_afghL2Inv_uniform P d mkPk valid adversary bit n ha0 haq).symm
    rw [hswap, PMF.bind_comm (ProbComp.eval (sampleNonzeroExp P.G₀ n (d n))),
      PMF.bind_comm (ProbComp.eval (sampleNonzeroExp P.G₀ n (d n)))]
    exact P.G₀.advantage_bind_sampleExp_le n (d n) fun r =>
      (ProbComp.eval (sampleNonzeroExp P.G₀ n (d n))).bind fun a =>
        afghL2EncGame P d mkPk valid adversary bit n (a : ZMod (P.G₀.order (d n))) r
  have h2 : Game.advantage G1 G2 ≤ 1 / 2 ^ n := by
    dsimp only [G1, G2]
    rw [PMF.bind_comm, PMF.bind_comm (ProbComp.eval (sampleNonzeroExp P.G₀ n (d n))),
      Game.advantage_comm]
    exact P.G₀.advantage_bind_sampleExp_le n (d n) fun r' =>
      (ProbComp.eval (sampleNonzeroExp P.G₀ n (d n))).bind fun a =>
        afghL2InvGame P d mkPk valid adversary bit n (a : ZMod (P.G₀.order (d n))) r'
  have h3 :
      Game.advantage G2 (invDbdhRealGame P (fun k => PMF.pure (d k))
        (afghL2InvDBDHDistinguisherWith P mkPk valid adversary bit) n) ≤
        (P.G₀.order (d n) : ℝ≥0)⁻¹ + 1 / 2 ^ n := by
    rw [eval_invDbdhRealGame_afghL2]
    exact advantage_bind_sampleNonzeroExp_le P.G₀ n (d n) fun α =>
      (ProbComp.eval (P.G₀.sampleExp n (d n))).bind fun r' =>
        afghL2InvGame P d mkPk valid adversary bit n α (r' : ZMod (P.G₀.order (d n)))
  exact (Game.advantage_triangle _ G2 _).trans
    (add_le_add ((Game.advantage_triangle _ G1 _).trans (add_le_add h1 h2)) h3)

private theorem eval_afghL2Single_gameOn_eq (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (adversary : AdversaryOf (List Bool)) (bit : Bool) (n : ℕ) :
    ProbComp.eval
      (gameOn valid (AFGH.afghKeyGen P d) (AFGH.afghEncrypt₂Encoded P d) adversary bit n) =
    (ProbComp.eval (sampleNonzeroExp P.G₀ n (d n))).bind fun a =>
      (ProbComp.eval (P.G₀.sampleExp n (d n))).bind fun r =>
        afghL2EncGame P d (afghL2SingleMkPk P) valid adversary bit n
          (a : ZMod (P.G₀.order (d n))) (r : ZMod (P.G₀.order (d n))) := by
  rw [eval_gameOn_eq_bind_runCPAOnGame]
  simp only [AFGH.afghKeyGen, BBS.eval_bbsKeyGen_fst, afghL2EncGame, afghL2SingleMkPk, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun a _ => ?_
  trans runCPAOnGame valid bit adversary
      (encProd P.G₀.encDesc encBits
        (d n, P.G₀.encode (d n) ((a : ZMod (P.G₀.order (d n))) • P.G₀.generator (d n)))) n fun m =>
      (ProbComp.eval (P.G₀.sampleExp n (d n))).bind fun r =>
        PMF.pure (encProd encBits encBits
          (P.G₀.encode (d n)
            ((r : ZMod (P.G₀.order (d n))) •
              ((a : ZMod (P.G₀.order (d n))) • P.G₀.generator (d n))),
            P.GT.toFamily.add (d n, m,
              P.GT.encode (d n) ((r : ZMod (P.G₀.order (d n))) • P.GT.generator (d n)))))
  · congr 1
    funext m
    exact AFGH.eval_afghEncrypt₂Encoded d n
      ((a : ZMod (P.G₀.order (d n))) • P.G₀.generator (d n)) m
  · exact runCPAOnGame_bind_right valid bit adversary _ n (ProbComp.eval (P.G₀.sampleExp n (d n))) _

private noncomputable def afghL2PreKernel (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (adversary : AdversaryOf (List Bool)) (bit : Bool) (n : ℕ)
    (a : ZMod (P.G₀.order (d n))) (pkB rk : P.G₀.Carrier (d n)) : Game :=
  (ProbComp.eval (P.G₀.sampleExp n (d n))).bind fun r =>
    let pkAWord := encProd P.G₀.encDesc encBits
      (d n, P.G₀.encode (d n) (a • P.G₀.generator (d n)))
    let pkBWord := encProd P.G₀.encDesc encBits (d n, P.G₀.encode (d n) pkB)
    let pkBundle := encProd encBits (encProd encBits encBits)
      (pkAWord, pkBWord, P.G₀.encode (d n) rk)
    runCPAOnGame valid bit adversary pkBundle n fun m => PMF.pure (encProd encBits encBits
      (P.G₀.encode (d n) ((r : ZMod (P.G₀.order (d n))) • (a • P.G₀.generator (d n))),
        P.GT.toFamily.add (d n, m,
          P.GT.encode (d n) ((r : ZMod (P.G₀.order (d n))) • P.GT.generator (d n)))))

private theorem eval_afghL2Pre_gameOn_eq (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (adversary : AdversaryOf (List Bool)) (bit : Bool) (n : ℕ) :
    ProbComp.eval (gameOn valid (AFGH.afghLevel2PreKeyGen P d)
      (AFGH.afghLevel2PreEncryptEncoded P d) adversary bit n) =
      (ProbComp.eval (sampleNonzeroExp P.G₀ n (d n))).bind fun b =>
        (ProbComp.eval (sampleNonzeroExp P.G₀ n (d n))).bind fun a =>
          afghL2PreKernel P d valid adversary bit n (a : ZMod (P.G₀.order (d n)))
            ((b : ZMod (P.G₀.order (d n))) • P.G₀.generator (d n))
            (((a : ZMod (P.G₀.order (d n)))⁻¹ * (b : ZMod (P.G₀.order (d n)))) •
              P.G₀.generator (d n)) := by
  rw [eval_gameOn_eq_bind_runCPAOnGame, AFGH.eval_afghLevel2PreKeyGen_fst]
  simp only [PMF.bind_bind, PMF.pure_bind]
  rw [PMF.bind_comm]
  refine PMF.bind_congr_on_support _ _ _ fun b _ =>
    PMF.bind_congr_on_support _ _ _ fun a _ => ?_
  dsimp only [afghL2PreKernel]
  let pkAWord := encProd P.G₀.encDesc encBits
    (d n, P.G₀.encode (d n) ((a : ZMod (P.G₀.order (d n))) • P.G₀.generator (d n)))
  let pkBWord := encProd P.G₀.encDesc encBits
    (d n, P.G₀.encode (d n) ((b : ZMod (P.G₀.order (d n))) • P.G₀.generator (d n)))
  let rkWord := P.G₀.encode (d n)
    (((a : ZMod (P.G₀.order (d n)))⁻¹ * (b : ZMod (P.G₀.order (d n)))) • P.G₀.generator (d n))
  let pkBundle := encProd encBits (encProd encBits encBits) (pkAWord, pkBWord, rkWord)
  trans runCPAOnGame valid bit adversary pkBundle n fun m =>
      (ProbComp.eval (P.G₀.sampleExp n (d n))).bind fun r =>
        PMF.pure (encProd encBits encBits
          (P.G₀.encode (d n)
            ((r : ZMod (P.G₀.order (d n))) •
              ((a : ZMod (P.G₀.order (d n))) • P.G₀.generator (d n))),
            P.GT.toFamily.add (d n, m,
              P.GT.encode (d n) ((r : ZMod (P.G₀.order (d n))) • P.GT.generator (d n)))))
  · congr 1
    funext m
    rw [AFGH.eval_afghLevel2PreEncryptEncoded_bundle,
      AFGH.eval_afghEncrypt₂Encoded d n ((a : ZMod (P.G₀.order (d n))) • P.G₀.generator (d n)) m]
  · exact runCPAOnGame_bind_right valid bit adversary pkBundle n
      (ProbComp.eval (P.G₀.sampleExp n (d n))) _

private theorem rekey_afghL2Pre_mid_eq (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (adversary : AdversaryOf (List Bool)) (bit : Bool) (n : ℕ) :
    ((PMF.uniformOfFintype (ZMod (P.G₀.order (d n)))).bind fun bZ =>
      (ProbComp.eval (sampleNonzeroExp P.G₀ n (d n))).bind fun a =>
        afghL2PreKernel P d valid adversary bit n (a : ZMod (P.G₀.order (d n)))
          (bZ • P.G₀.generator (d n))
          (((a : ZMod (P.G₀.order (d n)))⁻¹ * bZ) • P.G₀.generator (d n))) =
      (PMF.uniformOfFintype (ZMod (P.G₀.order (d n)))).bind fun t =>
        (ProbComp.eval (sampleNonzeroExp P.G₀ n (d n))).bind fun a =>
          afghL2PreKernel P d valid adversary bit n (a : ZMod (P.G₀.order (d n)))
            (t • ((a : ZMod (P.G₀.order (d n))) • P.G₀.generator (d n)))
            (t • P.G₀.generator (d n)) := by
  have : Fact (P.G₀.order (d n)).Prime := ⟨P.G₀.prime_order (d n)⟩
  rw [PMF.bind_comm]
  refine (PMF.bind_congr_on_support _ _ _ fun a ha => ?_).trans (PMF.bind_comm _ _ _)
  have hane : (a : ZMod (P.G₀.order (d n))) ≠ 0 := sampleNonzeroExp_ne_zero P.G₀ n (d n) ha
  rw [← bind_uniform_mul_left hane]
  refine PMF.bind_congr_on_support _ _ _ fun t _ => ?_
  have hpkB : ((a : ZMod (P.G₀.order (d n))) * t) • P.G₀.generator (d n) =
      t • ((a : ZMod (P.G₀.order (d n))) • P.G₀.generator (d n)) := by
    rw [mul_comm, mul_smul]
  have hrk : ((a : ZMod (P.G₀.order (d n)))⁻¹ *
      ((a : ZMod (P.G₀.order (d n))) * t)) • P.G₀.generator (d n) =
      t • P.G₀.generator (d n) := by
    rw [← mul_assoc, inv_mul_cancel₀ hane, one_mul]
  rw [hpkB, hrk]

private theorem advantage_afghL2Pre_to_mkPk_le (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (adversary : AdversaryOf (List Bool)) (bit : Bool) (n : ℕ) :
    Game.advantage
      (ProbComp.eval (gameOn valid (AFGH.afghLevel2PreKeyGen P d)
        (AFGH.afghLevel2PreEncryptEncoded P d) adversary bit n))
      ((ProbComp.eval (sampleNonzeroExp P.G₀ n (d n))).bind fun a =>
        (ProbComp.eval (P.G₀.sampleExp n (d n))).bind fun r =>
          afghL2EncGame P d (afghL2PreMkPk P) valid adversary bit n
            (a : ZMod (P.G₀.order (d n))) (r : ZMod (P.G₀.order (d n)))) ≤
      ((P.G₀.order (d n) : ℝ≥0)⁻¹ + 1 / 2 ^ n) + 1 / 2 ^ n := by
  let K := afghL2PreKernel P d valid adversary bit n
  let mid1 : Game :=
    (PMF.uniformOfFintype (ZMod (P.G₀.order (d n)))).bind fun bZ =>
      (ProbComp.eval (sampleNonzeroExp P.G₀ n (d n))).bind fun a =>
        K (a : ZMod (P.G₀.order (d n))) (bZ • P.G₀.generator (d n))
          (((a : ZMod (P.G₀.order (d n)))⁻¹ * bZ) • P.G₀.generator (d n))
  have h1 : Game.advantage
      (ProbComp.eval (gameOn valid (AFGH.afghLevel2PreKeyGen P d)
        (AFGH.afghLevel2PreEncryptEncoded P d) adversary bit n)) mid1 ≤
      (P.G₀.order (d n) : ℝ≥0)⁻¹ + 1 / 2 ^ n := by
    rw [eval_afghL2Pre_gameOn_eq]
    exact advantage_bind_sampleNonzeroExp_le P.G₀ n (d n) fun bZ =>
      (ProbComp.eval (sampleNonzeroExp P.G₀ n (d n))).bind fun a =>
        K (a : ZMod (P.G₀.order (d n))) (bZ • P.G₀.generator (d n))
          (((a : ZMod (P.G₀.order (d n)))⁻¹ * bZ) • P.G₀.generator (d n))
  have hend :
      ((ProbComp.eval (sampleNonzeroExp P.G₀ n (d n))).bind fun a =>
        (ProbComp.eval (P.G₀.sampleExp n (d n))).bind fun r =>
          afghL2EncGame P d (afghL2PreMkPk P) valid adversary bit n
            (a : ZMod (P.G₀.order (d n))) (r : ZMod (P.G₀.order (d n)))) =
      (ProbComp.eval (P.G₀.sampleExp n (d n))).bind fun rkRaw =>
        (ProbComp.eval (sampleNonzeroExp P.G₀ n (d n))).bind fun a =>
          K (a : ZMod (P.G₀.order (d n)))
            ((rkRaw : ZMod (P.G₀.order (d n))) •
              ((a : ZMod (P.G₀.order (d n))) • P.G₀.generator (d n)))
            ((rkRaw : ZMod (P.G₀.order (d n))) • P.G₀.generator (d n)) := by
    simp only [afghL2EncGame, afghL2PreMkPk, pmf_norm, P.G₀.smul_encode, ZMod.natCast_mod, K,
      afghL2PreKernel]
    exact pmf_bind_swap_third _ _ _ _
  have h2 :
      Game.advantage mid1 ((ProbComp.eval (sampleNonzeroExp P.G₀ n (d n))).bind fun a =>
        (ProbComp.eval (P.G₀.sampleExp n (d n))).bind fun r =>
          afghL2EncGame P d (afghL2PreMkPk P) valid adversary bit n
            (a : ZMod (P.G₀.order (d n))) (r : ZMod (P.G₀.order (d n)))) ≤ 1 / 2 ^ n := by
    rw [show mid1 = _ from rekey_afghL2Pre_mid_eq P d valid adversary bit n, hend,
      Game.advantage_comm]
    exact P.G₀.advantage_bind_sampleExp_le n (d n) fun t =>
      (ProbComp.eval (sampleNonzeroExp P.G₀ n (d n))).bind fun a =>
        K (a : ZMod (P.G₀.order (d n)))
          (t • ((a : ZMod (P.G₀.order (d n))) • P.G₀.generator (d n)))
          (t • P.G₀.generator (d n))
  exact (Game.advantage_triangle _ mid1 _).trans (add_le_add h1 h2)

/-- Step reducing encoded target-group IND-CPA security for `AFGH` level 2 to `InvDBDH`; holds
for any `PairingGroupFamily` `P` (without needing pairing symmetry). -/
theorem indcpaOn_afghEncrypt₂Encoded_of_invDBDH {P : PairingGroupFamily} {d : ℕ → P.G₀.Desc}
    (hInv : InvDBDH P (fun n => PMF.pure (d n)))
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    (hvalid : ComputableInPolyTime (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encBits) encBool)
    (hsound : ∀ n pk m₀ m₁, valid n pk m₀ m₁ = true →
      m₀ ∈ Set.range (P.GT.encode (d n)) ∧ m₁ ∈ Set.range (P.GT.encode (d n))) :
    INDCPAOn valid encBits (AFGH.afghKeyGen P d) (AFGH.afghEncrypt₂Encoded P d) := by
  have _ := hd
  intro adv hA
  have hB : Negligible fun n =>
      (1 / 2 ^ n + 1 / 2 ^ n) + ((P.G₀.order (d n) : ℝ≥0)⁻¹ + 1 / 2 ^ n) :=
    (negligible_one_div_two_pow.add negligible_one_div_two_pow).add
      (hInv.negligible_inv_order.add negligible_one_div_two_pow)
  have hR : Negligible fun n => 1 / 2 ^ n + ((P.G₀.order (d n) : ℝ≥0)⁻¹ + 1 / 2 ^ n) :=
    negligible_one_div_two_pow.add (hInv.negligible_inv_order.add negligible_one_div_two_pow)
  exact indcpaOn_of_symmetric_reduction adv
    (fun bit n => invDbdhRealGame P (fun k => PMF.pure (d k))
      (afghL2InvDBDHDistinguisherWith P (afghL2SingleMkPk P) valid adv bit) n)
    (fun bit n => invDbdhRandomGame P (fun k => PMF.pure (d k))
      (afghL2InvDBDHDistinguisherWith P (afghL2SingleMkPk P) valid adv bit) n)
    hB hR
    (fun bit n => by
      rw [eval_afghL2Single_gameOn_eq P d valid adv bit n]
      exact advantage_afghL2_mkPk_invDbdhReal_le P d (afghL2SingleMkPk P) valid adv bit n)
    (fun n => advantage_invDbdhRandomGame_afghL2_le P (afghL2SingleMkPk P) hsound adv n)
    (hInv _ (isPPT_afghL2InvDBDHDistinguisherWith P (bit := false)
      (isPPTOn_afghL2SingleMkPk P) hvalid hA))
    (hInv _ (isPPT_afghL2InvDBDHDistinguisherWith P (bit := true)
      (isPPTOn_afghL2SingleMkPk P) hvalid hA))

/-- Step lifting target-group `INDCPAOn` for `AFGH` level 2 over any polytime recognizer to
`InvDBDH`. -/
theorem indcpaOn_afghGroupEncrypt₂_of_invDBDH {P : PairingGroupFamily} {d : ℕ → P.G₀.Desc}
    (hInv : InvDBDH P (fun n => PMF.pure (d n)))
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    {isElem : P.G₀.Desc × List Bool → Bool}
    (hElem : ComputableInPolyTime isElem (encProd P.G₀.encDesc encBits) encBool)
    (hsoundElem : ∀ desc w, isElem (desc, w) = true → w ∈ Set.range (P.GT.encode desc)) :
    INDCPAOn (fun n _ m₀ m₁ => isElem (d n, m₀) && isElem (d n, m₁)) encBits
      (AFGH.afghKeyGen P d) (AFGH.afghEncrypt₂Encoded P d) :=
  indcpaOn_afghEncrypt₂Encoded_of_invDBDH hInv hd
    (computableInPolyTime_targetElemValid P hElem hd) fun n _ m₀ m₁ h => by
      simp only [Bool.and_eq_true] at h
      exact ⟨hsoundElem (d n) m₀ h.1, hsoundElem (d n) m₁ h.2⟩

/-- Step reducing single-bit IND-CPA security for `AFGH` level 2 to `InvDBDH`. -/
theorem indcpa_afghEncryptBit₂_of_invDBDH {P : PairingGroupFamily} {d : ℕ → P.G₀.Desc}
    (hInv : InvDBDH P (fun n => PMF.pure (d n)))
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    INDCPA (AFGH.afghKeyGen P d) (AFGH.afghEncryptBit₂ P d) :=
  indcpaBit_of_indcpaOn_encoded (F := P.GT.toFamily) hd fun _ hv hs =>
    indcpaOn_afghEncrypt₂Encoded_of_invDBDH hInv hd hv hs

/-- Step reducing multi-bit word IND-CPA security for `AFGH` level 2 (`afghWordEncrypt₂`) to
`InvDBDH`. -/
theorem wordINDCPA_afghWordEncrypt₂_of_invDBDH {P : PairingGroupFamily} {d : ℕ → P.G₀.Desc}
    (hInv : InvDBDH P (fun n => PMF.pure (d n)))
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    WordINDCPA (AFGH.afghKeyGen P d) (AFGH.afghWordEncrypt₂ P d) :=
  (indcpa_afghEncryptBit₂_of_invDBDH hInv hd).wordINDCPA_bitwiseEncrypt
    (BBS.isPPTOn_bbsKeyGen (F := P.G₀) hd) (AFGH.isPPTOn_afghEncryptBit₂ hd)

/-- Step reducing multi-challenge CPA-oracle word security for `AFGH` level 2
(`afghWordEncrypt₂`) to `InvDBDH`. -/
theorem wordINDCPAOracle_afghWordEncrypt₂_of_invDBDH {P : PairingGroupFamily} {d : ℕ → P.G₀.Desc}
    (hInv : InvDBDH P (fun n => PMF.pure (d n)))
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    WordINDCPAOracle (AFGH.afghKeyGen P d) (AFGH.afghWordEncrypt₂ P d) :=
  (wordINDCPA_afghWordEncrypt₂_of_invDBDH hInv hd).wordINDCPAOracle
    (AFGH.isPPTOn_afghWordEncrypt₂ hd)

/-- Multi-bit honest-delegatee level-2 PRE encryption for `AFGH`. -/
noncomputable abbrev afghLevel2PreWordEncrypt (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc) :
    ℕ → List Bool → List Bool → ProbComp (List Bool) :=
  bitwiseEncrypt (AFGH.afghLevel2PreEncryptBit P d)

/-- Step reducing encoded honest-delegatee level-2 PRE-CPA security for `AFGH` to `InvDBDH`:
holds even when the adversary sees `(pkA, pkB, rk_{A → B})`. -/
theorem indcpaOn_afghLevel2PreEncryptEncoded_of_invDBDH {P : PairingGroupFamily}
    {d : ℕ → P.G₀.Desc} (hInv : InvDBDH P (fun n => PMF.pure (d n)))
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    (hvalid : ComputableInPolyTime (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encBits) encBool)
    (hsound : ∀ n pk m₀ m₁, valid n pk m₀ m₁ = true →
      m₀ ∈ Set.range (P.GT.encode (d n)) ∧ m₁ ∈ Set.range (P.GT.encode (d n))) :
    INDCPAOn valid encBits (AFGH.afghLevel2PreKeyGen P d)
      (AFGH.afghLevel2PreEncryptEncoded P d) := by
  have _ := hd
  intro adv hA
  have hB : Negligible fun n =>
      (((P.G₀.order (d n) : ℝ≥0)⁻¹ + 1 / 2 ^ n) + 1 / 2 ^ n) +
        ((1 / 2 ^ n + 1 / 2 ^ n) + ((P.G₀.order (d n) : ℝ≥0)⁻¹ + 1 / 2 ^ n)) :=
    ((hInv.negligible_inv_order.add negligible_one_div_two_pow).add negligible_one_div_two_pow).add
      ((negligible_one_div_two_pow.add negligible_one_div_two_pow).add
        (hInv.negligible_inv_order.add negligible_one_div_two_pow))
  have hR : Negligible fun n => 1 / 2 ^ n + ((P.G₀.order (d n) : ℝ≥0)⁻¹ + 1 / 2 ^ n) :=
    negligible_one_div_two_pow.add (hInv.negligible_inv_order.add negligible_one_div_two_pow)
  exact indcpaOn_of_symmetric_reduction adv
    (fun bit n => invDbdhRealGame P (fun k => PMF.pure (d k))
      (afghL2InvDBDHDistinguisherWith P (afghL2PreMkPk P) valid adv bit) n)
    (fun bit n => invDbdhRandomGame P (fun k => PMF.pure (d k))
      (afghL2InvDBDHDistinguisherWith P (afghL2PreMkPk P) valid adv bit) n)
    hB hR
    (fun bit n => (Game.advantage_triangle _ _ _).trans (add_le_add
      (advantage_afghL2Pre_to_mkPk_le P d valid adv bit n)
      (advantage_afghL2_mkPk_invDbdhReal_le P d (afghL2PreMkPk P) valid adv bit n)))
    (fun n => advantage_invDbdhRandomGame_afghL2_le P (afghL2PreMkPk P) hsound adv n)
    (hInv _ (isPPT_afghL2InvDBDHDistinguisherWith P (bit := false)
      (isPPTOn_afghL2PreMkPk P) hvalid hA))
    (hInv _ (isPPT_afghL2InvDBDHDistinguisherWith P (bit := true)
      (isPPTOn_afghL2PreMkPk P) hvalid hA))

/-- Step lifting honest-delegatee level-2 PRE `INDCPAOn` for `AFGH` over any polytime
target-group recognizer to `InvDBDH`. -/
theorem indcpaOn_afghGroupLevel2PreEncrypt_of_invDBDH {P : PairingGroupFamily}
    {d : ℕ → P.G₀.Desc} (hInv : InvDBDH P (fun n => PMF.pure (d n)))
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    {isElem : P.G₀.Desc × List Bool → Bool}
    (hElem : ComputableInPolyTime isElem (encProd P.G₀.encDesc encBits) encBool)
    (hsoundElem : ∀ desc w, isElem (desc, w) = true → w ∈ Set.range (P.GT.encode desc)) :
    INDCPAOn (fun n _ m₀ m₁ => isElem (d n, m₀) && isElem (d n, m₁)) encBits
      (AFGH.afghLevel2PreKeyGen P d) (AFGH.afghLevel2PreEncryptEncoded P d) :=
  indcpaOn_afghLevel2PreEncryptEncoded_of_invDBDH hInv hd
    (computableInPolyTime_targetElemValid P hElem hd) fun n _ m₀ m₁ h => by
      simp only [Bool.and_eq_true] at h
      exact ⟨hsoundElem (d n) m₀ h.1, hsoundElem (d n) m₁ h.2⟩

/-- Step reducing single-bit honest-delegatee level-2 PRE-CPA security for `AFGH` to `InvDBDH`. -/
theorem indcpa_afghLevel2PreEncryptBit_of_invDBDH {P : PairingGroupFamily} {d : ℕ → P.G₀.Desc}
    (hInv : InvDBDH P (fun n => PMF.pure (d n)))
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    INDCPA (AFGH.afghLevel2PreKeyGen P d) (AFGH.afghLevel2PreEncryptBit P d) :=
  indcpaBit_of_indcpaOn_encoded (F := P.GT.toFamily) hd fun _ hv hs =>
    indcpaOn_afghLevel2PreEncryptEncoded_of_invDBDH hInv hd hv hs

/-- Step reducing multi-bit honest-delegatee level-2 PRE-CPA security for `AFGH` to
`InvDBDH`. -/
theorem wordINDCPA_afghLevel2PreWordEncrypt_of_invDBDH {P : PairingGroupFamily}
    {d : ℕ → P.G₀.Desc} (hInv : InvDBDH P (fun n => PMF.pure (d n)))
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    WordINDCPA (AFGH.afghLevel2PreKeyGen P d) (afghLevel2PreWordEncrypt P d) :=
  (indcpa_afghLevel2PreEncryptBit_of_invDBDH hInv hd).wordINDCPA_bitwiseEncrypt
    (AFGH.isPPTOn_afghLevel2PreKeyGen hd) (AFGH.isPPTOn_afghLevel2PreEncryptBit hd)

/-- Step reducing multi-challenge CPA-oracle honest-delegatee level-2 PRE-CPA security for
`AFGH` to `InvDBDH`. -/
theorem wordINDCPAOracle_afghLevel2PreWordEncrypt_of_invDBDH {P : PairingGroupFamily}
    {d : ℕ → P.G₀.Desc} (hInv : InvDBDH P (fun n => PMF.pure (d n)))
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    WordINDCPAOracle (AFGH.afghLevel2PreKeyGen P d) (afghLevel2PreWordEncrypt P d) :=
  (wordINDCPA_afghLevel2PreWordEncrypt_of_invDBDH hInv hd).wordINDCPAOracle
    (isPPTOn_bitwiseEncrypt (AFGH.isPPTOn_afghLevel2PreEncryptBit hd))

end AFGHLevel2

end Cslib.Crypto.ProxyReEncryption
