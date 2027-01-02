/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedRingCT.BalanceDefs
import CslibFrontier.Crypto.Models.AIROM.SaltedRingCT.BalanceExtract
import CslibFrontier.Crypto.Models.AIROM.SaltedRingCT.BalanceMemo
import CslibFrontier.Crypto.Models.AIROM.SaltedRingCT.BalanceSlice
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Concrete `BF-ROM` Balance and Ring-Spend Unforgeability Reductions for Salted RingCT

Averages the fixed-slice forking bounds (`BalanceSlice.lean`) over salts, challenges, off-slice
tables, hash-to-point slices, and adversary coins via Jensen's inequality (`sq_tsum_le_tsum_sq`)
to obtain the concrete `(P, T)`-`BF-ROM` balance-inflation and key-only ring-spend bounds reducing
to `ringCTBalanceDlogGame` and `ringCTSpendDlogGame`.

## Main results

* `Cslib.Crypto.AIROM.SaltedRingCT.bfrom_ringCTBalance_le`: concrete `(P, T)`-`BF-ROM`
  balance-inflation bound reducing to `ringCTBalanceDlogGame`.
* `Cslib.Crypto.AIROM.SaltedRingCT.bfrom_ringCTSpend_le`: concrete `(P, T)`-`BF-ROM`
  ring-spend key-only bound reducing to `ringCTSpendDlogGame`.
-/

namespace Cslib.Crypto.AIROM.SaltedRingCT

open Cslib.Probability Cslib.ProbOracleComp
open scoped ENNReal

section ForkReduction

variable {q n k : ℕ} {Salt G M : Type} [AddCommGroup G] [Module (ZMod q) G]

private noncomputable def ringCTForkRun [Fact q.Prime] [DecidableEq Salt]
    [DecidableEq G] [DecidableEq M] [NeZero n] {t : ℕ} {β : Type}
    (g h : G) (e : G ≃ ZMod q)
    (extractTx : β → RingCTTx G M q n k × RingCTSig Salt G q n) (sideCond : β → Bool)
    (i₀ : Fin n) (k₀ : Fin (t + 1)) (a : Salt)
    (H0 : RingCTDomain Salt G M q n k → G) (hp : G → G)
    (prog : OracleComp (fun _ : RingCTDomain Salt G M q n k => G) β) :=
  Probability.Forking.fork (PMF.pure ())
    (fun _ => OracleComp.forkingAlgorithm (0 : ZMod q) (t + 1)
      (fun _ => ringCTForkProg g h e extractTx sideCond i₀ k₀.val a H0 hp prog) ())

private theorem jensen_sqrt_pmf {α : Type} (m : ℕ) (ν : PMF α)
    (f : α → ℝ) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    ∑' x, (ν x).toReal * √((m : ℝ) * f x) ≤ √((m : ℝ) * ∑' x, (ν x).toReal * f x) := by
  have hsq := Probability.PMF.sq_tsum_le_tsum_sq ν
    (fun x => Real.sqrt_nonneg (f x)) (fun x => Real.sqrt_le_one.mpr (hf1 x))
  have hts2 : ∑' x, (ν x).toReal * (√(f x)) ^ 2 = ∑' x, (ν x).toReal * f x :=
    tsum_congr fun x => by rw [Real.sq_sqrt (hf0 x)]
  rw [hts2] at hsq
  have h1 : ∑' x, (ν x).toReal * √((m : ℝ) * f x) = √(m : ℝ) * ∑' x, (ν x).toReal * √(f x) := by
    rw [← tsum_mul_left]
    exact tsum_congr fun x => by
      rw [Real.sqrt_mul (Nat.cast_nonneg m)]
      ring
  rw [h1, Real.sqrt_mul (Nat.cast_nonneg m)]
  exact mul_le_mul_of_nonneg_left
    (le_of_sq_le_sq
      (by rwa [Real.sq_sqrt (tsum_nonneg fun x => mul_nonneg ENNReal.toReal_nonneg (hf0 x))])
      (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _)

private theorem table_bind_interpret_bind {Query : Type} {spec : Query → Type}
    [∀ q, Fintype (spec q)] {τ α β : Type} (μ : PMF τ)
    (table : τ → (q : Query) → spec q) (prog : ProbOracleComp spec α)
    (cont : τ → α → PMF β) :
    (μ.bind fun t =>
      (OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle
        (fun q => PMF.pure (table t q))) prog).bind (cont t)) =
    (coinLaw prog).bind fun ω =>
      μ.bind fun t =>
        (OracleComp.interpret (fun q => PMF.pure (table t q)) (fixCoins prog ω)).bind (cont t) := by
  have hstep (t : τ) :
      (OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle
        (fun q => PMF.pure (table t q))) prog).bind (cont t) =
      (coinLaw prog).bind fun ω =>
        (OracleComp.interpret (fun q => PMF.pure (table t q)) (fixCoins prog ω)).bind (cont t) := by
    rw [← bind_interpret_fixCoins prog (table t), PMF.bind_bind]
  simp_rw [hstep]
  exact PMF.bind_comm μ (coinLaw prog) _

private theorem bind_toReal_le_const {α : Type} (ν : PMF α) (f : α → PMF Bool) {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ x, (f x true).toReal ≤ c) :
    ((ν.bind f) true).toReal ≤ c := by
  rw [← ENNReal.toReal_ofReal hc]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (Probability.PMF.bind_apply_le_on_support ν fun x _ => by
      rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal (h x))

private theorem bind_toReal_le_affine_enn {α : Type} (ν : PMF α) (f : α → PMF Bool)
    (g : α → ℝ≥0∞) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hg : ∀ x, g x ≤ 1)
    (h : ∀ x, (f x true).toReal ≤ a + b * (g x).toReal) :
    ((ν.bind f) true).toReal ≤ a + b * ∑' x, (ν x).toReal * (g x).toReal := by
  have hle : (ν.bind f) true ≤ ENNReal.ofReal a + ENNReal.ofReal b * ∑' x, ν x * g x := by
    rw [PMF.bind_apply, ← ENNReal.tsum_mul_left,
      ← show ∑' x, ν x * ENNReal.ofReal a = ENNReal.ofReal a by
        rw [ENNReal.tsum_mul_right, ν.tsum_coe, one_mul], ← tsum_add]
    refine tsum_le_tsum fun x => ?_
    rw [← mul_left_comm, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    have hgf : g x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hg x)
    rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top (f x) true),
      ← ENNReal.ofReal_toReal hgf, ← ENNReal.ofReal_mul hb,
      ← ENNReal.ofReal_add ha (mul_nonneg hb ENNReal.toReal_nonneg)]
    exact ENNReal.ofReal_le_ofReal (h x)
  have hsum_fin : ∑' x, ν x * g x ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top
      ((tsum_le_tsum fun x => by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (hg x) zero_le).trans_eq ν.tsum_coe)
  have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hsum_fin⟩) hle
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hsum_fin),
    ENNReal.toReal_ofReal ha, ENNReal.toReal_mul, ENNReal.toReal_ofReal hb] at hr
  refine hr.trans_eq (congrArg (fun s => a + b * s) ?_)
  rw [ENNReal.tsum_toReal_eq fun x =>
    ENNReal.mul_ne_top (PMF.apply_ne_top ν x) (ne_top_of_le_ne_top ENNReal.one_ne_top (hg x))]
  exact tsum_congr fun x => ENNReal.toReal_mul

private theorem bind_if_pure_eq_map {α : Type} (ν : PMF α) (p q : α → Bool) :
    (ν.bind fun x => if p x = true then PMF.pure (q x) else PMF.pure false) =
      ν.map fun x => decide (p x = true ∧ q x = true) := by
  rw [← PMF.bind_pure_comp]
  refine congrArg (PMF.bind ν) (funext fun x => ?_)
  change (if p x = true then PMF.pure (q x) else PMF.pure false) =
    PMF.pure (decide (p x = true ∧ q x = true))
  cases hp : p x <;> cases hq : q x <;> simp

private theorem bind_toReal_le_affine_sqrt {α : Type} (m : ℕ) (ν : PMF α)
    (f g : α → PMF Bool) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ x, (f x true).toReal ≤ a + b * √((m : ℝ) * (g x true).toReal)) :
    ((ν.bind f) true).toReal ≤ a + b * √((m : ℝ) * ((ν.bind g) true).toReal) := by
  have h1 := bind_toReal_le_affine_enn ν f (fun x => ENNReal.ofReal (√(g x true).toReal))
    ha (mul_nonneg hb (Real.sqrt_nonneg _))
    (fun x => ENNReal.ofReal_le_one.mpr (Real.sqrt_le_one.mpr
      (Probability.PMF.toReal_apply_le_one (g x) true)))
    (fun x => by
      have hx := h x
      rw [Real.sqrt_mul (Nat.cast_nonneg m), ← mul_assoc] at hx
      rwa [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)])
  have hj := jensen_sqrt_pmf m ν (fun x => (g x true).toReal)
    (fun _ => ENNReal.toReal_nonneg) (fun x => Probability.PMF.toReal_apply_le_one (g x) true)
  have hbind : ((ν.bind g) true).toReal = ∑' x, (ν x).toReal * (g x true).toReal := by
    rw [PMF.bind_apply, ENNReal.tsum_toReal_eq fun x =>
      ENNReal.mul_ne_top (PMF.apply_ne_top ν x) (PMF.apply_ne_top (g x) true)]
    exact tsum_congr fun x => ENNReal.toReal_mul
  rw [← hbind] at hj
  have hpull : b * √(m : ℝ) * ∑' x, (ν x).toReal * (ENNReal.ofReal (√(g x true).toReal)).toReal =
      b * ∑' x, (ν x).toReal * √((m : ℝ) * (g x true).toReal) := by
    rw [mul_assoc, ← tsum_mul_left]
    refine congrArg (b * ·) (tsum_congr fun x => ?_)
    rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Real.sqrt_mul (Nat.cast_nonneg m)]
    ring
  exact h1.trans (by
    rw [hpull]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hj hb))

private theorem bfrom_ringCT_generic_zero [Fact q.Prime]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype G] [Nonempty G] [DecidableEq G]
    [Fintype M] [DecidableEq M] [NeZero n] {P : ℕ} {β γ : Type}
    (g : G) (hFn : γ → G) (e : G ≃ ZMod q)
    (μ : PMF γ) (extractTx : β → RingCTTx G M q n k × RingCTSig Salt G q n)
    (sideCond : γ → β → Bool)
    (hpk : ∀ c o, sideCond c o = true → ∀ i, ((extractTx o).1.ring i).pk ≠ 0)
    (O : BitFixingOracle (RingCTDomain Salt G M q n k) G P)
    (B : Salt → γ → ProbOracleComp (fun _ : RingCTDomain Salt G M q n k => G) β)
    (hB : ∀ a c, (B a c).IsQueryBounded 0) :
    (((PMF.uniformOfFintype Salt).bind fun a =>
      μ.bind fun c =>
      O.toPMF.bind fun H =>
      (OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle (fun d => PMF.pure (H d)))
        (B a c)).bind fun o =>
        if sideCond c o then
          PMF.pure (mlsagVerify g (hFn c) (hashToPoint H) (hashToChal e H) a
            (extractTx o).1 (extractTx o).2)
        else PMF.pure false) true).toReal ≤
    (P : ℝ) / (Fintype.card Salt : ℝ) + ((n * n : ℕ) : ℝ) / (q : ℝ) := by
  let badSalts : Finset Salt := O.fixed.image Prod.fst
  have hbad_card : badSalts.card ≤ P := Finset.card_image_le.trans O.card_le
  rw [PMF.bind_apply_toReal, Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div]
  calc (∑ a : Salt, _) / (Fintype.card Salt : ℝ)
      ≤ (∑ a : Salt, ((if a ∈ badSalts then (1 : ℝ) else 0) +
          ((n * n : ℕ) : ℝ) / (q : ℝ))) / (Fintype.card Salt : ℝ) := by
        refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => ?_) (Nat.cast_nonneg _)
        by_cases ha : a ∈ badSalts
        · simp only [ha, ↓reduceIte]
          exact (Probability.PMF.toReal_apply_le_one _ true).trans
            (le_add_of_nonneg_right (by positivity))
        · simp only [ha, ↓reduceIte, zero_add]
          refine bind_toReal_le_const μ _ (by positivity) fun c => ?_
          rw [Internal.bitFixing_bind_good_salt e O ha]
          refine bind_toReal_le_const O.toPMF _ (by positivity) fun H0 => ?_
          refine bind_toReal_le_const _ _ (by positivity) fun hp => ?_
          rw [table_bind_interpret_bind]
          refine bind_toReal_le_const _ _ (by positivity) fun ω => ?_
          simp_rw [bind_if_pure_eq_map]
          exact Internal.bfrom_ringCT_slice_zero g (hFn c) e extractTx (sideCond c) (hpk c)
            a H0 hp (fixCoins (B a c) ω) (isQueryBounded_fixCoins (hB a c) ω)
    _ = ((badSalts.card : ℕ) : ℝ) / (Fintype.card Salt : ℝ) + ((n * n : ℕ) : ℝ) / (q : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, add_div,
          mul_div_cancel_left₀ _ (by exact_mod_cast Fintype.card_ne_zero)]
        simp
    _ ≤ (P : ℝ) / (Fintype.card Salt : ℝ) + ((n * n : ℕ) : ℝ) / (q : ℝ) :=
        add_le_add (div_le_div_of_nonneg_right (by exact_mod_cast hbad_card) (Nat.cast_nonneg _))
          le_rfl

private theorem pmf_map_isSome_le {α : Type} (μ : PMF (Option α)) (p : Option α → Bool)
    (hp : ∀ x ∈ μ.support, x.isSome = true → p x = true) :
    (μ.map Option.isSome) true ≤ (μ.map p) true := by
  simp only [PMF.map_apply]
  refine tsum_le_tsum fun x => ?_
  by_cases hx : x ∈ μ.support
  · by_cases hs : x.isSome = true
    · simp [hs, hp x hx hs]
    · simp [hs]
  · have h0 : μ x = 0 := not_not.mp fun hnz => hx ((PMF.mem_support_iff _ _).mpr hnz)
    simp [h0]

private theorem jensen_sqrt_uniform_avoid {α : Type} [Fintype α] [Nonempty α] [DecidableEq α]
    (m : ℕ) (bad : Finset α) (d : α → Game) :
    (Fintype.card α : ℝ)⁻¹ * ∑ a : α, (if a ∉ bad then √((m : ℝ) * (d a true).toReal) else 0) ≤
      √((m : ℝ) * (((PMF.uniformOfFintype α).bind d) true).toReal) := by
  have h1 := jensen_sqrt_pmf m (PMF.uniformOfFintype α) (fun a => (d a true).toReal)
    (fun _ => ENNReal.toReal_nonneg) (fun a => Probability.PMF.toReal_apply_le_one (d a) true)
  rw [show (((PMF.uniformOfFintype α).bind d) true).toReal =
      ∑' a, (PMF.uniformOfFintype α a).toReal * (d a true).toReal by
    rw [PMF.bind_apply_toReal]
    exact (tsum_fintype _).symm] at *
  refine le_trans ?_ h1
  rw [tsum_fintype, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  by_cases ha : a ∉ bad
  · rw [ite_eq_left ha]
  · rw [ite_eq_right ha]
    positivity

private theorem avg_avoid_sqrt_le {α : Type} [Fintype α] [Nonempty α]
    {P m : ℕ} (bad : Finset α) (hbad : bad.card ≤ P) (c coeff : ℝ) (hc : 0 ≤ c)
    (hcoeff : 0 ≤ coeff) (f : α → ℝ) (hf_le : ∀ a, f a ≤ 1) (d : α → Game)
    (hbase : ∀ a ∉ bad, f a ≤ c + coeff * √((m : ℝ) * (d a true).toReal)) :
    (∑ a : α, f a) / (Fintype.card α : ℝ) ≤
      (P : ℝ) / (Fintype.card α : ℝ) + c +
        coeff * √((m : ℝ) * (((PMF.uniformOfFintype α).bind d) true).toReal) := by
  classical
  have hjensen := jensen_sqrt_uniform_avoid m bad d
  calc (∑ a : α, f a) / (Fintype.card α : ℝ)
      ≤ (∑ a : α, ((if a ∈ bad then (1 : ℝ) else 0) + c +
          coeff * (if a ∉ bad then √((m : ℝ) * (d a true).toReal) else 0))) /
          (Fintype.card α : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => by
          by_cases ha : a ∈ bad
          · simp only [ha, ↓reduceIte, not_true_eq_false, mul_zero, add_zero]
            exact (hf_le a).trans (le_add_of_nonneg_right hc)
          · simp only [ha, ↓reduceIte, not_false_eq_true, zero_add]
            exact hbase a ha) (Nat.cast_nonneg _)
    _ = ((bad.card : ℕ) : ℝ) / (Fintype.card α : ℝ) + c +
          coeff * ((Fintype.card α : ℝ)⁻¹ * ∑ a : α,
            if a ∉ bad then √((m : ℝ) * (d a true).toReal) else 0) := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ← Finset.mul_sum, Finset.sum_ite, mul_zero, add_zero, Finset.filter_mem_eq_inter,
          Finset.univ_inter]
        have hcn : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
        field_simp
    _ ≤ _ := by
        have hs1 := div_le_div_of_nonneg_right
          (show ((bad.card : ℕ) : ℝ) ≤ (P : ℝ) by exact_mod_cast hbad)
          (Nat.cast_nonneg (Fintype.card α))
        linarith [mul_le_mul_of_nonneg_left hjensen hcoeff]

private theorem bfrom_ringCT_generic_succ [Fact q.Prime]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype G] [Nonempty G] [DecidableEq G]
    [Fintype M] [DecidableEq M] [NeZero n] {P t : ℕ} {β γ : Type}
    (g : G) (hFn : γ → G) (e : G ≃ ZMod q)
    (μ : PMF γ) (extractTx : β → RingCTTx G M q n k × RingCTSig Salt G q n)
    (sideCond : γ → β → Bool)
    (hpk : ∀ c o, sideCond c o = true → ∀ i, ((extractTx o).1.ring i).pk ≠ 0)
    (O : BitFixingOracle (RingCTDomain Salt G M q n k) G P)
    (B : Salt → γ → ProbOracleComp (fun _ : RingCTDomain Salt G M q n k => G) β)
    (hB : ∀ a c, (B a c).IsQueryBounded (t + 1))
    (dlogPred : ∀ (a : Salt) (c : γ), (RingCTDomain Salt G M q n k → G) → (G → G) →
      Coins (B a c) → Fin n → Fin (t + 1) →
      Option (Fin (t + 1) × ((Option ℕ × (β × List (RingCTChalInput G M q n k × ZMod q))) ×
          List (RingCTChalInput G M q n k)) ×
        ((Option ℕ × (β × List (RingCTChalInput G M q n k × ZMod q))) ×
          List (RingCTChalInput G M q n k))) → Bool)
    (hdlog : ∀ a c H0 hp ω i₀ k₀ res,
      res ∈ (ringCTForkRun g (hFn c) e extractTx (sideCond c) i₀ k₀ a H0 hp
        (fixCoins (B a c) ω)).support →
      res.isSome = true → dlogPred a c H0 hp ω i₀ k₀ res = true) :
    (((PMF.uniformOfFintype Salt).bind fun a =>
      μ.bind fun c =>
      O.toPMF.bind fun H =>
      (OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle (fun d => PMF.pure (H d)))
        (B a c)).bind fun o =>
        if sideCond c o then
          PMF.pure (mlsagVerify g (hFn c) (hashToPoint H) (hashToChal e H) a
            (extractTx o).1 (extractTx o).2)
        else PMF.pure false) true).toReal ≤
    (P : ℝ) / (Fintype.card Salt : ℝ) + ((n * (t + 1 + n) : ℕ) : ℝ) / (q : ℝ) +
      ((n * (t + 1) : ℕ) : ℝ) * (((t + 1 : ℕ) : ℝ) / (q : ℝ) +
        √(((t + 1 : ℕ) : ℝ) * (Game.succProbability
          ((PMF.uniformOfFintype Salt).bind fun a =>
            μ.bind fun c =>
            O.toPMF.bind fun H0 =>
            (PMF.uniformOfFintype (G → G)).bind fun hp =>
            (coinLaw (B a c)).bind fun ω =>
            (PMF.uniformOfFintype (Fin n × Fin (t + 1))).bind fun ⟨i₀, k₀⟩ =>
            (ringCTForkRun g (hFn c) e extractTx (sideCond c) i₀ k₀ a H0 hp
              (fixCoins (B a c) ω)).map (dlogPred a c H0 hp ω i₀ k₀)) : ℝ))) := by
  let dlogSalt (a : Salt) : Game :=
    μ.bind fun c => O.toPMF.bind fun H0 => (PMF.uniformOfFintype (G → G)).bind fun hp =>
      (coinLaw (B a c)).bind fun ω => (PMF.uniformOfFintype (Fin n × Fin (t + 1))).bind
        fun ⟨i₀, k₀⟩ => (ringCTForkRun g (hFn c) e extractTx (sideCond c) i₀ k₀ a H0 hp
          (fixCoins (B a c) ω)).map (dlogPred a c H0 hp ω i₀ k₀)
  let badSalts : Finset Salt := O.fixed.image Prod.fst
  have hbad_card : badSalts.card ≤ P := Finset.card_image_le.trans O.card_le
  let constPart : ℝ := ((n * (t + 1 + n) : ℕ) : ℝ) / (q : ℝ) +
    ((n * (t + 1) : ℕ) : ℝ) * (((t + 1 : ℕ) : ℝ) / (q : ℝ))
  have hcp : 0 ≤ constPart := by positivity
  have hbase (a : Salt) (ha : a ∉ badSalts) :
      ((μ.bind fun c => O.toPMF.bind fun H =>
        (OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle (fun d => PMF.pure (H d)))
          (B a c)).bind fun o =>
          if sideCond c o then PMF.pure (mlsagVerify g (hFn c) (hashToPoint H) (hashToChal e H) a
            (extractTx o).1 (extractTx o).2) else PMF.pure false) true).toReal ≤
      constPart + ((n * (t + 1) : ℕ) : ℝ) * √(((t + 1 : ℕ) : ℝ) * (dlogSalt a true).toReal) := by
    refine bind_toReal_le_affine_sqrt (t + 1) μ _ _ hcp (Nat.cast_nonneg _) fun c => ?_
    rw [Internal.bitFixing_bind_good_salt e O ha]
    refine bind_toReal_le_affine_sqrt (t + 1) O.toPMF _ _ hcp (Nat.cast_nonneg _) fun H0 => ?_
    refine bind_toReal_le_affine_sqrt (t + 1) _ _ _ hcp (Nat.cast_nonneg _) fun hp => ?_
    rw [table_bind_interpret_bind]
    refine bind_toReal_le_affine_sqrt (t + 1) _ _ _ hcp (Nat.cast_nonneg _) fun ω => ?_
    simp_rw [bind_if_pure_eq_map]
    have hfrk : (((PMF.uniformOfFintype (Fin n × Fin (t + 1))).bind fun ⟨i₀, k₀⟩ =>
        (ringCTForkRun g (hFn c) e extractTx (sideCond c) i₀ k₀ a H0 hp
          (fixCoins (B a c) ω)).map Option.isSome) true).toReal ≤
        (((PMF.uniformOfFintype (Fin n × Fin (t + 1))).bind fun ⟨i₀, k₀⟩ =>
          (ringCTForkRun g (hFn c) e extractTx (sideCond c) i₀ k₀ a H0 hp
            (fixCoins (B a c) ω)).map (dlogPred a c H0 hp ω i₀ k₀)) true).toReal :=
      ENNReal.toReal_mono (PMF.apply_ne_top _ _) (by
        simp only [PMF.bind_apply]
        exact tsum_le_tsum fun ⟨i₀, k₀⟩ => mul_le_mul_of_nonneg_left
          (pmf_map_isSome_le _ _ (hdlog a c H0 hp ω i₀ k₀)) zero_le)
    have hslice := Internal.bfrom_ringCT_slice_succ g (hFn c) e extractTx (sideCond c) (hpk c)
      a H0 hp (fixCoins (B a c) ω) (isQueryBounded_fixCoins (hB a c) ω)
    have hsq := Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left hfrk (Nat.cast_nonneg (t + 1)))
    have hstep := hslice.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hsq) (Nat.cast_nonneg _)))
    dsimp only [constPart]
    linarith
  rw [PMF.bind_apply_toReal, Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div]
  have hres := avg_avoid_sqrt_le badSalts hbad_card constPart ((n * (t + 1) : ℕ) : ℝ) hcp
    (Nat.cast_nonneg _) _ (fun _ => Probability.PMF.toReal_apply_le_one _ true) dlogSalt hbase
  dsimp only [constPart] at hres
  rw [Game.coe_succProbability]
  linarith

private theorem bfrom_ringCT_lhs_eq [Fact q.Prime]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype G] [Nonempty G] [DecidableEq G]
    [Fintype M] [DecidableEq M] [NeZero n] {P : ℕ} {β γ : Type} [Fintype γ] [Nonempty γ]
    (g : G) (hFn : γ → G) (e : G ≃ ZMod q)
    (extractTx : β → RingCTTx G M q n k × RingCTSig Salt G q n)
    (sideCond : γ → β → Bool)
    (O : BitFixingOracle (RingCTDomain Salt G M q n k) G P)
    (B : Salt → γ → ProbOracleComp (fun _ : RingCTDomain Salt G M q n k => G) β) :
    bfromGame O (fun B' => do
      let a ← ProbOracleComp.sample ($ᵗ Salt)
      let c ← ProbOracleComp.sample ($ᵗ γ)
      let o ← B' (a, c)
      if sideCond c o then mlsagVerifyProg g (hFn c) e a (extractTx o).1 (extractTx o).2
      else pure false) (fun p => B p.1 p.2) =
    (PMF.uniformOfFintype Salt).bind fun a =>
    (PMF.uniformOfFintype γ).bind fun c =>
    O.toPMF.bind fun H =>
    (OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle (fun d => PMF.pure (H d)))
      (B a c)).bind fun o =>
      if sideCond c o then
        PMF.pure (mlsagVerify g (hFn c) (hashToPoint H) (hashToChal e H) a
          (extractTx o).1 (extractTx o).2)
      else PMF.pure false := by
  simp only [bfromGame_eq, evalAgainstOracle, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
    ProbComp.eval_bind, ProbComp.eval_uniform]
  rw [PMF.bind_comm O.toPMF]
  refine congrArg (PMF.bind _) (funext fun a => ?_)
  rw [PMF.bind_comm O.toPMF]
  refine congrArg (PMF.bind _) (funext fun c => congrArg (PMF.bind _) (funext fun H => ?_))
  rw [ProbOracleComp.eval_run]
  refine congrArg (PMF.bind _) (funext fun o => ?_)
  by_cases hs : sideCond c o = true
  · simp [hs, run_mlsagVerifyProg, ProbComp.eval_pure]
  · simp [hs, ProbComp.eval_pure]

/-! ### Public `BF-ROM` Unforgeability Theorems -/

/-- Concrete `(P, T)`-`BF-ROM` balance-inflation unforgeability bound reducing to
`ringCTBalanceDlogGame`. Valid at all boundaries `P = 0`, `T = 0`, `n = 1`, and `|Salt| = 1`. -/
public theorem bfrom_ringCTBalance_le [Fact q.Prime]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype G] [Nonempty G] [DecidableEq G]
    [Fintype M] [DecidableEq M] [NeZero n] {P T : ℕ}
    (g : G) (hg : g ≠ 0) (e : G ≃ ZMod q)
    (O : BitFixingOracle (RingCTDomain Salt G M q n k) G P)
    (B : RingCTBalanceOnline Salt G M q n k) (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (ringCTBalanceExp g e) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + ((n * (T + n) : ℕ) : ℝ) / (q : ℝ) +
        ((n * T : ℕ) : ℝ) * ((T : ℝ) / (q : ℝ) +
          √((T : ℝ) * (Game.succProbability (ringCTBalanceDlogGame g e T O B) : ℝ))) := by
  have hlhs_eq := bfrom_ringCT_lhs_eq (γ := (ZMod q)ˣ) g (fun α => (α : ZMod q) • g) e
    (fun o => (o.tx, o.sig)) (fun α o => ringCTBalanceSideCond g ((α : ZMod q) • g) o) O
    (fun a α => B (a, (α : ZMod q) • g))
  rw [Game.coe_succProbability, show bfromGame O (ringCTBalanceExp g e) B = _ from hlhs_eq]
  have hpk : ∀ (α : (ZMod q)ˣ) (o : RingCTBalanceOutput G M q n k Salt),
      ringCTBalanceSideCond g ((α : ZMod q) • g) o = true → ∀ i, (o.tx.ring i).pk ≠ 0 :=
    fun _ _ ho i => by
      simp only [ringCTBalanceSideCond, decide_eq_true_eq] at ho
      exact ho.1 i
  cases T with
  | zero =>
    simpa only [Nat.mul_zero, Nat.cast_zero, zero_mul, add_zero, zero_add] using
      bfrom_ringCT_generic_zero g (fun α : (ZMod q)ˣ => (α : ZMod q) • g) e
        (PMF.uniformOfFintype (ZMod q)ˣ) (fun o => (o.tx, o.sig))
        (fun α o => ringCTBalanceSideCond g ((α : ZMod q) • g) o) hpk
        O (fun a α => B (a, (α : ZMod q) • g)) (fun a α => hB (a, (α : ZMod q) • g))
  | succ t =>
    exact bfrom_ringCT_generic_succ g (fun α : (ZMod q)ˣ => (α : ZMod q) • g) e
      (PMF.uniformOfFintype (ZMod q)ˣ) (fun o => (o.tx, o.sig))
      (fun α o => ringCTBalanceSideCond g ((α : ZMod q) • g) o) hpk
      O (fun a α => B (a, (α : ZMod q) • g)) (fun a α => hB (a, (α : ZMod q) • g))
      (fun a α _ hp _ i₀ _ res =>
        match res with
        | none => false
        | some (_, r1, r2) =>
          let ((_, o1, tbl1), _) := r1
          let ((_, o2, tbl2), _) := r2
          let h' := (α : ZMod q) • g
          let c1 := mlsagWalk g h' (fun p => hp p.2) (fun p => tblToHc tbl1 p.2)
            a o1.tx o1.sig.keyImage o1.sig.sKey o1.sig.sBal 0 o1.sig.c0 (i₀ + 1).val
          let c2 := mlsagWalk g h' (fun p => hp p.2) (fun p => tblToHc tbl2 p.2)
            a o2.tx o2.sig.keyImage o2.sig.sKey o2.sig.sBal 0 o2.sig.c0 (i₀ + 1).val
          let z := mlsagExtractScalar (o1.sig.sBal (i₀ + 1)) (o2.sig.sBal (i₀ + 1)) c1 c2
          let α' := extractBalanceDlog (o1.openIn (i₀ + 1)).1 (∑ j, (o1.openOut j).1)
            o1.tx.fee (o1.openIn (i₀ + 1)).2 (∑ j, (o1.openOut j).2) z
          decide (α' • g = h'))
      (fun a α H0 hp ω i₀ k₀ res hres hsome => by
        cases res with
        | none => simp at hsome
        | some p =>
          obtain ⟨_, ⟨⟨_, o1, tbl1⟩, _⟩, ⟨⟨_, o2, tbl2⟩, _⟩⟩ := p
          obtain ⟨hs1, _, _, hcne, _, hBal⟩ := Internal.extract_step_of_fork g ((α : ZMod q) • g) e
            (fun o => (o.tx, o.sig)) (ringCTBalanceSideCond g ((α : ZMod q) • g))
            i₀ k₀.val a H0 hp (fixCoins (B (a, (α : ZMod q) • g)) ω) hres
          simp only [ringCTBalanceSideCond, decide_eq_true_eq] at hs1
          obtain ⟨_, hOpenIn, hOpenOut, hBalNe⟩ := hs1
          exact decide_eq_true (mlsagExtract_balance_dlog hg rfl o1.tx (i₀ + 1) hcne hBal
            (o1.openIn (i₀ + 1)).1 (o1.openIn (i₀ + 1)).2
            (fun j => (o1.openOut j).1) (fun j => (o1.openOut j).2)
            (hOpenIn (i₀ + 1)) hOpenOut (hBalNe (i₀ + 1))))

private theorem uniform_units_smul_rerand [Fact q.Prime] (g : G) :
    let μ := (PMF.uniformOfFintype (ZMod q)ˣ).bind fun α =>
      (PMF.uniformOfFintype (Fin n → (ZMod q)ˣ)).map fun r => (α, r)
    (μ.map fun p => fun i : Fin n => (p.2 i : ZMod q) • ((p.1 : ZMod q) • g)) =
      (PMF.uniformOfFintype (Fin n → (ZMod q)ˣ)).map
        fun x => fun i : Fin n => (x i : ZMod q) • g := by
  intro μ
  simp only [μ, PMF.map_bind, PMF.map_comp, Function.comp_def, ← mul_smul]
  have hfix (α : (ZMod q)ˣ) :
      ((PMF.uniformOfFintype (Fin n → (ZMod q)ˣ)).map fun r i => (r i * α : (ZMod q)ˣ)) =
      PMF.uniformOfFintype (Fin n → (ZMod q)ˣ) :=
    Probability.PMF.uniformOfFintype_map_equiv (Equiv.piCongrRight fun _ => Equiv.mulRight α)
  have hstep : ((PMF.uniformOfFintype (ZMod q)ˣ).bind fun α =>
      (PMF.uniformOfFintype (Fin n → (ZMod q)ˣ)).map fun r i =>
        ((r i * α : (ZMod q)ˣ) : ZMod q) • g) =
      (PMF.uniformOfFintype (ZMod q)ˣ).bind fun α =>
        ((PMF.uniformOfFintype (Fin n → (ZMod q)ˣ)).map fun r i => (r i * α : (ZMod q)ˣ)).map
          fun x i => (x i : ZMod q) • g := by
    congr 1 with α
    simp [PMF.map_comp, Function.comp_def]
  simpa [hfix, PMF.bind_const] using hstep

private def spendDlogPred [DecidableEq G] [DecidableEq M] [NeZero n]
    (g h : G) (a : Salt) (p : (ZMod q)ˣ × (Fin n → (ZMod q)ˣ)) (hp : G → G) (i₀ : Fin n)
    {t : ℕ}
    (res : Option (Fin (t + 1) ×
      ((Option ℕ × (RingCTSpendOutput Salt G M q n k ×
          List (RingCTChalInput G M q n k × ZMod q))) × List (RingCTChalInput G M q n k)) ×
      ((Option ℕ × (RingCTSpendOutput Salt G M q n k ×
          List (RingCTChalInput G M q n k × ZMod q))) × List (RingCTChalInput G M q n k)))) :
    Bool :=
  match res with
  | none => false
  | some (_, ((_, o1, tbl1), _), ((_, o2, tbl2), _)) =>
    decide (((p.2 (i₀ + 1) : ZMod q)⁻¹ * mlsagExtractScalar (o1.sig.sKey (i₀ + 1))
      (o2.sig.sKey (i₀ + 1)) (mlsagWalk g h (fun x => hp x.2) (fun x => tblToHc tbl1 x.2) a
        o1.tx o1.sig.keyImage o1.sig.sKey o1.sig.sBal 0 o1.sig.c0 (i₀ + 1).val)
      (mlsagWalk g h (fun x => hp x.2) (fun x => tblToHc tbl2 x.2) a o2.tx o2.sig.keyImage
        o2.sig.sKey o2.sig.sBal 0 o2.sig.c0 (i₀ + 1).val)) • g = (p.1 : ZMod q) • g)

private theorem spendDlogPred_eq_game [DecidableEq G] [DecidableEq M] [NeZero n]
    (g h : G) (a : Salt) (α : (ZMod q)ˣ) (r : Fin n → (ZMod q)ˣ) (hp : G → G) (i₀ : Fin n) {t : ℕ}
    (res : Option (Fin (t + 1) ×
      ((Option ℕ × (RingCTSpendOutput Salt G M q n k ×
          List (RingCTChalInput G M q n k × ZMod q))) × List (RingCTChalInput G M q n k)) ×
      ((Option ℕ × (RingCTSpendOutput Salt G M q n k ×
          List (RingCTChalInput G M q n k × ZMod q))) × List (RingCTChalInput G M q n k)))) :
    spendDlogPred g h a (α, r) hp i₀ res = match res with
      | none => false
      | some (_, r1, r2) =>
        decide (((r (i₀ + 1) : ZMod q)⁻¹ * mlsagExtractScalar
          (r1.1.2.1.sig.sKey (i₀ + 1)) (r2.1.2.1.sig.sKey (i₀ + 1))
          (mlsagWalk g h (fun p => hp p.2) (fun p => tblToHc r1.1.2.2 p.2) a
            r1.1.2.1.tx r1.1.2.1.sig.keyImage r1.1.2.1.sig.sKey r1.1.2.1.sig.sBal
            0 r1.1.2.1.sig.c0 (i₀ + 1).val)
          (mlsagWalk g h (fun p => hp p.2) (fun p => tblToHc r2.1.2.2 p.2) a
            r2.1.2.1.tx r2.1.2.1.sig.keyImage r2.1.2.1.sig.sKey r2.1.2.1.sig.sBal
            0 r2.1.2.1.sig.c0 (i₀ + 1).val)) • g = (α : ZMod q) • g) := by
  cases res with
  | none => rfl
  | some qv =>
    obtain ⟨_, ⟨⟨_, _, _⟩, _⟩, ⟨⟨_, _, _⟩, _⟩⟩ := qv
    rfl

/-- Concrete `(P, T)`-`BF-ROM` ring-spend key-only unforgeability bound reducing to
`ringCTSpendDlogGame` via zero-loss key rerandomization `pks i = (r i : ZMod q) * Y`.
Valid at all boundaries `P = 0`, `T = 0`, `n = 1`, and `|Salt| = 1`. -/
public theorem bfrom_ringCTSpend_le [Fact q.Prime]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype G] [Nonempty G] [DecidableEq G]
    [Fintype M] [DecidableEq M] [NeZero n] {P T : ℕ}
    (g h : G) (hg : g ≠ 0) (e : G ≃ ZMod q)
    (O : BitFixingOracle (RingCTDomain Salt G M q n k) G P)
    (B : RingCTSpendOnline Salt G M q n k) (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (ringCTSpendExp g h e) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + ((n * (T + n) : ℕ) : ℝ) / (q : ℝ) +
        ((n * T : ℕ) : ℝ) * ((T : ℝ) / (q : ℝ) +
          √((T : ℝ) * (Game.succProbability (ringCTSpendDlogGame g h e T O B) : ℝ))) := by
  let μ := (PMF.uniformOfFintype (ZMod q)ˣ).bind fun α =>
    (PMF.uniformOfFintype (Fin n → (ZMod q)ˣ)).map fun r => (α, r)
  have hlhs_eq := (bfrom_ringCT_lhs_eq (γ := Fin n → (ZMod q)ˣ) g (fun _ => h) e
    (fun o => (o.tx, o.sig)) (fun x o => ringCTSpendSideCond (fun i => (x i : ZMod q) • g) o) O
    (fun a x => B ⟨a, fun i => (x i : ZMod q) • g⟩)).trans
      (congrArg (PMF.bind _) (funext fun a => by
      simpa only [PMF.bind_map, Function.comp_def] using
        congrArg (fun ν => ν.bind fun pks => O.toPMF.bind fun H =>
          (OracleComp.interpret
            (OracleComp.sumHandler ProbComp.unifOracle (fun d => PMF.pure (H d)))
            (B ⟨a, pks⟩)).bind fun o =>
            if ringCTSpendSideCond pks o then
              PMF.pure (mlsagVerify g h (hashToPoint H) (hashToChal e H) a o.tx o.sig)
            else PMF.pure false) (uniform_units_smul_rerand (n := n) g).symm))
  have hpk : ∀ (p : (ZMod q)ˣ × (Fin n → (ZMod q)ˣ)) (o : RingCTSpendOutput Salt G M q n k),
      ringCTSpendSideCond (fun i => (p.2 i : ZMod q) • ((p.1 : ZMod q) • g)) o = true →
        ∀ i, (o.tx.ring i).pk ≠ 0 := fun p o ho i => by
    simp only [ringCTSpendSideCond, decide_eq_true_eq] at ho
    rw [ho i, ← mul_smul]
    exact fun hz => Units.ne_zero (p.2 i * p.1)
      (smul_injective_of_ne_zero hg (hz.trans (zero_smul (ZMod q) g).symm))
  rw [Game.coe_succProbability, show bfromGame O (ringCTSpendExp g h e) B = _ from hlhs_eq]
  cases T with
  | zero =>
    simpa only [Nat.mul_zero, Nat.cast_zero, zero_mul, add_zero, zero_add] using
      bfrom_ringCT_generic_zero g (fun _ : (ZMod q)ˣ × (Fin n → (ZMod q)ˣ) => h) e μ
        (fun o => (o.tx, o.sig))
        (fun p o => ringCTSpendSideCond (fun i => (p.2 i : ZMod q) • ((p.1 : ZMod q) • g)) o) hpk
        O (fun a p => B ⟨a, fun i => (p.2 i : ZMod q) • ((p.1 : ZMod q) • g)⟩)
        (fun a p => hB ⟨a, fun i => (p.2 i : ZMod q) • ((p.1 : ZMod q) • g)⟩)
  | succ t =>
    refine (bfrom_ringCT_generic_succ g (fun _ : (ZMod q)ˣ × (Fin n → (ZMod q)ˣ) => h) e μ
      (fun o => (o.tx, o.sig))
      (fun p => ringCTSpendSideCond (fun i => (p.2 i : ZMod q) • ((p.1 : ZMod q) • g))) hpk
      O (fun a p => B ⟨a, fun i => (p.2 i : ZMod q) • ((p.1 : ZMod q) • g)⟩)
      (fun a p => hB ⟨a, fun i => (p.2 i : ZMod q) • ((p.1 : ZMod q) • g)⟩)
      (fun a p _ hp _ i₀ _ res => spendDlogPred g h a p hp i₀ res)
      (fun a p H0 hp ω i₀ k₀ res hres hsome => by
        cases res with
        | none => simp at hsome
        | some qv =>
          obtain ⟨_, ⟨⟨_, o1, tbl1⟩, _⟩, ⟨⟨_, o2, tbl2⟩, _⟩⟩ := qv
          obtain ⟨hs1, _, _, hcne, hL, _⟩ := Internal.extract_step_of_fork g h e
            (fun o => (o.tx, o.sig))
            (ringCTSpendSideCond (fun i => (p.2 i : ZMod q) • ((p.1 : ZMod q) • g)))
            i₀ k₀.val a H0 hp
            (fixCoins (B ⟨a, fun i => (p.2 i : ZMod q) • ((p.1 : ZMod q) • g)⟩) ω) hres
          simp only [spendDlogPred, ringCTSpendSideCond, decide_eq_true_eq] at hs1 ⊢
          have hpk_eq := (hs1 (i₀ + 1)).symm.trans (mlsagExtract_row1 hcne hL)
          rw [mul_smul, ← hpk_eq, ← mul_smul, inv_mul_cancel₀ (p.2 (i₀ + 1)).ne_zero,
            one_smul])).trans_eq ?_
    simp only [ringCTSpendDlogGame, ringCTForkRun, μ, PMF.bind_map, PMF.bind_bind,
      Function.comp_def, spendDlogPred_eq_game]
    rfl

end ForkReduction

end Cslib.Crypto.AIROM.SaltedRingCT
