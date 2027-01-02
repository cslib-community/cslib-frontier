/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedKeyHomPRF.Hashed
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Models.AIROM.SaltedKeyHomPRF.HashedHitZero
import CslibFrontier.Languages.Probabilistic.Oracle.Latch
import CslibFrontier.Languages.Probabilistic.Oracle.SimulateState
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunLog
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete `BF-ROM` `CDH`-to-`PRF` Reduction for Hashed-Output Salted Key-Homomorphic PRFs

Proves `bfrom_saltedKhPrfHashed_le` reducing the hashed-output salted key-homomorphic PRF
`H2(a, x, k * H1(a, x))` in the `(P, T)`-`BF-ROM` to `saltedKhPrfCDHGame` via
`ProbOracleComp.abs_run_agree_sub_le` and `ProbOracleComp.runWith_latchHandler_eq_eval_runLog`
from `CslibFrontier.Languages.Probabilistic.Oracle.Latch`.

**Scope disclosure (intermediate reduction step, issue `#25914`):** `saltedKhPrfCDHGame` embeds
the proof-built query-extraction simulator without an adversary efficiency class or reduction
efficiency certificate (tracked in `#25914`). For `T >= 1`, bounding it directly requires
`P < |G|`.

## Main results

* `Cslib.Crypto.AIROM.SaltedKeyHomPRF.bfrom_saltedKhPrfHashed_le`: concrete `(P, T)`-`BF-ROM`
  `CDH`-to-`PRF` bound `P / |Salt| + ((m + 1) * T + 1) / |G| + ((m + 1) * T) * Pr[CDH]`.
-/

namespace Cslib.Crypto.AIROM.SaltedKeyHomPRF

open Cslib.OracleComp Cslib.Probability Cslib.ProbOracleComp
open Cslib.Crypto.AIROM.SaltedKeyHomPRF.Internal
open scoped NNReal ENNReal Probability

section Helpers

variable {q : ℕ} {Salt X G State : Type}

private theorem hashed_inner_beta_le [Fact q.Prime]
    [DecidableEq Salt] [Fintype X] [DecidableEq X]
    [Fintype G] [Nonempty G] [DecidableEq G] [AddCommGroup G] [Module (ZMod q) G]
    {m T : ℕ} (hQ : 0 < (m + 1) * T) {g : G}
    (hg : Function.Bijective fun k : ZMod q => k • g) (a : Salt)
    (H0 : SaltedKhPrfHashedDomain Salt X G → G) (h₂ : X × G → G) (f : X → G)
    (α β : ZMod q) {B : SaltedKhPrfHashedOnline Salt X G State}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    haveI : Nonempty (Fin ((m + 1) * T)) := ⟨⟨0, hQ⟩⟩
    (Game.advantage
      ((uniformOracle X G).bind fun h₁ =>
        ProbComp.eval ((saltedKhPrfHashedTableLoop a f B m none).run
          fun p => pure (mkHashedOracle a H0 h₁ (patchH2 α h₁ h₂ f) p)))
      ((uniformOracle X G).bind fun h₁ =>
        ProbComp.eval ((saltedKhPrfHashedTableLoop a f B m none).run
          fun p => pure (mkHashedOracle a H0 h₁ h₂ p))) : ℝ) ≤
    (if β = 0 then (1 : ℝ) else (((m + 1) * T : ℕ) : ℝ) / (Fintype.card G : ℝ)) +
      (((m + 1) * T : ℕ) : ℝ) * ∑ r : X → ZMod q, (uniformOracle X (ZMod q) r).toReal *
        Pr[(do
          let idx ← ($ᵗ Fin ((m + 1) * T))
          let (_, log) ← (simulateState logHandler
            (saltedKhPrfHashedTableLoop a f B m none)).run []
            |>.run fun p => pure (mkHashedOracle a H0 (fun x => r x • (β • g)) h₂ p)
          return match log[idx.val]? with
            | some ((a', x, some w), _) =>
              decide (a' = a ∧ r x ≠ 0 ∧ (r x)⁻¹ • w = (α * β) • g)
            | _ => false)] := by
  have : Nonempty (Fin ((m + 1) * T)) := ⟨⟨0, hQ⟩⟩
  by_cases hβ : β = 0
  · simp only [hβ, ↓reduceIte]
    exact (NNReal.coe_le_one.mpr (Game.advantage_le_one _ _)).trans
      (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _)
        (Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)))
  · simp only [hβ, ↓reduceIte]
    have hbij_β : Function.Bijective fun c : ZMod q => c • (β • g) := by
      rw [show (fun c : ZMod q => c • (β • g)) = (fun k : ZMod q => k • g) ∘ (· * β) from
        funext fun c => (mul_smul c β g).symm]
      exact hg.comp (Function.bijective_iff_has_inverse.mpr ⟨(· * β⁻¹),
        fun c => by simp [mul_assoc, mul_inv_cancel₀ hβ],
        fun c => by simp [mul_assoc, inv_mul_cancel₀ hβ]⟩)
    let e : (X → ZMod q) ≃ (X → G) :=
      Equiv.arrowCongr (Equiv.refl X) (Equiv.ofBijective _ hbij_β)
    have hcardE : Fintype.card (X → ZMod q) = Fintype.card (X → G) := Fintype.card_congr e
    have hreind (φ : (X → G) → ℝ) :
        ∑ h₁ : X → G, (uniformOracle X G h₁).toReal * φ h₁ =
        ∑ r : X → ZMod q, (uniformOracle X (ZMod q) r).toReal * φ (fun x => r x • (β • g)) := by
      simp_rw [uniformOracle, Probability.PMF.uniformOfFintype_apply_toReal, hcardE,
        ← Finset.mul_sum]
      exact congrArg _ (Fintype.sum_equiv e _ _ fun _ => rfl).symm
    let p := saltedKhPrfHashedTableLoop a f B m none
    let errG (h₁ : X → G) := predHitProb (mkHashedOracle a H0 h₁ h₂)
      (fun | (a', x, opt) => decide (a' = a ∧ opt = some (α • h₁ x))) p
    have h1 := coe_advantage_bind_le_sum (uniformOracle X G)
      (fun h₁ => ProbComp.eval (p.run fun q => pure (mkHashedOracle a H0 h₁ (patchH2 α h₁ h₂ f) q)))
      (fun h₁ => ProbComp.eval (p.run fun q => pure (mkHashedOracle a H0 h₁ h₂ q)))
      errG (fun _ => ENNReal.toReal_nonneg) fun h₁ => by
        rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability]
        exact abs_run_agree_sub_le _ _ _ (fun ⟨a', x, opt⟩ hd => by
          cases opt with
          | none => simp [mkHashedOracle]
          | some y =>
            by_cases h : a' = a
            · subst h
              simp [mkHashedOracle, patchH2, show y ≠ α • h₁ x by simpa using hd]
            · simp [mkHashedOracle, h]) _
    have hzero : ∑ r : X → ZMod q, (uniformOracle X (ZMod q) r).toReal *
        hitZeroProb a H0 h₂ (fun x => r x • (β • g)) p ≤
        (((m + 1) * T : ℕ) : ℝ) / (Fintype.card G : ℝ) := by
      have hbd := sum_hitZeroProb_le a H0 h₂ p
        (isQueryBounded_hashedTableLoop a f hB m none) ∅ (fun _ => 0) (by simp)
      simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, Finset.filter_true,
        Finset.card_univ] at hbd
      rw [← hreind (fun h₁ => hitZeroProb a H0 h₂ h₁ p)]
      simp_rw [uniformOracle, Probability.PMF.uniformOfFintype_apply_toReal, ← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left hbd (by positivity)).trans_eq
        (inv_mul_cancel_left₀ (by exact_mod_cast Fintype.card_ne_zero (α := X → G)) _)
    refine h1.trans ((hreind errG).le.trans ?_)
    calc ∑ r, (uniformOracle X (ZMod q) r).toReal * errG (fun x => r x • (β • g))
        ≤ ∑ r, (uniformOracle X (ZMod q) r).toReal *
            (hitZeroProb a H0 h₂ (fun x => r x • (β • g)) p + (((m + 1) * T : ℕ) : ℝ) * _) :=
          Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left
            (predHit_le_zero_add_cdh hQ a H0 h₂ f α β r hB) ENNReal.toReal_nonneg
      _ = (∑ r, (uniformOracle X (ZMod q) r).toReal *
            hitZeroProb a H0 h₂ (fun x => r x • (β • g)) p) +
          (((m + 1) * T : ℕ) : ℝ) * ∑ r, (uniformOracle X (ZMod q) r).toReal * _ := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          exact congrArg _ (Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _)
      _ ≤ _ := add_le_add hzero le_rfl

private theorem bind_swap3 {α β γ δ : Type} (μ₁ : PMF α) (μ₂ : PMF β) (μ₃ : PMF γ)
    (F : α → β → γ → PMF δ) :
    (μ₁.bind fun x => μ₂.bind fun y => μ₃.bind fun z => F x y z) =
    (μ₂.bind fun y => μ₃.bind fun z => μ₁.bind fun x => F x y z) :=
  (PMF.bind_comm _ _ _).trans (congrArg (PMF.bind _) (funext fun _ => PMF.bind_comm _ _ _))

private theorem hashed_slice_cdh_le [Fact q.Prime]
    [Fintype Salt] [DecidableEq Salt]
    [Fintype X] [DecidableEq X] [Fintype G] [Nonempty G] [DecidableEq G]
    [AddCommGroup G] [Module (ZMod q) G]
    {P m T : ℕ} (hQ : 0 < (m + 1) * T) {g : G}
    (hg : Function.Bijective fun k : ZMod q => k • g)
    (O : BitFixingOracle (SaltedKhPrfHashedDomain Salt X G) G P)
    {B : SaltedKhPrfHashedOnline Salt X G State} (hB : ∀ c, (B c).IsQueryBounded T)
    {a : Salt} (ha : a ∉ O.fixed.image Prod.fst) :
    haveI : Nonempty (Fin ((m + 1) * T)) := ⟨⟨0, hQ⟩⟩
    (Game.advantage
      (O.toPMF.bind fun H => (PMF.uniformOfFintype (ZMod q)).bind fun k =>
        ProbComp.eval ((saltedKhPrfHashedRealLoop a k B m none).run fun p => pure (H p)))
      (O.toPMF.bind fun H => (uniformOracle X G).bind fun f =>
        ProbComp.eval ((saltedKhPrfHashedTableLoop a f B m none).run fun p => pure (H p))) : ℝ) ≤
      (((m + 1) * T + 1 : ℕ) : ℝ) / (Fintype.card G : ℝ) +
        (((m + 1) * T : ℕ) : ℝ) * (Game.succProbability
          ((PMF.uniformOfFintype (ZMod q)).bind fun α =>
            (PMF.uniformOfFintype (ZMod q)).bind fun β => O.toPMF.bind fun H0 =>
              (uniformOracle (X × G) G).bind fun h₂ => (uniformOracle X (ZMod q)).bind fun r =>
                (uniformOracle X G).bind fun f =>
                  (PMF.uniformOfFintype (Fin ((m + 1) * T))).bind fun idx =>
                    ProbComp.eval do
                      let (_, log) ← (simulateState logHandler
                        (saltedKhPrfHashedTableLoop a f B m none)).run []
                        |>.run fun p => pure (mkHashedOracle a H0 (fun x => r x • (β • g)) h₂ p)
                      return match log[idx.val]? with
                        | some ((a', x, some w), _) =>
                          decide (a' = a ∧ r x ≠ 0 ∧ (r x)⁻¹ • w = (α * β) • g)
                        | _ => false) : ℝ) := by
  have : Nonempty (Fin ((m + 1) * T)) := ⟨⟨0, hQ⟩⟩
  let T_ro : ℕ := (m + 1) * T
  have hcardG : Fintype.card G = q := (Fintype.card_of_bijective hg).symm.trans (ZMod.card q)
  have hreal : (O.toPMF.bind fun H => (PMF.uniformOfFintype (ZMod q)).bind fun k =>
      ProbComp.eval ((saltedKhPrfHashedRealLoop a k B m none).run fun p => pure (H p))) =
      (PMF.uniformOfFintype (ZMod q)).bind fun α =>
        (PMF.uniformOfFintype (ZMod q)).bind fun _ => O.toPMF.bind fun H0 =>
          (uniformOracle (X × G) G).bind fun h₂ => (uniformOracle X G).bind fun f =>
            (uniformOracle X G).bind fun h₁ =>
              ProbComp.eval ((saltedKhPrfHashedTableLoop a f B m none).run
                fun p => pure (mkHashedOracle a H0 h₁ (patchH2 α h₁ h₂ f) p)) := by
    rw [hashed_slice_decomp O ha _]
    refine (congrArg (PMF.bind _) (funext fun H0 => ?_)).trans ((PMF.bind_comm _ _ _).trans
      (congrArg (PMF.bind _) (funext fun _ => (PMF.bind_const _ _).symm)))
    refine ((congrArg (PMF.bind _) (funext fun _ => PMF.bind_comm _ _ _)).trans
      (PMF.bind_comm _ _ _)).trans (congrArg (PMF.bind _) (funext fun α => ?_))
    refine (congrArg (PMF.bind _) (funext fun h₁ =>
      (congrArg (PMF.bind _) (funext fun h₂ =>
        hashedRealLoop_eq_patched a H0 α h₁ h₂ B m none)).trans
      (uniform_patchH2_eq α h₁ fun h₂ f =>
        ProbComp.eval ((saltedKhPrfHashedTableLoop a f B m none).run
          fun p => pure (mkHashedOracle a H0 h₁ h₂ p))))).trans (bind_swap3 _ _ _ _)
  have hideal : (O.toPMF.bind fun H => (uniformOracle X G).bind fun f =>
      ProbComp.eval ((saltedKhPrfHashedTableLoop a f B m none).run fun p => pure (H p))) =
      (PMF.uniformOfFintype (ZMod q)).bind fun _ =>
        (PMF.uniformOfFintype (ZMod q)).bind fun _ => O.toPMF.bind fun H0 =>
          (uniformOracle (X × G) G).bind fun h₂ => (uniformOracle X G).bind fun f =>
            (uniformOracle X G).bind fun h₁ =>
              ProbComp.eval ((saltedKhPrfHashedTableLoop a f B m none).run
                fun p => pure (mkHashedOracle a H0 h₁ h₂ p)) := by
    rw [hashed_slice_decomp O ha _]
    exact (congrArg (PMF.bind _) (funext fun _ => bind_swap3 _ _ _ _)).trans
      ((PMF.bind_const _ _).symm.trans
        (congrArg (PMF.bind _) (funext fun _ => (PMF.bind_const _ _).symm)))
  rw [hreal, hideal]
  refine (coe_advantage_bind_le_sum (PMF.uniformOfFintype (ZMod q)) _ _ _ (fun _ => by positivity)
    fun α => coe_advantage_bind_le_sum (PMF.uniformOfFintype (ZMod q)) _ _ _
      (fun _ => by positivity)
    fun β => coe_advantage_bind_le_sum O.toPMF _ _ _ (fun _ => by positivity)
    fun H0 => coe_advantage_bind_le_sum (uniformOracle (X × G) G) _ _ _ (fun _ => by positivity)
    fun h₂ => coe_advantage_bind_le_sum (uniformOracle X G) _ _ _ (fun _ => by positivity)
    fun f => hashed_inner_beta_le hQ hg a H0 h₂ f α β hB).trans ?_
  have hconst_β : ∑ β : ZMod q, (PMF.uniformOfFintype (ZMod q) β).toReal *
      (if β = 0 then (1 : ℝ) else (T_ro : ℝ) / (Fintype.card G : ℝ)) ≤
      ((T_ro + 1 : ℕ) : ℝ) / (Fintype.card G : ℝ) := by
    simp_rw [Probability.PMF.uniformOfFintype_apply_toReal, ← Finset.mul_sum]
    calc _ ≤ (Fintype.card (ZMod q) : ℝ)⁻¹ * ∑ β : ZMod q,
            ((if β = 0 then (1 : ℝ) else 0) + (T_ro : ℝ) / (Fintype.card G : ℝ)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun β _ => by
            by_cases hβ : β = 0
            · simp only [hβ, ↓reduceIte, le_add_iff_nonneg_right]
              positivity
            · simp only [hβ, ↓reduceIte, zero_add, le_refl]) (by positivity)
      _ = ((T_ro + 1 : ℕ) : ℝ) / (Fintype.card G : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _),
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_add, mul_one, ← mul_assoc,
            inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero (α := ZMod q)), one_mul,
            ZMod.card, ← hcardG]
          push_cast
          ring
  have hpull {ι : Type} [Fintype ι] (w fn : ι → ℝ) (c : ℝ) :
      ∑ i, w i * (c * fn i) = c * ∑ i, w i * fn i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [mul_add, Finset.sum_add_distrib]
  refine add_le_add (by
      simp only [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul]
      exact hconst_β) (le_of_eq ?_)
  simp_rw [hpull]
  refine congrArg ((T_ro : ℝ) * ·) ?_
  simp only [Game.coe_succProbability, Probability.PMF.bind_apply_toReal,
    ProbComp.probability_bind, ProbComp.eval_uniform]
  refine Finset.sum_congr rfl fun _ _ => congrArg (_ * ·) <|
    Finset.sum_congr rfl fun _ _ => congrArg (_ * ·) <|
    Finset.sum_congr rfl fun _ _ => congrArg (_ * ·) <|
    Finset.sum_congr rfl fun _ _ => congrArg (_ * ·) ?_
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

end Helpers

/-- Concrete `(P, T)`-`BF-ROM` `CDH`-to-`PRF` bound for `saltedKhPrfHashed`:
`P / |Salt| + ((m + 1) * T + 1) / |G| + ((m + 1) * T) * Pr[saltedKhPrfCDHGame]`. -/
public theorem bfrom_saltedKhPrfHashed_le {q : ℕ} {Salt X G State : Type} [Fact q.Prime]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype X] [DecidableEq X] [Fintype G] [Nonempty G] [DecidableEq G]
    [AddCommGroup G] [Module (ZMod q) G]
    {P m T : ℕ} {g : G} (hg : Function.Bijective fun k : ZMod q => k • g)
    (O : BitFixingOracle (SaltedKhPrfHashedDomain Salt X G) G P)
    {B : SaltedKhPrfHashedOnline Salt X G State} (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (saltedKhPrfHashedRealExperiment (q := q) m) B)
      (bfromGame O (saltedKhPrfHashedIdealExperiment m) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        (((m + 1) * T + 1 : ℕ) : ℝ) / (Fintype.card G : ℝ) +
        (((m + 1) * T : ℕ) : ℝ) *
          (Game.succProbability (saltedKhPrfCDHGame (q := q) g m T O B) : ℝ) := by
  by_cases hT : T = 0
  · subst hT
    have h0 := bfrom_saltedKhPrfHashed_zero_le (q := q) (m := m) O hB
    simp only [mul_zero, zero_add, Nat.cast_one, Nat.cast_zero, zero_mul, add_zero]
    linarith [show (0 : ℝ) ≤ 1 / (Fintype.card G : ℝ) by positivity]
  · have hQ : 0 < (m + 1) * T := Nat.mul_pos (Nat.succ_pos m) (Nat.pos_of_ne_zero hT)
    have : Nonempty (Fin ((m + 1) * T)) := ⟨⟨0, hQ⟩⟩
    let bad : Finset Salt := O.fixed.image Prod.fst
    let T_ro : ℕ := (m + 1) * T
    let rA (a : Salt) : Game := O.toPMF.bind fun H => (PMF.uniformOfFintype (ZMod q)).bind fun k =>
      ProbComp.eval ((saltedKhPrfHashedRealLoop a k B m none).run fun p => pure (H p))
    let iA (a : Salt) : Game := O.toPMF.bind fun H => (uniformOracle X G).bind fun f =>
      ProbComp.eval ((saltedKhPrfHashedTableLoop a f B m none).run fun p => pure (H p))
    let cdhA (a : Salt) : Game :=
      (PMF.uniformOfFintype (ZMod q)).bind fun α =>
        (PMF.uniformOfFintype (ZMod q)).bind fun β => O.toPMF.bind fun H0 =>
          (uniformOracle (X × G) G).bind fun h₂ => (uniformOracle X (ZMod q)).bind fun r =>
            (uniformOracle X G).bind fun f => (PMF.uniformOfFintype (Fin T_ro)).bind fun idx =>
              ProbComp.eval do
                let (_, log) ← (simulateState logHandler
                  (saltedKhPrfHashedTableLoop a f B m none)).run []
                  |>.run fun p => pure (mkHashedOracle a H0 (fun x => r x • (β • g)) h₂ p)
                return match log[idx.val]? with
                  | some ((a', x, some w), _) =>
                    decide (a' = a ∧ r x ≠ 0 ∧ (r x)⁻¹ • w = (α * β) • g)
                  | _ => false
    have hrEq : bfromGame O (saltedKhPrfHashedRealExperiment (q := q) m) B =
        (PMF.uniformOfFintype Salt).bind rA := by
      simpa only [bfromGame, evalAgainstOracle, saltedKhPrfHashedRealExperiment, run_bind,
        run_sample, ProbComp.eval_bind, ProbComp.eval_uniform, rA] using
        Internal.bfromGame_sample_comm O (fun a =>
          ProbOracleComp.sample ($ᵗ ZMod q) >>= fun k => saltedKhPrfHashedRealLoop a k B m none)
    have hiEq : bfromGame O (saltedKhPrfHashedIdealExperiment m) B =
        (PMF.uniformOfFintype Salt).bind iA := by
      simpa only [bfromGame, evalAgainstOracle, saltedKhPrfHashedIdealExperiment, run_bind,
        run_sample, ProbComp.eval_bind, ProbComp.eval_uniform, iA, uniformOracle] using
        Internal.bfromGame_sample_comm O (fun a =>
          ProbOracleComp.sample ($ᵗ (X → G)) >>= fun f => saltedKhPrfHashedTableLoop a f B m none)
    have hcEq : saltedKhPrfCDHGame (q := q) g m T O B = (PMF.uniformOfFintype Salt).bind cdhA := by
      unfold saltedKhPrfCDHGame
      rw [dite_eq_left hQ]
      exact (congrArg (PMF.bind _) (funext fun _ => PMF.bind_comm _ _ _)).trans
        (PMF.bind_comm _ _ _)
    have hbad : (bad.card : ℝ) ≤ (P : ℝ) := by
      exact_mod_cast (Finset.card_image_le (f := Prod.fst)).trans O.card_le
    have hSne : (Fintype.card Salt : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := Salt)
    rw [hrEq, hiEq, hcEq]
    refine (coe_advantage_bind_le_sum (PMF.uniformOfFintype Salt) rA iA
      (fun a => (if a ∈ bad then (1 : ℝ) else 0) + ((T_ro + 1 : ℕ) : ℝ) / (Fintype.card G : ℝ) +
        (T_ro : ℝ) * (Game.succProbability (cdhA a) : ℝ))
      (fun _ => by split_ifs <;> positivity) fun a => by
        by_cases ha : a ∈ bad
        · simp only [ha, ↓reduceIte]
          linarith [NNReal.coe_le_one.mpr (Game.advantage_le_one (rA a) (iA a)),
            show (0 : ℝ) ≤ ((T_ro + 1 : ℕ) : ℝ) / (Fintype.card G : ℝ) +
              (T_ro : ℝ) * (Game.succProbability (cdhA a) : ℝ) by positivity]
        · simpa only [ha, ↓reduceIte, zero_add] using hashed_slice_cdh_le hQ hg O hB ha).trans ?_
    simp_rw [Probability.PMF.uniformOfFintype_apply_toReal, Game.coe_succProbability]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
      mul_add, mul_add, inv_mul_eq_div, ← mul_assoc, inv_mul_cancel₀ hSne, one_mul,
      Probability.PMF.bind_apply_toReal]
    simp_rw [Probability.PMF.uniformOfFintype_apply_toReal, ← Finset.mul_sum]
    linarith [div_le_div_of_nonneg_right hbad (Nat.cast_nonneg (Fintype.card Salt)),
      show (Fintype.card Salt : ℝ)⁻¹ * ((T_ro : ℝ) * ∑ a : Salt, ((cdhA a) true).toReal) =
        (T_ro : ℝ) * ((Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, ((cdhA a) true).toReal) by ring]

/-! ### Closed `T = 1` `CDH` Target Game Non-Vacuity Witness -/

private theorem pos_bind_uniform {α : Type} [Fintype α] [Nonempty α] (x : α)
    (F : α → Game) (h : 0 < (F x true).toReal) :
    0 < ((PMF.uniformOfFintype α).bind F true).toReal := by
  rw [Probability.PMF.bind_apply_toReal]
  have hterm : 0 < ((PMF.uniformOfFintype α) x).toReal * (F x true).toReal := by
    refine mul_pos ?_ h
    rw [Probability.PMF.uniformOfFintype_apply_toReal]
    exact inv_pos.mpr (by exact_mod_cast Fintype.card_pos (α := α))
  exact lt_of_lt_of_le hterm (Finset.single_le_sum
    (f := fun a => ((PMF.uniformOfFintype α) a).toReal * (F a true).toReal)
    (fun _ _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Finset.mem_univ x))

private example :
    haveI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let O : BitFixingOracle (SaltedKhPrfHashedDomain (BitString 4) Bool (ZMod 17)) (ZMod 17) 0 :=
      { fixed := ∅, card_le := by simp, vals := fun _ => 0 }
    let B : SaltedKhPrfHashedOnline (BitString 4) Bool (ZMod 17) Unit :=
      fun (a, _) => ProbOracleComp.query (a, false, some 0) >>= fun _ => pure (.guess true)
    0 < (Game.succProbability (saltedKhPrfCDHGame (q := 17) (1 : ZMod 17) 0 1 O B) : ℝ) := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  intro O B
  have hQ : 0 < (0 + 1) * 1 := by decide
  rw [Game.coe_succProbability, saltedKhPrfCDHGame, dite_eq_left hQ]
  refine pos_bind_uniform (0 : ZMod 17) _ <| pos_bind_uniform (0 : ZMod 17) _ <|
    pos_bind_uniform (fun _ => false : BitString 4) _ ?_
  rw [BitFixingOracle.toPMF_empty_eq_uniformOracle]
  refine pos_bind_uniform (fun _ => 0) _ <| pos_bind_uniform (fun _ => 0) _ <|
    pos_bind_uniform (fun _ => 1 : Bool → ZMod 17) _ <| pos_bind_uniform (fun _ => 0) _ <|
    pos_bind_uniform (0 : Fin ((0 + 1) * 1)) _ ?_
  have hinner : ((ProbComp.eval do
      let (_, log) ← (simulateState logHandler
        (saltedKhPrfHashedTableLoop (fun _ => false : BitString 4) (fun _ => 0) B 0 none)).run []
        |>.run fun p => pure (mkHashedOracle (fun _ => false) (fun _ => 0)
          (fun _ => (1 : ZMod 17) • ((0 : ZMod 17) • (1 : ZMod 17))) (fun _ => 0) p)
      return match log[(0 : Fin ((0 + 1) * 1)).val]? with
        | some ((a', _, some w), _) =>
          decide (a' = (fun _ => false) ∧ (1 : ZMod 17) ≠ 0 ∧
            (1 : ZMod 17)⁻¹ • w = ((0 : ZMod 17) * 0) • (1 : ZMod 17))
        | _ => false) true).toReal = 1 := by
    have hsim := run_simulateState_log
      (saltedKhPrfHashedTableLoop (fun _ => false : BitString 4) (fun _ => 0) B 0 none)
      (fun p => pure (mkHashedOracle (fun _ => false) (fun _ => 0)
        (fun _ => (1 : ZMod 17) • ((0 : ZMod 17) • (1 : ZMod 17))) (fun _ => 0) p))
    rw [hsim]
    simp only [saltedKhPrfHashedTableLoop, B, bind_assoc, pure_bind, mkHashedOracle,
      zero_smul, smul_zero]
    rw [ProbOracleComp.runLog_query_bind_pure, ProbComp.eval_bind, ProbComp.eval_map,
      ProbComp.eval_pure]
    simp
  exact hinner.symm ▸ zero_lt_one

end Cslib.Crypto.AIROM.SaltedKeyHomPRF
