/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedKeyHomPRF.Hashed
public import CslibFrontier.Languages.Probabilistic.Oracle.Latch
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Internal Zero-Hash Hitting Bound for Hashed-Output Salted Key-Homomorphic PRFs

Internal helper lemmas used by `CslibFrontier.Crypto.Models.AIROM.SaltedKeyHomPRF.HashedBound`
to bound the probability that a `Q`-query program queries `(a, x, opt)` with `h1 x = 0` under a
uniform slice `h1 : X -> G`.
-/

namespace Cslib.Crypto.AIROM.SaltedKeyHomPRF.Internal

open Cslib.OracleComp Cslib.Probability Cslib.ProbOracleComp
open scoped Probability

section Helpers

variable {Salt X G : Type}

private theorem card_fiber_update_eq [Fintype X] [DecidableEq X] [Fintype G] [DecidableEq G]
    (seen : Finset X) (z : X → G) {x : X} (hx : x ∉ seen) (v : G) :
    ((Finset.univ.filter fun h₁ : X → G => ∀ y ∈ seen, h₁ y = z y).filter
      fun h₁ => h₁ x = v).card * Fintype.card G =
      (Finset.univ.filter fun h₁ : X → G => ∀ y ∈ seen, h₁ y = z y).card := by
  let S : Finset (X → G) := Finset.univ.filter fun h₁ => ∀ y ∈ seen, h₁ y = z y
  have hbij (v₁ v₂ : G) : (S.filter (· x = v₁)).card = (S.filter (· x = v₂)).card :=
    Finset.card_bij' (fun h₁ _ => Function.update h₁ x v₂) (fun h₂ _ => Function.update h₂ x v₁)
      (fun h₁ hh => by simp_all [S, Function.update_of_ne, ne_of_mem_of_not_mem _ hx])
      (fun h₂ hh => by simp_all [S, Function.update_of_ne, ne_of_mem_of_not_mem _ hx])
      (fun h₁ hh => funext fun y => by by_cases hy : y = x <;> simp_all [S])
      (fun h₂ hh => funext fun y => by by_cases hy : y = x <;> simp_all [S])
  calc (S.filter (· x = v)).card * Fintype.card G
      = ∑ v' : G, (S.filter (· x = v')).card := by
        rw [← Finset.sum_congr rfl fun v' (_ : v' ∈ Finset.univ) => hbij v v',
          Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
    _ = S.card := (Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _).symm

private theorem filter_insert_eq [Fintype X] [DecidableEq X] [Fintype G] [DecidableEq G]
    (seen : Finset X) (z : X → G) {x : X} (hx : x ∉ seen) (v : G) :
    (Finset.univ.filter fun h₁ : X → G => ∀ y ∈ insert x seen, h₁ y = Function.update z x v y) =
      (Finset.univ.filter fun h₁ : X → G => ∀ y ∈ seen, h₁ y = z y).filter (· x = v) := by
  ext h₁
  have hne (y : X) (hy : y ∈ seen) : y ≠ x := fun he => hx (he ▸ hy)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    forall_eq_or_imp, Function.update_self]
  exact ⟨fun ⟨hx1, hs⟩ => ⟨fun y hy => (Function.update_of_ne (hne y hy) v z).symm ▸ hs y hy, hx1⟩,
    fun ⟨hs, hx1⟩ => ⟨hx1, fun y hy => (Function.update_of_ne (hne y hy) v z) ▸ hs y hy⟩⟩

/-- Probability that `p` queries `(a, x, opt)` with `h1 x = 0`. -/
@[expose] public noncomputable def hitZeroProb [DecidableEq Salt] [DecidableEq G] [Zero G]
    (a : Salt) (H0 : SaltedKhPrfHashedDomain Salt X G → G) (h₂ : X × G → G) (h₁ : X → G)
    (p : ProbOracleComp (fun _ : SaltedKhPrfHashedDomain Salt X G => G) Bool) : ℝ :=
  predHitProb (mkHashedOracle a H0 h₁ h₂)
    (fun | (a', x, _) => decide (a' = a ∧ h₁ x = 0)) p

private theorem latch_true_prob_eq_one {D R : Type} (H : D → R) (pred : D → Bool)
    (p : ProbOracleComp (fun _ : D => R) Bool) :
    ((ProbOracleComp.runWith (latchHandler (fun d => PMF.pure (H d)) (fun d _ => pred d))
      p true).toOuterMeasure {z | z.2 = true}).toReal = 1 := by
  let μ := ProbOracleComp.runWith (latchHandler (fun d => PMF.pure (H d)) (fun d _ => pred d))
    p true
  have h1 : μ.toOuterMeasure {z | z.2 = true} = 1 := by
    rw [PMF.toOuterMeasure_apply]
    refine (tsum_congr fun z => ?_).trans (PMF.tsum_coe μ)
    by_cases hz : z ∈ μ.support
    · have htrue : z.2 = true :=
        ProbOracleComp.runWith_invariant
          (latchHandler (fun d => PMF.pure (H d)) (fun d _ => pred d))
          (fun b => b = true)
          (fun q b hb _ b' hm => by
            simp only [latchHandler_apply, PMF.monad_map_eq_map, PMF.pure_map,
              PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
            rw [hm.2, hb, Bool.true_or])
          p true rfl z.1 z.2 hz
      simp only [Set.indicator_of_mem (show z ∈ {z | z.2 = true} from htrue)]
    · have hz0 : μ z = 0 := (μ.apply_eq_zero_iff z).mpr hz
      simp [hz0]
  rw [h1, ENNReal.toReal_one]

private theorem hitZeroProb_step [DecidableEq Salt] [DecidableEq G] [Zero G]
    (a : Salt) (H0 : SaltedKhPrfHashedDomain Salt X G → G) (h₂ : X × G → G) (h₁ : X → G)
    (d : SaltedKhPrfHashedDomain Salt X G)
    (cont : G → ProbOracleComp (fun _ : SaltedKhPrfHashedDomain Salt X G => G) Bool) :
    hitZeroProb a H0 h₂ h₁ (ProbOracleComp.query d >>= cont) =
      if d.1 = a ∧ h₁ d.2.1 = 0 then 1
      else hitZeroProb a H0 h₂ h₁ (cont (mkHashedOracle a H0 h₁ h₂ d)) := by
  unfold hitZeroProb predHitProb
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    latchHandler_apply, PMF.monad_map_eq_map, PMF.pure_map, Bool.false_or, PMF.pure_bind]
  by_cases h : d.1 = a ∧ h₁ d.2.1 = 0
  · simp only [h]
    exact latch_true_prob_eq_one _ _ _
  · simp [h]

private theorem hitZeroProb_pure [DecidableEq Salt] [DecidableEq G] [Zero G]
    (a : Salt) (H0 : SaltedKhPrfHashedDomain Salt X G → G) (h₂ : X × G → G) (h₁ : X → G)
    (b : Bool) : hitZeroProb a H0 h₂ h₁ (pure b) = 0 := by
  unfold hitZeroProb predHitProb
  rw [ProbOracleComp.runWith_pure, PMF.toOuterMeasure_apply, tsum_eq_single (b, false)] <;>
    simp [PMF.pure_apply]

private theorem hitZeroProb_sample_bind [DecidableEq Salt] [DecidableEq G] [Zero G]
    (a : Salt) (H0 : SaltedKhPrfHashedDomain Salt X G → G) (h₂ : X × G → G) (h₁ : X → G)
    (n : ℕ)
    (cont : Fin (n + 1) → ProbOracleComp (fun _ : SaltedKhPrfHashedDomain Salt X G => G) Bool) :
    hitZeroProb a H0 h₂ h₁ (sample (ProbComp.unifFin n) >>= cont) =
      ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ v : Fin (n + 1), hitZeroProb a H0 h₂ h₁ (cont v) := by
  unfold hitZeroProb predHitProb
  rw [ProbOracleComp.runWith_sample_bind, ProbComp.eval_unifFin,
    PMF.toOuterMeasure_bind_apply, tsum_fintype]
  simp_rw [Probability.PMF.uniformOfFintype_apply, Fintype.card_fin]
  rw [← Finset.mul_sum, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum fun _ _ => ne_top_of_le_ne_top ENNReal.one_ne_top (by
      rw [PMF.toOuterMeasure_apply]
      exact (tsum_le_tsum fun z => Set.indicator_le_self _ _ z).trans_eq (PMF.tsum_coe _))]

private theorem sum_hitZeroProb_new_le [DecidableEq Salt]
    [Fintype X] [DecidableEq X] [Fintype G] [Nonempty G] [DecidableEq G] [Zero G]
    (a : Salt) (H0 : SaltedKhPrfHashedDomain Salt X G → G) (h₂ : X × G → G)
    (x : X) (opt : Option G)
    (cont : G → ProbOracleComp (fun _ : SaltedKhPrfHashedDomain Salt X G => G) Bool)
    {Q : ℕ} (hposQ : 1 ≤ Q) (seen : Finset X) (z : X → G) (hx : x ∉ seen)
    (hz : ∀ y ∈ seen, z y ≠ 0)
    (ih : ∀ (v : G) (s' : Finset X) (z' : X → G), (∀ y ∈ s', z' y ≠ 0) →
      ∑ h₁ ∈ Finset.univ.filter (fun h₁ : X → G => ∀ y ∈ s', h₁ y = z' y),
        hitZeroProb a H0 h₂ h₁ (cont v) ≤
        ((Finset.univ.filter fun h₁ : X → G => ∀ y ∈ s', h₁ y = z' y).card : ℝ) *
          (((Q - 1 : ℕ) : ℝ) / (Fintype.card G : ℝ))) :
    ∑ h₁ ∈ Finset.univ.filter (fun h₁ : X → G => ∀ y ∈ seen, h₁ y = z y),
      (if a = a ∧ h₁ x = 0 then (1 : ℝ)
       else hitZeroProb a H0 h₂ h₁ (cont (mkHashedOracle a H0 h₁ h₂ (a, x, opt)))) ≤
    ((Finset.univ.filter fun h₁ : X → G => ∀ y ∈ seen, h₁ y = z y).card : ℝ) *
      ((Q : ℝ) / (Fintype.card G : ℝ)) := by
  let S := Finset.univ.filter fun h₁ : X → G => ∀ y ∈ seen, h₁ y = z y
  let r : ℝ := ((Q - 1 : ℕ) : ℝ) / (Fintype.card G : ℝ)
  have hfib (v : G) :
      ∑ h₁ ∈ S.filter (· x = v),
        (if a = a ∧ h₁ x = 0 then (1 : ℝ)
         else hitZeroProb a H0 h₂ h₁ (cont (mkHashedOracle a H0 h₁ h₂ (a, x, opt)))) ≤
      if v = 0 then ((S.filter (· x = 0)).card : ℝ) else ((S.filter (· x = v)).card : ℝ) * r := by
    by_cases hv : v = 0
    · subst hv
      refine (Finset.sum_congr rfl (g := fun _ => (1 : ℝ)) fun h₁ hh => ?_).trans_le
        (by simp)
      simp [(Finset.mem_filter.mp hh).2]
    · simp only [hv, ↓reduceIte]
      let val : G := match opt with | none => v | some y => h₂ (x, y)
      have hz' : ∀ y ∈ insert x seen, Function.update z x v y ≠ 0 := fun y hy => by
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · simpa using hv
        · rw [Function.update_of_ne (ne_of_mem_of_not_mem hy' hx)]
          exact hz y hy'
      have hih := (filter_insert_eq seen z hx v) ▸ ih val (insert x seen) _ hz'
      refine (Finset.sum_congr rfl fun h₁ hh => ?_).le.trans hih
      have hx1 : h₁ x = v := (Finset.mem_filter.mp hh).2
      have hval : mkHashedOracle a H0 h₁ h₂ (a, x, opt) = val := by
        cases opt <;> simp [mkHashedOracle, val, hx1]
      simp [hx1, hv, hval]
  have hGpos : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos (α := G)
  have hcard0 : ((S.filter (· x = 0)).card : ℝ) = (S.card : ℝ) / Fintype.card G :=
    (eq_div_iff hGpos.ne').mpr (by exact_mod_cast card_fiber_update_eq seen z hx 0)
  have hsum_card :
      ∑ v ∈ Finset.univ.erase (0 : G), ((S.filter (· x = v)).card : ℝ) ≤ (S.card : ℝ) :=
    (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _).trans_eq <| by
      exact_mod_cast (Finset.card_eq_sum_card_fiberwise (f := fun h₁ : X → G => h₁ x)
        fun _ _ => Finset.mem_univ _).symm
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun h₁ => h₁ x) (fun _ _ => Finset.mem_univ _)]
  refine (Finset.sum_le_sum fun v _ => hfib v).trans ?_
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : G)), ite_eq_left rfl, hcard0]
  have hrest : ∑ v ∈ Finset.univ.erase (0 : G),
      (if v = 0 then (S.card : ℝ) / (Fintype.card G : ℝ)
       else ((S.filter (· x = v)).card : ℝ) * r) ≤ (S.card : ℝ) * r := by
    calc _ = (∑ v ∈ Finset.univ.erase (0 : G), ((S.filter (· x = v)).card : ℝ)) * r := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun v hv => by simp [(Finset.mem_erase.mp hv).1]
      _ ≤ (S.card : ℝ) * r := by gcongr
  have hqle : ((Q - 1 : ℕ) : ℝ) + 1 = (Q : ℝ) := by exact_mod_cast Nat.sub_add_cancel hposQ
  refine (add_le_add le_rfl hrest).trans_eq ?_
  dsimp only [r]
  rw [← hqle]
  ring

/-- Union bound over uniform `h1 : X -> G`: hitting `h1 x = 0` in `Q` queries has average
probability at most `Q / |G|` on any cylinder avoiding `0`. -/
public theorem sum_hitZeroProb_le [DecidableEq Salt]
    [Fintype X] [DecidableEq X] [Fintype G] [Nonempty G] [DecidableEq G] [Zero G]
    (a : Salt) (H0 : SaltedKhPrfHashedDomain Salt X G → G) (h₂ : X × G → G)
    (p : ProbOracleComp (fun _ : SaltedKhPrfHashedDomain Salt X G => G) Bool) :
    ∀ {Q : ℕ} (_hp : p.IsQueryBounded Q) (seen : Finset X) (z : X → G)
      (_hz : ∀ x ∈ seen, z x ≠ 0),
      ∑ h₁ ∈ Finset.univ.filter (fun h₁ : X → G => ∀ y ∈ seen, h₁ y = z y),
        hitZeroProb a H0 h₂ h₁ p ≤
        ((Finset.univ.filter fun h₁ : X → G => ∀ y ∈ seen, h₁ y = z y).card : ℝ) *
          ((Q : ℝ) / (Fintype.card G : ℝ)) := by
  induction p using ProbOracleComp.induction with
  | pure b =>
    intro Q _ seen z _
    simp_rw [hitZeroProb_pure, Finset.sum_const_zero]
    positivity
  | sample_bind n cont ih =>
    intro Q hp seen z hz
    have hQ : ∀ v : Fin (n + 1), (cont v).IsQueryBounded Q :=
      (OracleComp.IsCostBounded.liftBind_iff.mp
        (show OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1))
            (PFunctor.FreeM.liftBind (Sum.inl n) cont) Q by
          have hp' : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1))
              (sample (ProbComp.unifFin n) >>= cont) Q := hp
          rwa [ProbOracleComp.sample_unifFin n] at hp')).2
    simp_rw [hitZeroProb_sample_bind, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ => ih v (hQ v) seen z hz)
      (by positivity)).trans_eq (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          inv_mul_cancel_left₀ (by positivity)])
  | query_bind d cont ih =>
    intro Q hp seen z hz
    rcases d with ⟨a', x, opt⟩
    obtain ⟨hposQ, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hp
    simp_rw [hitZeroProb_step]
    by_cases hnew : a' = a ∧ x ∉ seen
    · obtain ⟨rfl, hx⟩ := hnew
      exact sum_hitZeroProb_new_le a' H0 h₂ x opt cont hposQ seen z hx hz
        fun v s' z' hz' => ih v (hcont v) s' z' hz'
    · let val : G := match opt with
        | none => if a' = a then z x else H0 (a', x, none)
        | some y => if a' = a then h₂ (x, y) else H0 (a', x, some y)
      refine (Finset.sum_congr rfl fun h₁ hh => ?_).le.trans
        ((ih val (hcont val) seen z hz).trans (by gcongr; exact_mod_cast Nat.sub_le Q 1))
      have hnot : ¬ (a' = a ∧ h₁ x = 0) := fun ⟨ha', hx0⟩ => by
        have hxs : x ∈ seen := by_contra fun hn => hnew ⟨ha', hn⟩
        exact hz x hxs (((Finset.mem_filter.mp hh).2 x hxs).symm.trans hx0)
      have hval : mkHashedOracle a H0 h₁ h₂ (a', x, opt) = val := by
        cases opt with
        | none =>
          by_cases ha' : a' = a
          · have hxs : x ∈ seen := by_contra fun hn => hnew ⟨ha', hn⟩
            simp [mkHashedOracle, val, ha', (Finset.mem_filter.mp hh).2 x hxs]
          · simp [mkHashedOracle, val, ha']
        | some _ => simp [mkHashedOracle, val]
      simp [hnot, hval]

/-! ### Predicate-Hit Extraction via `Oracle.Latch` and `SimulateState` -/

private theorem latch_eq_sum_log {D R : Type} (H : D → R) (bad : D → R → Bool)
    (p : ProbOracleComp (fun _ : D => R) Bool) :
    ((ProbOracleComp.runWith (latchHandler (fun d => PMF.pure (H d)) bad) p
      false).toOuterMeasure {z | z.2 = true}).toReal =
    ∑' z, (ProbComp.eval (p.runLog fun d => pure (H d)) z).toReal *
      if z.2.any (fun e => bad e.1 e.2) then (1 : ℝ) else 0 := by
  let μ := ProbComp.eval (p.runLog fun d => pure (H d))
  have hr := runWith_latchHandler_eq_eval_runLog (fun d => pure (H d)) bad p
  simp only [ProbComp.eval_pure] at hr
  rw [hr, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply,
    ENNReal.tsum_toReal_eq fun z => ne_top_of_le_ne_top ENNReal.one_ne_top
      ((Set.indicator_le_self _ _ z).trans (μ.coe_le_one z))]
  refine tsum_congr fun z => ?_
  by_cases hb : z.2.any (fun e => bad e.1 e.2) = true
  · rw [Set.indicator_of_mem (show z.2.any (fun e => bad e.1 e.2) = true from hb),
      ite_eq_left hb, mul_one]
  · rw [Set.indicator_of_notMem (show ¬ z.2.any (fun e => bad e.1 e.2) = true from hb),
      ENNReal.toReal_zero, ite_eq_right hb, mul_zero]

private def cdhHitEntry {q : ℕ} [Fact q.Prime] [DecidableEq Salt] [DecidableEq G]
    [AddCommGroup G] [Module (ZMod q) G]
    (a : Salt) (r : X → ZMod q) (target : G) :
    Option (SaltedKhPrfHashedDomain Salt X G × G) → Bool
  | some ((a', x, some w), _) => decide (a' = a ∧ r x ≠ 0 ∧ (r x)⁻¹ • w = target)
  | _ => false

private theorem predHit_pt_le {q : ℕ} [Fact q.Prime]
    [DecidableEq Salt] [DecidableEq G] [AddCommGroup G] [Module (ZMod q) G]
    {m T : ℕ} {g : G} (a : Salt) (α β : ZMod q) (r : X → ZMod q)
    (z : Bool × List (SaltedKhPrfHashedDomain Salt X G × G))
    (hlen : z.2.length ≤ (m + 1) * T) :
    (if z.2.any (fun e => decide (e.1.1 = a ∧ e.1.2.2 = some (α • (r e.1.2.1 • (β • g)))))
      then (1 : ℝ) else 0) ≤
    (if z.2.any (fun e => decide (e.1.1 = a ∧ r e.1.2.1 • (β • g) = 0))
      then (1 : ℝ) else 0) +
    ∑ idx : Fin ((m + 1) * T),
      if cdhHitEntry a r ((α * β) • g) z.2[idx.val]? then (1 : ℝ) else 0 := by
  have hterm_nn (idx : Fin ((m + 1) * T)) :
      (0 : ℝ) ≤ if cdhHitEntry a r ((α * β) • g) z.2[idx.val]? then 1 else 0 := by
    split_ifs <;> norm_num
  by_cases hhit : z.2.any (fun e =>
      decide (e.1.1 = a ∧ e.1.2.2 = some (α • (r e.1.2.1 • (β • g))))) = true
  · by_cases hz0 : z.2.any (fun e => decide (e.1.1 = a ∧ r e.1.2.1 • (β • g) = 0)) = true
    · simp only [hhit, hz0, ↓reduceIte]
      linarith [Finset.sum_nonneg (s := Finset.univ) fun idx _ => hterm_nn idx]
    · simp only [hhit, hz0, Bool.false_eq_true, ↓reduceIte, zero_add]
      obtain ⟨⟨⟨a', x, opt⟩, rep⟩, he, hcond⟩ := List.any_eq_true.mp hhit
      obtain ⟨rfl, hw⟩ := decide_eq_true_eq.mp hcond
      dsimp only at hw
      have hrx0 : r x ≠ 0 := fun hr0 =>
        hz0 (List.any_eq_true.mpr ⟨((a', x, opt), rep), he, by simp [hr0]⟩)
      obtain ⟨i, hi, hget⟩ := List.getElem_of_mem he
      let idx : Fin ((m + 1) * T) := ⟨i, lt_of_lt_of_le hi hlen⟩
      have hwin : (r x)⁻¹ • (α • (r x • (β • g))) = (α * β) • g := by
        rw [smul_smul, smul_smul, smul_smul]
        congr 1
        calc (r x)⁻¹ * α * r x * β = α * β * ((r x)⁻¹ * r x) := by ring
          _ = α * β := by rw [inv_mul_cancel₀ hrx0, mul_one]
      have hval : (if cdhHitEntry a' r ((α * β) • g) z.2[idx.val]? then (1 : ℝ) else 0) = 1 := by
        have hget' : z.2[idx.val] = ((a', x, opt), rep) := hget
        rw [List.getElem?_eq_getElem hi, hget', hw]
        simp [cdhHitEntry, hrx0, hwin]
      exact hval.symm.trans_le
        (Finset.single_le_sum (fun j _ => hterm_nn j) (Finset.mem_univ idx))
  · simp only [hhit, Bool.false_eq_true, ↓reduceIte]
    exact add_nonneg (by split_ifs <;> norm_num) (Finset.sum_nonneg fun idx _ => hterm_nn idx)

private theorem summable_toReal_mul_of_le_one {α : Type} (μ : PMF α) (f : α → ℝ)
    (h0 : ∀ z, 0 ≤ f z) (h1 : ∀ z, f z ≤ 1) : Summable fun z => (μ z).toReal * f z :=
  (Probability.PMF.summable_toReal μ).of_nonneg_of_le
    (fun z => mul_nonneg ENNReal.toReal_nonneg (h0 z))
    (fun z => mul_le_of_le_one_right ENNReal.toReal_nonneg (h1 z))

/-- Decompose the probability of querying `(a, x, some (alpha * r x * beta * g))` into the
zero-hash event plus `((m + 1) * T)` times the random-index CDH extraction probability. -/
public theorem predHit_le_zero_add_cdh {q : ℕ} {State : Type} [Fact q.Prime]
    [DecidableEq Salt] [DecidableEq G] [AddCommGroup G] [Module (ZMod q) G]
    {m T : ℕ} (hQ : 0 < (m + 1) * T) {g : G} (a : Salt)
    (H0 : SaltedKhPrfHashedDomain Salt X G → G) (h₂ : X × G → G) (f : X → G)
    (α β : ZMod q) (r : X → ZMod q)
    {B : SaltedKhPrfHashedOnline Salt X G State} (hB : ∀ c, (B c).IsQueryBounded T) :
    haveI : Nonempty (Fin ((m + 1) * T)) := ⟨⟨0, hQ⟩⟩
    predHitProb (mkHashedOracle a H0 (fun x => r x • (β • g)) h₂)
      (fun | (a', x, opt) => decide (a' = a ∧ opt = some (α • (r x • (β • g)))))
      (saltedKhPrfHashedTableLoop a f B m none) ≤
    hitZeroProb a H0 h₂ (fun x => r x • (β • g)) (saltedKhPrfHashedTableLoop a f B m none) +
      (((m + 1) * T : ℕ) : ℝ) * Pr[(do
        let idx ← ($ᵗ Fin ((m + 1) * T))
        let (_, log) ← (simulateState logHandler
          (saltedKhPrfHashedTableLoop a f B m none)).run []
          |>.run fun p => pure (mkHashedOracle a H0 (fun x => r x • (β • g)) h₂ p)
        return match log[idx.val]? with
          | some ((a', x, some w), _) =>
            decide (a' = a ∧ r x ≠ 0 ∧ (r x)⁻¹ • w = (α * β) • g)
          | _ => false)] := by
  have : Nonempty (Fin ((m + 1) * T)) := ⟨⟨0, hQ⟩⟩
  let p := saltedKhPrfHashedTableLoop a f B m none
  let H := mkHashedOracle a H0 (fun x => r x • (β • g)) h₂
  let μ := ProbComp.eval (p.runLog fun d => pure (H d))
  let cdhTerm (idx : Fin ((m + 1) * T))
      (z : Bool × List (SaltedKhPrfHashedDomain Salt X G × G)) : ℝ :=
    if cdhHitEntry a r ((α * β) • g) z.2[idx.val]? then 1 else 0
  have hterm_le (idx : Fin ((m + 1) * T)) z : 0 ≤ cdhTerm idx z ∧ cdhTerm idx z ≤ 1 := by
    cases h : cdhHitEntry a r ((α * β) • g) z.2[idx.val]? <;> simp [cdhTerm, h]
  have hlog (idx : Fin ((m + 1) * T)) : Pr[(do
        let (_, log) ← (simulateState logHandler p).run [] |>.run fun d => pure (H d)
        return cdhHitEntry a r ((α * β) • g) log[idx.val]?)] =
      ∑' z, (μ z).toReal * cdhTerm idx z := by
    rw [show Pr[_] = _ from rfl, ProbComp.eval_bind, Probability.PMF.bind_apply_toReal_tsum,
      run_simulateState_log p (fun d => pure (H d))]
    refine tsum_congr fun z => ?_
    by_cases h : cdhHitEntry a r ((α * β) • g) z.2[idx.val]? <;> simp [cdhTerm, μ, h]
  have hcdh : (((m + 1) * T : ℕ) : ℝ) * Pr[(do
        let idx ← ($ᵗ Fin ((m + 1) * T))
        let (_, log) ← (simulateState logHandler p).run [] |>.run fun d => pure (H d)
        return match log[idx.val]? with
          | some ((a', x, some w), _) => decide (a' = a ∧ r x ≠ 0 ∧ (r x)⁻¹ • w = (α * β) • g)
          | _ => false)] = ∑' z, (μ z).toReal * ∑ idx, cdhTerm idx z := by
    have hmatch (log : List (SaltedKhPrfHashedDomain Salt X G × G)) (idx : Fin ((m + 1) * T)) :
        (match log[idx.val]? with
          | some ((a', x, some w), _) => decide (a' = a ∧ r x ≠ 0 ∧ (r x)⁻¹ • w = (α * β) • g)
          | _ => false) = cdhHitEntry a r ((α * β) • g) log[idx.val]? := by
      cases log[idx.val]? with | none => rfl | some e => rcases e with ⟨⟨_, _, _ | _⟩, _⟩ <;> rfl
    simp_rw [hmatch, ProbComp.probability_bind, ProbComp.eval_uniform,
      Probability.PMF.uniformOfFintype_apply_toReal, hlog, ← Finset.mul_sum, ← mul_assoc,
      Fintype.card_fin]
    rw [mul_inv_cancel₀ (by exact_mod_cast hQ.ne'), one_mul, ← Summable.tsum_finsetSum fun idx _ =>
      summable_toReal_mul_of_le_one μ _ (fun z => (hterm_le idx z).1) (fun z => (hterm_le idx z).2)]
    exact tsum_congr fun _ => by simp_rw [Finset.mul_sum]
  rw [predHitProb, hitZeroProb, predHitProb, latch_eq_sum_log H _ p, latch_eq_sum_log H _ p]
  refine le_trans ?_ (add_le_add le_rfl (le_of_eq hcdh.symm))
  have hs1 := summable_toReal_mul_of_le_one μ (fun z => if z.2.any (fun e =>
    decide (e.1.1 = a ∧ r e.1.2.1 • (β • g) = 0)) then 1 else 0)
    (fun _ => by split_ifs <;> norm_num) (fun _ => by split_ifs <;> norm_num)
  have hs2 : Summable fun z => (μ z).toReal * ∑ idx, cdhTerm idx z :=
    ((Probability.PMF.summable_toReal μ).mul_right (((m + 1) * T : ℕ) : ℝ)).of_nonneg_of_le
      (fun z => mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun i _ => (hterm_le i z).1))
      (fun z => mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun i _ =>
        (hterm_le i z).2).trans_eq (by simp [Fintype.card_fin])) ENNReal.toReal_nonneg)
  rw [← hs1.tsum_add hs2]
  refine Summable.tsum_le_tsum (fun z => ?_)
    (summable_toReal_mul_of_le_one μ _ (fun _ => by split_ifs <;> norm_num)
      (fun _ => by split_ifs <;> norm_num)) (hs1.add hs2)
  by_cases hz : z ∈ μ.support
  · exact (mul_le_mul_of_nonneg_left
      (predHit_pt_le (g := g) a α β r z
        ((isQueryBounded_hashedTableLoop a f hB m none).length_runLog_le _ z hz))
      ENNReal.toReal_nonneg).trans_eq (mul_add _ _ _)
  · rw [(μ.apply_eq_zero_iff z).mpr hz]
    simp

/-- Inner `patchH2` distinguishing bound at `(alpha, beta)` via `sum_hitZeroProb_le` and
`predHit_le_zero_add_cdh`. -/
public theorem hashed_patchH2_adv_le {q : ℕ} {State : Type} [Fact q.Prime]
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
    (if β = 0 then (1 : ℝ) else 0) + (((m + 1) * T : ℕ) : ℝ) / (Fintype.card G : ℝ) +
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
      (le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity))
  · simp only [hβ, ↓reduceIte, zero_add]
    have hbij_β : Function.Bijective fun c : ZMod q => c • (β • g) := by
      rw [show (fun c : ZMod q => c • (β • g)) = (fun k : ZMod q => k • g) ∘ (· * β) from
        funext fun c => (mul_smul c β g).symm]
      exact hg.comp (Equiv.mulRight₀ β hβ).bijective
    let e : (X → ZMod q) ≃ (X → G) := Equiv.arrowCongr (Equiv.refl X) (Equiv.ofBijective _ hbij_β)
    have hreind (φ : (X → G) → ℝ) :
        ∑ h₁ : X → G, (uniformOracle X G h₁).toReal * φ h₁ =
        ∑ r : X → ZMod q, (uniformOracle X (ZMod q) r).toReal * φ (fun x => r x • (β • g)) := by
      simp_rw [uniformOracle, Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_congr e,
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
        refine abs_run_agree_sub_le _ _ _ (fun ⟨a', x, opt⟩ hd => ?_) _
        cases opt <;> by_cases h : a' = a <;> simp_all [mkHashedOracle, patchH2]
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
      _ = (∑ r, (uniformOracle X (ZMod q) r).toReal * _) + (((m + 1) * T : ℕ) : ℝ) *
            ∑ r, (uniformOracle X (ZMod q) r).toReal * _ := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]
      _ ≤ _ := add_le_add hzero le_rfl

end Helpers

end Cslib.Crypto.AIROM.SaltedKeyHomPRF.Internal
