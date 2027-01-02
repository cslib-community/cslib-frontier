/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedRingCT.BalanceDefs
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Inductive Unqueried-Step Bound for Salted RingCT MLSAG

Proves `Internal.prob_unqueried_le`: the probability that an MLSAG ring walk over `n` steps closes
at `sigma.c0` while leaving at least one challenge step outside a known set `S` is at most
`n * (S.card + n) / q`.
-/

namespace Cslib.Crypto.AIROM.SaltedRingCT.Internal

open Cslib.Probability
open scoped ENNReal

section Unqueried

variable {q n k : ℕ} {Salt G M : Type} [AddCommGroup G] [Module (ZMod q) G]

private noncomputable def unqueriedBound (q s : ℕ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1 / (q : ℝ)
  | r + 2 => ((s + 1 : ℕ) : ℝ) / (q : ℝ) + unqueriedBound q (s + 1) (r + 1)

private theorem unqueriedBound_nonneg (q s r : ℕ) : 0 ≤ unqueriedBound q s r := by
  induction r generalizing s with
  | zero => simp [unqueriedBound]
  | succ m ih =>
    cases m with
    | zero =>
      simp only [unqueriedBound]
      positivity
    | succ _ =>
      simp only [unqueriedBound]
      positivity [ih (s + 1)]

private theorem unqueriedBound_le (q s n : ℕ) :
    unqueriedBound q s n ≤ ((n * (s + n) : ℕ) : ℝ) / (q : ℝ) := by
  induction n generalizing s with
  | zero => simp [unqueriedBound]
  | succ n ih =>
    cases n with
    | zero =>
      simp only [unqueriedBound]
      have h1 : (1 : ℝ) ≤ ((1 * (s + 1) : ℕ) : ℝ) := by
        rw [one_mul]
        exact_mod_cast Nat.succ_pos s
      exact div_le_div_of_nonneg_right h1 (Nat.cast_nonneg q)
    | succ r =>
      have hcalc : (s + 1) + (r + 1) * ((s + 1) + (r + 1)) ≤ (r + 2) * (s + (r + 2)) := by
        nlinarith
      calc unqueriedBound q s (r + 2)
          ≤ ((s + 1 : ℕ) : ℝ) / (q : ℝ) + (((r + 1) * ((s + 1) + (r + 1)) : ℕ) : ℝ) / (q : ℝ) :=
            add_le_add le_rfl (ih (s + 1))
        _ = (((s + 1) + (r + 1) * ((s + 1) + (r + 1)) : ℕ) : ℝ) / (q : ℝ) := by
            rw [← add_div, ← Nat.cast_add]
        _ ≤ (((r + 2) * (s + (r + 2)) : ℕ) : ℝ) / (q : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hcalc) (Nat.cast_nonneg q)

private theorem unqueriedBound_mono_rem (q s : ℕ) :
    ∀ {r : ℕ}, unqueriedBound q s r ≤ unqueriedBound q s (r + 1)
  | 0 => by simp [unqueriedBound]
  | 1 => by
    simp only [unqueriedBound]
    linarith [show (0 : ℝ) ≤ ((s + 1 : ℕ) : ℝ) / (q : ℝ) by positivity]
  | _ + 2 => add_le_add le_rfl (unqueriedBound_mono_rem q (s + 1))

/-- Challenge context at ring index `idx` with challenge scalar `c`. -/
@[expose] public def unqStepCtx (g h : G) (hp : G → G) (tx : RingCTTx G M q n k)
    (σ : RingCTSig Salt G q n) (idx : Fin n) (c : ZMod q) : RingCTChalInput G M q n k :=
  ⟨tx, σ.keyImage, σ.sKey idx • g + c • (tx.ring idx).pk,
    σ.sKey idx • hp (tx.ring idx).pk + c • σ.keyImage,
    σ.sBal idx • h + c • balanceDiff g tx idx⟩

private theorem card_filter_hit_set_le [Fact q.Prime] [DecidableEq G] [DecidableEq M]
    {S : Finset (RingCTChalInput G M q n k)} (g h : G) (hp : G → G)
    (tx : RingCTTx G M q n k) (σ : RingCTSig Salt G q n) (idx : Fin n)
    (hpk : (tx.ring idx).pk ≠ 0) :
    (Finset.univ.filter fun y : ZMod q => unqStepCtx g h hp tx σ idx y ∈ S).card ≤ S.card := by
  have hfinj : Function.Injective (unqStepCtx g h hp tx σ idx) := fun _ _ heq =>
    smul_injective_of_ne_zero hpk (add_left_cancel (congrArg RingCTChalInput.lKey heq))
  calc (Finset.univ.filter fun y => unqStepCtx g h hp tx σ idx y ∈ S).card
      = ((Finset.univ.filter fun y => unqStepCtx g h hp tx σ idx y ∈ S).image
          (unqStepCtx g h hp tx σ idx)).card :=
        (Finset.card_image_of_injective _ hfinj).symm
    _ ≤ S.card := Finset.card_le_card fun _ hx => by
        obtain ⟨_, hy, rfl⟩ := Finset.mem_image.mp hx
        exact (Finset.mem_filter.mp hy).2

/-- Event that walking `rem` steps from `j` closes at `sigma.c0` while leaving at least one step
outside `S`. -/
@[expose] public def unqueriedEvent [DecidableEq G] [DecidableEq M] [NeZero n]
    (g h : G) (hp : G → G) (tx : RingCTTx G M q n k) (σ : RingCTSig Salt G q n)
    (S : Finset (RingCTChalInput G M q n k)) (j rem : ℕ) (hrem : j + rem = n)
    (c : ZMod q) (hc : RingCTChalInput G M q n k → ZMod q) : Bool :=
  decide (mlsagWalk g h (fun p => hp p.2) (fun p => hc p.2) σ.salt tx σ.keyImage
      σ.sKey σ.sBal (Fin.ofNat n j) c rem = σ.c0 ∧
    ∃ m : Fin rem,
      let idx : Fin n := ⟨j + m.val, by omega⟩
      let cm := mlsagWalk g h (fun p => hp p.2) (fun p => hc p.2) σ.salt tx σ.keyImage
        σ.sKey σ.sBal (Fin.ofNat n j) c m.val
      unqStepCtx g h hp tx σ idx cm ∉ S)

private theorem pmf_map_true_le_of_support {α : Type} (μ : PMF α) (p r : α → Bool)
    (h : ∀ x ∈ μ.support, p x = true → r x = true) :
    μ.map p true ≤ μ.map r true := by
  simp only [PMF.map_apply]
  refine tsum_le_tsum fun x => ?_
  by_cases hx : x ∈ μ.support
  · by_cases hp : p x = true
    · simp [hp, h x hx hp]
    · simp [hp]
  · have h0 : μ x = 0 := not_not.mp fun hnz => hx ((PMF.mem_support_iff _ _).mpr hnz)
    simp [h0]

omit [AddCommGroup G] [Module (ZMod q) G] in
private theorem toPMF_eq_bind_update_oracle [Fact q.Prime] [Fintype G] [DecidableEq G]
    [Fintype M] [DecidableEq M] {P : ℕ}
    (S : Finset (RingCTChalInput G M q n k)) (hSP : S.card ≤ P)
    (vals : RingCTChalInput G M q n k → ZMod q)
    {ctx : RingCTChalInput G M q n k} (hmem : ctx ∉ S) :
    (⟨S, hSP, vals⟩ : BitFixingOracle (RingCTChalInput G M q n k) (ZMod q) P).toPMF =
      (PMF.uniformOfFintype (ZMod q)).bind fun y =>
        (⟨insert ctx S, (Finset.card_insert_of_notMem hmem).le.trans (Nat.add_le_add_right hSP 1),
          Function.update vals ctx y⟩ :
          BitFixingOracle (RingCTChalInput G M q n k) (ZMod q) (P + 1)).toPMF := by
  ext hc
  rw [PMF.bind_apply, tsum_eq_single (hc ctx) (fun y hne => by
    have h0 : (⟨insert ctx S,
        (Finset.card_insert_of_notMem hmem).le.trans (Nat.add_le_add_right hSP 1),
        Function.update vals ctx y⟩ :
        BitFixingOracle (RingCTChalInput G M q n k) (ZMod q) (P + 1)).toPMF hc = 0 := by
      by_contra hnz
      have hall := (BitFixingOracle.mem_support_toPMF_iff _ hc).mp
        ((PMF.mem_support_iff _ _).mpr hnz)
      exact hne (by simpa using (hall ctx (Finset.mem_insert_self ctx S)).symm)
    simp [h0])]
  simp only [BitFixingOracle.toPMF_eq_pi, Probability.PMF.pi_apply, PMF.uniformOfFintype_apply]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ctx),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ctx)]
  simp only [hmem, ↓reduceIte, Finset.mem_insert_self, Function.update_self, PMF.pure_apply_self,
    one_mul, PMF.uniformOfFintype_apply]
  refine congrArg ((Fintype.card (ZMod q) : ℝ≥0∞)⁻¹ * ·) (Finset.prod_congr rfl fun x hx => ?_)
  have hne : x ≠ ctx := (Finset.mem_erase.mp hx).1
  simp [hne]

private theorem unqueried_shift_walk [NeZero n]
    (g h : G) (hp : G → G) (tx : RingCTTx G M q n k) (σ : RingCTSig Salt G q n)
    {j : ℕ} (hj : j < n) (c v : ZMod q) (hc : RingCTChalInput G M q n k → ZMod q)
    (hstep0 : hc (unqStepCtx g h hp tx σ ⟨j, hj⟩ c) = v) :
    ∀ t : ℕ,
      mlsagWalk g h (fun p => hp p.2) (fun p => hc p.2) σ.salt tx σ.keyImage
        σ.sKey σ.sBal (Fin.ofNat n j) c (t + 1) =
      mlsagWalk g h (fun p => hp p.2) (fun p => hc p.2) σ.salt tx σ.keyImage
        σ.sKey σ.sBal (Fin.ofNat n (j + 1)) v t
  | 0 => by
    have hjf : Fin.ofNat n j = ⟨j, hj⟩ := Fin.ext (Nat.mod_eq_of_lt hj)
    simp only [mlsagWalk, mlsagStep, hjf]
    simpa [unqStepCtx, balanceDiff] using hstep0
  | t + 1 => by
    have iht := unqueried_shift_walk g h hp tx σ hj c v hc hstep0 t
    have hidx : Fin.ofNat n j + Fin.ofNat n (t + 1) = Fin.ofNat n (j + 1) + Fin.ofNat n t := by
      apply Fin.ext
      simp only [Fin.val_add, Fin.val_ofNat]
      rw [← Nat.add_mod, ← Nat.add_mod, show j + (t + 1) = j + 1 + t by omega]
    rw [mlsagWalk, iht]
    change mlsagStep g h (fun p => hp p.2) (fun p => hc p.2) σ.salt tx σ.keyImage
        (tx.ring (Fin.ofNat n j + Fin.ofNat n (t + 1)))
        (σ.sKey (Fin.ofNat n j + Fin.ofNat n (t + 1)))
        (σ.sBal (Fin.ofNat n j + Fin.ofNat n (t + 1))) _ =
      mlsagStep g h (fun p => hp p.2) (fun p => hc p.2) σ.salt tx σ.keyImage
        (tx.ring (Fin.ofNat n (j + 1) + Fin.ofNat n t))
        (σ.sKey (Fin.ofNat n (j + 1) + Fin.ofNat n t))
        (σ.sBal (Fin.ofNat n (j + 1) + Fin.ofNat n t)) _
    rw [hidx]

omit [AddCommGroup G] [Module (ZMod q) G] in
private theorem bitFixing_toPMF_heq [Fact q.Prime] [Fintype G] [DecidableEq G]
    [Fintype M] [DecidableEq M] {P₁ P₂ : ℕ}
    (S : Finset (RingCTChalInput G M q n k)) (h1 : S.card ≤ P₁) (h2 : S.card ≤ P₂)
    (vals : RingCTChalInput G M q n k → ZMod q) :
    (⟨S, h1, vals⟩ : BitFixingOracle (RingCTChalInput G M q n k) (ZMod q) P₁).toPMF =
      (⟨S, h2, vals⟩ : BitFixingOracle (RingCTChalInput G M q n k) (ZMod q) P₂).toPMF := by
  ext hc
  simp [BitFixingOracle.toPMF_eq_pi]

private theorem prob_unqueried_not_mem_one [Fact q.Prime] [Fintype G] [DecidableEq G]
    [Fintype M] [DecidableEq M] [NeZero n] (g h : G) (hp : G → G)
    (tx : RingCTTx G M q n k) (σ : RingCTSig Salt G q n)
    {j : ℕ} (hrem : j + 1 = n)
    (S : Finset (RingCTChalInput G M q n k)) (vals : RingCTChalInput G M q n k → ZMod q)
    (c : ZMod q) (hmem : unqStepCtx g h hp tx σ ⟨j, by omega⟩ c ∉ S) :
    let O : BitFixingOracle (RingCTChalInput G M q n k) (ZMod q) S.card := ⟨S, le_rfl, vals⟩
    (O.toPMF.map (unqueriedEvent g h hp tx σ S j 1 hrem c) true).toReal ≤ 1 / (q : ℝ) := by
  intro O
  let ctx := unqStepCtx g h hp tx σ ⟨j, by omega⟩ c
  rw [show O.toPMF = _ from toPMF_eq_bind_update_oracle S le_rfl vals hmem]
  simp only [PMF.map_bind, PMF.bind_apply_toReal]
  rw [Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, ZMod.card]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg q)
  calc ∑ y : ZMod q, _
      ≤ ∑ y : ZMod q, if y = σ.c0 then (1 : ℝ) else 0 := Finset.sum_le_sum fun y _ => by
        by_cases hy : y = σ.c0
        · simp only [hy, ↓reduceIte]
          exact Probability.PMF.toReal_apply_le_one _ true
        · simp only [hy, ↓reduceIte]
          let O' : BitFixingOracle (RingCTChalInput G M q n k) (ZMod q) (S.card + 1) :=
            ⟨insert ctx S, (Finset.card_insert_of_notMem hmem).le, Function.update vals ctx y⟩
          have hle0 : O'.toPMF.map (unqueriedEvent g h hp tx σ S j 1 hrem c) true ≤
              O'.toPMF.map (fun _ => false) true :=
            pmf_map_true_le_of_support O'.toPMF _ _ fun hc hhc hev => by
              have hvy : hc ctx = y := by
                simpa [O'] using ((BitFixingOracle.mem_support_toPMF_iff O' hc).mp hhc)
                  ctx (Finset.mem_insert_self ctx S)
              have hjf : Fin.ofNat n j = ⟨j, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
              have hwalk : mlsagWalk g h (fun p => hp p.2) (fun p => hc p.2) σ.salt tx
                  σ.keyImage σ.sKey σ.sBal (Fin.ofNat n j) c 1 = y := by
                simp only [mlsagWalk, mlsagStep, hjf]
                simpa [ctx, unqStepCtx, balanceDiff] using hvy
              exact absurd (hwalk.symm.trans (of_decide_eq_true hev).1) hy
          have hzero : (O'.toPMF.map (unqueriedEvent g h hp tx σ S j 1 hrem c) true).toReal = 0 :=
            le_antisymm
              (by simpa [PMF.map_const] using ENNReal.toReal_mono (PMF.apply_ne_top _ _) hle0)
              ENNReal.toReal_nonneg
          exact hzero.le
    _ = 1 := by simp

private theorem prob_unqueried_step_not_mem [Fact q.Prime] [Fintype G] [DecidableEq G]
    [Fintype M] [DecidableEq M] [NeZero n] (g h : G) (hp : G → G)
    (tx : RingCTTx G M q n k) (σ : RingCTSig Salt G q n)
    (hpk : ∀ i : Fin n, (tx.ring i).pk ≠ 0) {r j : ℕ} (hrem : j + (r + 2) = n)
    (S : Finset (RingCTChalInput G M q n k)) (vals : RingCTChalInput G M q n k → ZMod q)
    (c : ZMod q) (hmem : unqStepCtx g h hp tx σ ⟨j, by omega⟩ c ∉ S)
    (ih : ∀ y, ((⟨insert (unqStepCtx g h hp tx σ ⟨j, by omega⟩ c) S, le_rfl,
        Function.update vals (unqStepCtx g h hp tx σ ⟨j, by omega⟩ c) y⟩ :
        BitFixingOracle (RingCTChalInput G M q n k) (ZMod q)
          (insert (unqStepCtx g h hp tx σ ⟨j, by omega⟩ c) S).card).toPMF.map
        (unqueriedEvent g h hp tx σ (insert (unqStepCtx g h hp tx σ ⟨j, by omega⟩ c) S)
          (j + 1) (r + 1) (by omega) y) true).toReal ≤
      unqueriedBound q (insert (unqStepCtx g h hp tx σ ⟨j, by omega⟩ c) S).card (r + 1)) :
    ((⟨S, le_rfl, vals⟩ : BitFixingOracle (RingCTChalInput G M q n k) (ZMod q) S.card).toPMF.map
      (unqueriedEvent g h hp tx σ S j (r + 2) hrem c) true).toReal ≤
      unqueriedBound q S.card (r + 2) := by
  let ctx := unqStepCtx g h hp tx σ ⟨j, by omega⟩ c
  let S' : Finset (RingCTChalInput G M q n k) := insert ctx S
  have hScard : S'.card = S.card + 1 := Finset.card_insert_of_notMem hmem
  let bad (y : ZMod q) : Prop := unqStepCtx g h hp tx σ ⟨j + 1, by omega⟩ y ∈ S'
  rw [toPMF_eq_bind_update_oracle S le_rfl vals hmem]
  simp only [PMF.map_bind, PMF.bind_apply_toReal]
  rw [Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, ZMod.card]
  have hcard := card_filter_hit_set_le (S := S') g h hp tx σ ⟨j + 1, by omega⟩ (hpk _)
  rw [hScard] at hcard
  have hpt (y : ZMod q) :
      ((⟨S', hScard.le, Function.update vals ctx y⟩ :
          BitFixingOracle (RingCTChalInput G M q n k) (ZMod q) (S.card + 1)).toPMF.map
        (unqueriedEvent g h hp tx σ S j (r + 2) hrem c) true).toReal ≤
      (if bad y then (1 : ℝ) else 0) + unqueriedBound q (S.card + 1) (r + 1) := by
    let O1 : BitFixingOracle (RingCTChalInput G M q n k) (ZMod q) (S.card + 1) :=
      ⟨S', hScard.le, Function.update vals ctx y⟩
    by_cases hby : bad y
    · simp only [hby, ↓reduceIte]
      linarith [Probability.PMF.toReal_apply_le_one
        (O1.toPMF.map (unqueriedEvent g h hp tx σ S j (r + 2) hrem c)) true,
        unqueriedBound_nonneg q (S.card + 1) (r + 1)]
    · simp only [hby, ↓reduceIte, zero_add]
      have hle := pmf_map_true_le_of_support O1.toPMF
        (unqueriedEvent g h hp tx σ S j (r + 2) hrem c)
        (unqueriedEvent g h hp tx σ S' (j + 1) (r + 1) (by omega) y) fun hc hhc hev => by
          have hvy : hc ctx = y := by
            have hm := ((BitFixingOracle.mem_support_toPMF_iff O1 hc).mp hhc)
              ctx (Finset.mem_insert_self ctx S)
            simpa [O1] using hm
          have hsh := unqueried_shift_walk g h hp tx σ (by omega) c y hc hvy
          have hj1 : Fin.ofNat n (j + 1) = ⟨j + 1, by omega⟩ :=
            Fin.ext (Nat.mod_eq_of_lt (by omega))
          exact decide_eq_true ⟨(hsh (r + 1)).symm.trans (of_decide_eq_true hev).1,
            ⟨0, Nat.succ_pos r⟩, by simpa [hj1, mlsagWalk, S', ctx, bad] using hby⟩
      have hiy := ih y
      rw [bitFixing_toPMF_heq S' le_rfl hScard.le (Function.update vals ctx y)] at hiy
      exact (ENNReal.toReal_mono (PMF.apply_ne_top _ _) hle).trans (hiy.trans_eq (by rw [hScard]))
  calc (∑ y : ZMod q, _) / (q : ℝ)
      ≤ (∑ y : ZMod q, ((if bad y then (1 : ℝ) else 0) +
          unqueriedBound q (S.card + 1) (r + 1))) / (q : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ => hpt y) (Nat.cast_nonneg q)
    _ = (((Finset.univ.filter bad).card : ℕ) : ℝ) / (q : ℝ) +
          unqueriedBound q (S.card + 1) (r + 1) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
          add_div, mul_div_cancel_left₀ _ (by exact_mod_cast (Fact.out : q.Prime).ne_zero)]
        simp
    _ ≤ ((S.card + 1 : ℕ) : ℝ) / (q : ℝ) + unqueriedBound q (S.card + 1) (r + 1) :=
        add_le_add (div_le_div_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg q)) le_rfl

private theorem prob_unqueried_from_le [Fact q.Prime] [Fintype G] [DecidableEq G]
    [Fintype M] [DecidableEq M] [NeZero n] (g h : G) (hp : G → G)
    (tx : RingCTTx G M q n k) (σ : RingCTSig Salt G q n)
    (hpk : ∀ i : Fin n, (tx.ring i).pk ≠ 0) :
    ∀ (rem j : ℕ) (hrem : j + rem = n)
      (S : Finset (RingCTChalInput G M q n k)) (vals : RingCTChalInput G M q n k → ZMod q)
      (c : ZMod q),
      let O : BitFixingOracle (RingCTChalInput G M q n k) (ZMod q) S.card := ⟨S, le_rfl, vals⟩
      (O.toPMF.map (unqueriedEvent g h hp tx σ S j rem hrem c) true).toReal ≤
        unqueriedBound q S.card rem
  | 0, _, _, _, _, _ => by simp [unqueriedEvent, unqueriedBound]
  | rem + 1, j, hrem, S, vals, c => by
    intro O
    let ctx := unqStepCtx g h hp tx σ ⟨j, by omega⟩ c
    by_cases hmem : ctx ∈ S
    · have hle := pmf_map_true_le_of_support O.toPMF
        (unqueriedEvent g h hp tx σ S j (rem + 1) hrem c)
        (unqueriedEvent g h hp tx σ S (j + 1) rem (by omega) (vals ctx)) fun hc hhc hev => by
          have hval : hc ctx = vals ctx :=
            ((BitFixingOracle.mem_support_toPMF_iff O hc).mp hhc) ctx hmem
          have hsh := unqueried_shift_walk g h hp tx σ (by omega) c (vals ctx) hc hval
          obtain ⟨hw, ⟨m, hm⟩, hnot⟩ := of_decide_eq_true hev
          cases m with
          | zero => exact absurd hmem (by simpa [ctx, mlsagWalk] using hnot)
          | succ m' =>
            refine decide_eq_true ⟨(hsh rem).symm.trans hw, ⟨m', by omega⟩, ?_⟩
            have hidx : (⟨j + 1 + m', by omega⟩ : Fin n) = ⟨j + (m' + 1), by omega⟩ :=
              Fin.ext (show j + 1 + m' = j + (m' + 1) by omega)
            dsimp only
            rw [hidx, ← hsh m']
            exact hnot
      exact (ENNReal.toReal_mono (PMF.apply_ne_top _ _) hle).trans
        ((prob_unqueried_from_le g h hp tx σ hpk rem (j + 1) (by omega) S vals (vals ctx)).trans
          (unqueriedBound_mono_rem q S.card))
    · cases rem with
      | zero => exact prob_unqueried_not_mem_one g h hp tx σ hrem S vals c hmem
      | succ r =>
        exact prob_unqueried_step_not_mem g h hp tx σ hpk hrem S vals c hmem fun y =>
          prob_unqueried_from_le g h hp tx σ hpk (r + 1) (j + 1) (by omega) _ _ y

/-- Closed upper bound on verifying an `n`-step MLSAG walk while leaving at least one challenge
step outside `S`. -/
public theorem prob_unqueried_le [Fact q.Prime] [Fintype G] [DecidableEq G]
    [Fintype M] [DecidableEq M] [NeZero n] (g h : G) (hp : G → G)
    (tx : RingCTTx G M q n k) (σ : RingCTSig Salt G q n)
    (hpk : ∀ i : Fin n, (tx.ring i).pk ≠ 0)
    (S : Finset (RingCTChalInput G M q n k)) (vals : RingCTChalInput G M q n k → ZMod q) :
    let O : BitFixingOracle (RingCTChalInput G M q n k) (ZMod q) S.card := ⟨S, le_rfl, vals⟩
    (O.toPMF.map (unqueriedEvent g h hp tx σ S 0 n (zero_add n) σ.c0) true).toReal ≤
      ((n * (S.card + n) : ℕ) : ℝ) / (q : ℝ) :=
  (prob_unqueried_from_le g h hp tx σ hpk n 0 (zero_add n) S vals σ.c0).trans
    (unqueriedBound_le q S.card n)

end Unqueried

end Cslib.Crypto.AIROM.SaltedRingCT.Internal
