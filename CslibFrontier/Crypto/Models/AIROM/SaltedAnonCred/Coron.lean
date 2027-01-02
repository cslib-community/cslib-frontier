/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedAnonCred.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Coron Static-Table Reparameterization and Coin Lower Bound for `SaltedAnonCred`

Pure algebraic and combinatorial lemmas supporting the Coron-style static-table planting step
of the `SaltedAnonCred` `BF-ROM` unforgeability reduction:

* Given a generator `g0 : G0` with `k |-> k * g0` bijective (`F -> G0`), a nonzero co-CDH target
  `target : NonZero G0`, and a coin assignment `coin : Attr -> Fin (2 * q + 1)`, the static hash
  table `coronHash g0 hg0_ne target coin rTbl` maps `attr` to `(rTbl attr) * target` when
  `coin attr = 0` and to `(rTbl attr) * g0` otherwise.
* Because scalar multiplication by `F^*` acts bijectively on `NonZero G0`, `coronHash` is a
  bijection `(Attr -> F^*) -> (Attr -> NonZero G0)` for every `(target, coin)`
  (`coronHash_bijective`), preserving the uniform distribution with zero distortion and complete
  independence from `coin`.
* For every target attribute `attr` outside a finite set `S` of size `<= 2 * q`, the fraction of
  coin assignments with `coin attr = 0` and `coin a != 0` on `S` is at least
  `1 / (3 * (2 * q + 1))` (`card_coron_goodCoin_ge`).

## Main definitions

* `Cslib.Crypto.AIROM.SaltedAnonCred.coronHash`: static Coron hash table into `NonZero G0`.

## Main results

* `Cslib.Crypto.AIROM.SaltedAnonCred.coronHash_bijective`: exact bijection for every
  `(target, coin)`.
* `Cslib.Crypto.AIROM.SaltedAnonCred.card_coron_goodCoin_ge`: combinatorial lower bound
  `|(Attr -> Fin (2 * q + 1))| <= 3 * (2 * q + 1) * |{coin | GoodCoin}|`.
-/

namespace Cslib.Crypto.AIROM.SaltedAnonCred

section CoronHash

variable {F G₀ Attr : Type} [Field F] [AddCommGroup G₀] [Module F G₀]

/-- Nonzero witness for `g0` from bijectivity of `k |-> k * g0`. -/
public theorem gen_ne_zero_of_bijective {g₀ : G₀}
    (hg₀ : Function.Bijective fun k : F => k • g₀) : g₀ ≠ 0 := by
  intro h0
  have h1 : (1 : F) • g₀ = (0 : F) • g₀ := by simp [h0]
  exact one_ne_zero (hg₀.1 h1)

/-- Static Coron hash table: plants `(rTbl attr) * target` when `coin attr = 0`, and
`(rTbl attr) * g0` otherwise. -/
@[expose] public def coronHash {q : ℕ} (g₀ : G₀) (hg₀ : g₀ ≠ 0) (target : NonZero G₀)
    (coin : Attr → Fin (2 * q + 1)) (rTbl : Attr → Fˣ) (attr : Attr) : NonZero G₀ :=
  if coin attr = 0 then
    ⟨(rTbl attr : F) • target.val, smul_ne_zero (rTbl attr).ne_zero target.property⟩
  else
    ⟨(rTbl attr : F) • g₀, smul_ne_zero (rTbl attr).ne_zero hg₀⟩

private theorem bijective_units_smul {g₀ : G₀}
    (hg₀ : Function.Bijective fun k : F => k • g₀) (h : NonZero G₀) :
    Function.Bijective (fun r : Fˣ =>
      (⟨(r : F) • h.val, smul_ne_zero r.ne_zero h.property⟩ : NonZero G₀)) := by
  obtain ⟨s, hs⟩ := hg₀.2 h.val
  dsimp only at hs
  have hs0 : s ≠ 0 := fun h0 => h.property (by rw [← hs, h0, zero_smul])
  constructor
  · intro r₁ r₂ heq
    have hval : (r₁ : F) • h.val = (r₂ : F) • h.val := congrArg Subtype.val heq
    have hsub : ((r₁ : F) - (r₂ : F)) • h.val = 0 := by
      rw [sub_smul, hval, sub_self]
    rcases smul_eq_zero.mp hsub with hc | hh
    · exact Units.ext (sub_eq_zero.mp hc)
    · exact False.elim (h.property hh)
  · intro y
    obtain ⟨t, ht⟩ := hg₀.2 y.val
    dsimp only at ht
    have ht0 : t ≠ 0 := fun h0 => y.property (by rw [← ht, h0, zero_smul])
    refine ⟨Units.mk0 (t * s⁻¹) (mul_ne_zero ht0 (inv_ne_zero hs0)), Subtype.ext ?_⟩
    dsimp only
    rw [Units.val_mk0, ← hs, ← mul_smul, mul_assoc, inv_mul_cancel₀ hs0, mul_one, ht]

/-- For every `(target, coin)`, `coronHash g0 hg0 target coin` is a bijection
`(Attr -> F^*) -> (Attr -> NonZero G0)`. -/
public theorem coronHash_bijective {q : ℕ} {g₀ : G₀}
    (hg₀ : Function.Bijective fun k : F => k • g₀) (target : NonZero G₀)
    (coin : Attr → Fin (2 * q + 1)) :
    Function.Bijective (coronHash (F := F) g₀ (gen_ne_zero_of_bijective hg₀) target coin) := by
  have hcoord (attr : Attr) : Function.Bijective (fun r : Fˣ =>
      if coin attr = 0 then
        (⟨(r : F) • target.val, smul_ne_zero r.ne_zero target.property⟩ : NonZero G₀)
      else ⟨(r : F) • g₀, smul_ne_zero r.ne_zero (gen_ne_zero_of_bijective hg₀)⟩) := by
    by_cases hc : coin attr = 0
    · simpa [hc] using bijective_units_smul hg₀ target
    · simpa [hc] using bijective_units_smul hg₀ ⟨g₀, gen_ne_zero_of_bijective hg₀⟩
  constructor
  · intro r₁ r₂ heq
    funext attr
    exact (hcoord attr).1 (congrFun heq attr)
  · intro f
    refine ⟨fun attr => Classical.choose ((hcoord attr).2 (f attr)), funext fun attr => ?_⟩
    exact Classical.choose_spec ((hcoord attr).2 (f attr))

/-- Reindexing a uniform attribute-base table `hIss : Attr -> NonZero G0` through the inverse of
`coronHash` is identically distributed to sampling independent uniform `(coin, rTbl)`. -/
public theorem eval_coron_reindex {F G₀ Attr α : Type} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G₀] [Module F G₀] [Fintype G₀] [DecidableEq G₀] [Nontrivial G₀]
    [Fintype Attr] [DecidableEq Attr] {q : ℕ} {g₀ : G₀}
    (hg₀ : Function.Bijective fun k : F => k • g₀) (target : NonZero G₀)
    (f : (Attr → Fin (2 * q + 1)) → (Attr → Fˣ) → ProbComp α) :
    ProbComp.eval (do
        let hIss ← ProbComp.uniform (Attr → NonZero G₀)
        let coin ← ProbComp.uniform (Attr → Fin (2 * q + 1))
        f coin ((Equiv.ofBijective _ (coronHash_bijective (q := q) hg₀ target coin)).symm hIss)) =
      ProbComp.eval (do
        let coin ← ProbComp.uniform (Attr → Fin (2 * q + 1))
        let rTbl ← ProbComp.uniform (Attr → Fˣ)
        f coin rTbl) := by
  simp only [ProbComp.eval_bind, ProbComp.eval_uniform]
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun coin => ?_)
  let e := Equiv.ofBijective _ (coronHash_bijective (q := q) hg₀ target coin)
  rw [← Cslib.Probability.PMF.uniformOfFintype_map_equiv e, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun rTbl => ?_)
  have hsymm : (Equiv.ofBijective _ (coronHash_bijective (q := q) hg₀ target coin)).symm
      (e rTbl) = rTbl := e.symm_apply_apply rTbl
  simp only [Function.comp_def, hsymm]

end CoronHash

/-! ### Coron Coin-Event Counting Lower Bound -/

section CoronCount

/-- Elementary exponential bound `1 / 3 <= (2 * q / (2 * q + 1)) ^ (2 * q)` for all `q : N`. -/
private theorem coron_pow_ge_inv_three (q : ℕ) :
    (1 : ℝ) / 3 ≤ ((2 * q : ℝ) / (2 * q + 1 : ℝ)) ^ (2 * q) := by
  cases q with
  | zero => norm_num
  | succ q' =>
    set m : ℕ := 2 * (q' + 1)
    have hm_pos : (0 : ℝ) < m := by positivity
    have h1 : (1 + 1 / (m : ℝ)) ≤ Real.exp (1 / (m : ℝ)) := by
      linarith [Real.add_one_le_exp (1 / (m : ℝ))]
    have hpow : (1 + 1 / (m : ℝ)) ^ m ≤ Real.exp 1 := by
      have h2 := pow_le_pow_left₀ (by positivity) h1 m
      have h3 : (Real.exp (1 / (m : ℝ))) ^ m = Real.exp 1 := by
        rw [← Real.exp_natCast_mul]
        congr 1
        field_simp [hm_pos.ne']
      exact h2.trans_eq h3
    have hexp3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have hratio : ((m : ℝ) / ((m : ℝ) + 1)) ^ m = ((1 + 1 / (m : ℝ)) ^ m)⁻¹ := by
      rw [← inv_pow]
      congr 1
      field_simp [hm_pos.ne']
    have hpos : (0 : ℝ) < (1 + 1 / (m : ℝ)) ^ m := by positivity
    have hcast : ((2 * (q' + 1) : ℕ) : ℝ) = (m : ℝ) := rfl
    have hEq : ((2 * ((q' : ℝ) + 1)) / (2 * ((q' : ℝ) + 1) + 1)) ^ (2 * (q' + 1)) =
        ((m : ℝ) / ((m : ℝ) + 1)) ^ m := by
      simp only [m]
      push_cast
      ring_nf
    rw [Nat.cast_add, Nat.cast_one, hEq, hratio, one_div]
    exact inv_anti₀ hpos (hpow.trans hexp3)

/-- Exact count of Coron coin tables `Attr -> Fin (2 * q + 1)` with `coin attr = 0` and
`coin a != 0` for all `a in S` (whenever `attr not in S`). -/
private theorem card_filter_goodCoin {Attr : Type} [Fintype Attr] [DecidableEq Attr]
    (q : ℕ) (attr : Attr) (S : Finset Attr) (hnot : attr ∉ S) :
    (Finset.univ.filter fun coin : Attr → Fin (2 * q + 1) =>
        coin attr = 0 ∧ ∀ a ∈ S, coin a ≠ 0).card =
      (2 * q) ^ S.card * (2 * q + 1) ^ (Fintype.card Attr - (S.card + 1)) := by
  let T : Finset Attr := insert attr S
  let pred (a : Attr) (v : Fin (2 * q + 1)) : Prop :=
    if a = attr then v = 0 else if a ∈ S then v ≠ 0 else True
  have : ∀ a v, Decidable (pred a v) := fun a v => by
    unfold pred
    infer_instance
  have hfilt : (Finset.univ.filter fun coin : Attr → Fin (2 * q + 1) =>
        coin attr = 0 ∧ ∀ a ∈ S, coin a ≠ 0) =
      Fintype.piFinset fun a : Attr => Finset.univ.filter (pred a) := by
    ext coin
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, pred]
    constructor
    · rintro ⟨h0, hS⟩ a
      by_cases ha : a = attr
      · simp [ha, h0]
      · by_cases hmem : a ∈ S
        · simp [ha, hmem, hS a hmem]
        · simp [ha, hmem]
    · intro h
      refine ⟨by simpa using h attr, fun a ha => ?_⟩
      have hne : a ≠ attr := fun heq => hnot (heq ▸ ha)
      simpa [hne, ha] using h a
  rw [hfilt, Fintype.card_piFinset]
  have hterm (a : Attr) : (Finset.univ.filter (pred a)).card =
      if a = attr then 1 else if a ∈ S then 2 * q else 2 * q + 1 := by
    by_cases ha : a = attr
    · subst ha
      simp [pred, Finset.filter_eq']
    · by_cases hmem : a ∈ S
      · simp only [pred, ha, ↓reduceIte, hmem]
        have hcompl := Finset.card_filter_add_card_filter_not (s := Finset.univ)
          (p := fun v : Fin (2 * q + 1) => v = 0)
        simp only [Finset.card_univ, Fintype.card_fin, Finset.filter_eq', Finset.mem_univ,
          ↓reduceIte, Finset.card_singleton, ← ne_eq] at hcompl
        omega
      · simp [pred, ha, hmem]
  simp_rw [hterm]
  rw [← Finset.prod_mul_prod_compl T]
  have hT : ∏ a ∈ T, (if a = attr then 1 else if a ∈ S then 2 * q else 2 * q + 1) =
      (2 * q) ^ S.card := by
    rw [Finset.prod_insert hnot, ite_eq_left rfl, one_mul, ← Finset.prod_const]
    exact Finset.prod_congr rfl fun a ha => by
      have hne : a ≠ attr := fun heq => hnot (heq ▸ ha)
      simp [hne, ha]
  have hTc : ∏ a ∈ Tᶜ, (if a = attr then 1 else if a ∈ S then 2 * q else 2 * q + 1) =
      (2 * q + 1) ^ (Fintype.card Attr - (S.card + 1)) := by
    rw [← Finset.card_insert_of_notMem hnot, ← Finset.card_compl, ← Finset.prod_const]
    exact Finset.prod_congr rfl fun a ha => by
      have hnotT : a ∉ T := Finset.mem_compl.mp ha
      simp [show a ≠ attr from fun h => hnotT (h ▸ Finset.mem_insert_self attr S),
        show a ∉ S from fun h => hnotT (Finset.mem_insert_of_mem h)]
  rw [hT, hTc]

/-- **Coron Good-Coin Combinatorial Lower Bound.** For every `attr not in S` with `S.card <= 2 * q`,
at least a `1 / (3 * (2 * q + 1))` fraction of all coin tables `Attr -> Fin (2 * q + 1)` satisfy
`coin attr = 0` and `coin a != 0` for all `a in S`. -/
public theorem card_coron_goodCoin_ge {Attr : Type} [Fintype Attr] [DecidableEq Attr]
    (q : ℕ) (attr : Attr) (S : Finset Attr) (hnot : attr ∉ S) (hcard : S.card ≤ 2 * q) :
    (Fintype.card (Attr → Fin (2 * q + 1)) : ℝ) ≤
      (3 * (2 * q + 1) : ℝ) *
        ((Finset.univ.filter fun coin : Attr → Fin (2 * q + 1) =>
          coin attr = 0 ∧ ∀ a ∈ S, coin a ≠ 0).card : ℝ) := by
  have hle : S.card + 1 ≤ Fintype.card Attr := by
    have := Finset.card_le_univ (insert attr S)
    rwa [Finset.card_insert_of_notMem hnot] at this
  have htot : (Fintype.card (Attr → Fin (2 * q + 1)) : ℝ) =
      ((2 * q + 1 : ℝ) ^ (S.card + 1)) * (2 * q + 1 : ℝ) ^ (Fintype.card Attr - (S.card + 1)) := by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ← pow_add, Nat.add_sub_of_le hle]
    push_cast
    rfl
  rw [card_filter_goodCoin q attr S hnot, htot]
  push_cast
  have hpow_le : ((2 * q : ℝ) / (2 * q + 1 : ℝ)) ^ (2 * q) ≤
      ((2 * q : ℝ) / (2 * q + 1 : ℝ)) ^ S.card :=
    pow_le_pow_of_le_one (by positivity)
      (div_le_one_of_le₀ (by linarith) (by positivity)) hcard
  have hge3 : (1 : ℝ) / 3 ≤ ((2 * q : ℝ) / (2 * q + 1 : ℝ)) ^ S.card :=
    (coron_pow_ge_inv_three q).trans hpow_le
  have hpos1 : (0 : ℝ) < (2 * q + 1 : ℝ) ^ S.card := by positivity
  rw [div_pow, le_div_iff₀ hpos1] at hge3
  have h3 : (2 * q + 1 : ℝ) ^ S.card ≤ 3 * (2 * q : ℝ) ^ S.card := by linarith
  have hmul := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ 2 * q + 1))
    (by positivity : (0 : ℝ) ≤ (2 * q + 1 : ℝ) ^ (Fintype.card Attr - (S.card + 1)))
  rw [pow_succ]
  linarith

end CoronCount

end Cslib.Crypto.AIROM.SaltedAnonCred
