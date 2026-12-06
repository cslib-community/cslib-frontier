/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.OneWay.CondEPPRG
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PolyTime.Init

/-!
# Concrete security for conditional entropy-preserving PRGs

Resource-indexed concrete counterparts of conditional entropy-preserving PRGs from
`CslibFrontier.Crypto.Computational.OneWay.CondEPPRG`, expressed with
`Cslib.Crypto.Game.IndistinguishableWithin` over `condEPPRGRealGame` and `condEPPRGIdealGame` and
arbitrary caller-supplied resource predicates:

* concrete-to-asymptotic recovery (`condEPPRG_of_indistinguishableWithin`) of `CondEPPRG` along
  polynomial resource schedules;
* `headZeroDistinguisher` (`isPPT_headZeroDistinguisher`), exact distinguishing advantage `1 / 2`
  (`advantage_condEPPRG_headZeroDistinguisher_eq_half`), concrete and asymptotic breaks
  (`not_indistinguishableWithin_condEPPRG_of_head_false`, `not_condEPPRG_of_head_false`), and
  opposite-head ensemble separation (`not_indistinguishableWithin_condEPPRG_oppositeHead`).

Because `headZeroDistinguisher` inspects `y.headD true`, `y.headD true = false` requires `y` to be
nonempty and start with `false`, whereas `y.headD true = true` admits outputs starting with `true`
as well as empty outputs `[]`.

One-way recovery, `regularityBucket` inversion bounds, `blindImageGame`, and inversion witnesses
are deferred to a separate follow-up PR under `#4088` and `#11047`.

## Main definitions

* `Cslib.Crypto.headZeroDistinguisher`: certified uniform strict-PPT concrete distinguisher testing
  `y.headD true = false`.

## Main results

* `Cslib.Crypto.condEPPRG_of_indistinguishableWithin`: recover asymptotic `CondEPPRG` from concrete
  `Game.IndistinguishableWithin` security along polynomial resource schedules.
* `Cslib.Crypto.advantage_condEPPRG_headZeroDistinguisher_eq_half`: exact distinguishing advantage
  `1 / 2` between `condEPPRGRealGame` and `condEPPRGIdealGame`.
* `Cslib.Crypto.not_indistinguishableWithin_condEPPRG_of_head_false`,
  `Cslib.Crypto.not_condEPPRG_of_head_false`,
  `Cslib.Crypto.not_indistinguishableWithin_condEPPRG_oppositeHead`: concrete and asymptotic
  leading-bit breaks.
-/

public section

namespace Cslib.Crypto

open Filter Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Concrete-to-asymptotic `CondEPPRG` recovery -/

/-- Recover asymptotic `CondEPPRG G μ γ α` from concrete `Game.IndistinguishableWithin` over an
arbitrary resource predicate `Within` along schedules achieving the `μ` advantage bound. -/
theorem condEPPRG_of_indistinguishableWithin {G : List Bool → List Bool} {μ : ℕ → ℝ} {γ α : ℕ}
    {E : ∀ n, Finset (BitString n)} {hE : ∀ n, (E n).Nonempty}
    {Resource : Type*} {Within : ℕ → Resource → Distinguisher → Prop}
    {ε : ℕ → Resource → ℝ≥0} (PolyResource : (ℕ → Resource) → Prop)
    (hG : ComputableInPolyTime G encBits encBits)
    (hlen : ∀ z : List Bool, (G z).length = z.length + γ * Nat.log 2 z.length)
    (hsec : Game.IndistinguishableWithin (condEPPRGRealGame G E hE)
      (condEPPRGIdealGame γ) Within ε)
    (hsched : ∀ adversary : Distinguisher, IsPPT encBool adversary →
      ∃ r : ℕ → Resource, PolyResource r ∧ ∀ n, Within n (r n) adversary)
    (hbound : ∀ r : ℕ → Resource, PolyResource r → ∀ᶠ n : ℕ in atTop, (ε n (r n) : ℝ) ≤ μ n)
    (hent : ∀ᶠ n : ℕ in atTop, (n : ℝ) - (α : ℝ) * (Nat.log 2 n : ℝ) ≤
      PMF.entropy ((PMF.uniformOfFinset (E n) (hE n)).map fun x =>
        BitString.ofList (n + γ * Nat.log 2 n) (G (List.ofFn x)))) :
    CondEPPRG G μ γ α := by
  refine ⟨hG, hlen, E, hE, fun adversary hadv => ?_, hent⟩
  obtain ⟨r, hr, hwithin⟩ := hsched adversary hadv
  filter_upwards [hbound r hr] with n hn
  exact (NNReal.coe_le_coe.mpr (hsec n (r n) adversary (hwithin n))).trans hn

/-! ### Exact concrete leading-bit distinguishing attacks -/

/-- Efficient distinguisher accepting iff `y.headD true = false` (equivalently, `y` is nonempty
and its first bit is `false`; empty outputs default to `true` and are rejected). -/
@[expose] def headZeroDistinguisher : Distinguisher :=
  fun _ y => pure (decide (y.headD true = false))

/-- `headZeroDistinguisher` is uniformly strict PPT on `encBool`. -/
@[program_certificate]
theorem isPPT_headZeroDistinguisher : IsPPT encBool headZeroDistinguisher := by
  have hs := ComputableInPolyTime.snd encUnary encBits
  have hhead : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.headD true)
      (encProd encUnary encBits) encBool :=
    (ComputableInPolyTime.headD (encA := encBool) (encL := encList encBool) true).comp
      (ComputableInPolyTime.bitsToList.comp hs)
  exact (hhead.decide_eq' (.const false)).isPPTOn

private theorem ideal_headZeroDistinguisher_pmf {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    ((BitString.uniformList m).bind fun y => ProbComp.eval (headZeroDistinguisher n y)) true =
      (2 : ℝ≥0∞)⁻¹ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [BitString.uniformList_succ, PMF.bind_bind]
  have hstep (bit : Bool) :
      (((BitString.uniformList k).map (List.cons bit)).bind fun y =>
        ProbComp.eval (headZeroDistinguisher n y)) = PMF.pure (decide (bit = false)) := by
    rw [PMF.bind_map]
    simp only [Function.comp_def, headZeroDistinguisher, ProbComp.eval_pure, List.headD_cons]
    exact PMF.bind_const (BitString.uniformList k) (PMF.pure (decide (bit = false)))
  simp only [hstep]
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool, PMF.uniformOfFintype_apply,
    PMF.uniformOfFintype_apply, Fintype.card_bool]
  simp only [Nat.cast_ofNat, decide_true, decide_false, PMF.pure_apply_self, PMF.pure_apply,
    Bool.true_eq_false, ↓reduceIte, mul_one, mul_zero, zero_add]

private theorem succProbability_condEPPRGIdealGame_headZeroDistinguisher (γ n : ℕ)
    (hlen : 1 ≤ n + γ * Nat.log 2 n) :
    Game.succProbability (condEPPRGIdealGame γ headZeroDistinguisher n) = 1 / 2 := by
  rw [Game.succProbability, condEPPRGIdealGame, distinguishingGame_eq_bind,
    PMF.monad_bind_eq_bind, ideal_headZeroDistinguisher_pmf hlen n,
    ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat, one_div]

private theorem succProbability_condEPPRGRealGame_headZeroDistinguisher_of_head_eq
    {G : List Bool → List Bool} {E : ∀ n, Finset (BitString n)} {hE : ∀ n, (E n).Nonempty}
    {n : ℕ} (b : Bool) (hb : ∀ x ∈ E n, (G (List.ofFn x)).headD true = b) :
    Game.succProbability (condEPPRGRealGame G E hE headZeroDistinguisher n) =
      if b = false then 1 else 0 := by
  have hconst :
      condEPPRGRealGame G E hE headZeroDistinguisher n = PMF.pure (decide (b = false)) := by
    rw [condEPPRGRealGame, distinguishingGame_eq_bind, PMF.monad_bind_eq_bind,
      PMF.bind_map, PMF.bind_map]
    dsimp only [Function.comp_def]
    refine (Cslib.Probability.PMF.bind_congr_on_support _ _
      (fun _ => PMF.pure (decide (b = false))) fun x hx => ?_).trans
        (PMF.bind_const _ (PMF.pure (decide (b = false))))
    have hxMem : x ∈ E n := (PMF.mem_support_uniformOfFinset_iff (hE n) x).mp hx
    simp only [headZeroDistinguisher, ProbComp.eval_pure, hb x hxMem]
  rw [hconst, Game.succProbability]
  cases b <;> simp [PMF.pure_apply]

/-- Whenever `1 ≤ n + γ * Nat.log 2 n` and every output on `E n` is nonempty and begins with
`false` (`(G (List.ofFn x)).headD true = false`), `headZeroDistinguisher` achieves exact
distinguishing advantage `1 / 2`. -/
theorem advantage_condEPPRG_headZeroDistinguisher_eq_half {G : List Bool → List Bool} {γ : ℕ}
    {E : ∀ n, Finset (BitString n)} {hE : ∀ n, (E n).Nonempty} {n : ℕ}
    (hlen : 1 ≤ n + γ * Nat.log 2 n)
    (hfalse : ∀ x ∈ E n, (G (List.ofFn x)).headD true = false) :
    Game.advantage (condEPPRGRealGame G E hE headZeroDistinguisher n)
      (condEPPRGIdealGame γ headZeroDistinguisher n) = 1 / 2 := by
  apply NNReal.coe_injective
  rw [Game.coe_advantage,
    succProbability_condEPPRGRealGame_headZeroDistinguisher_of_head_eq false hfalse,
    succProbability_condEPPRGIdealGame_headZeroDistinguisher γ n hlen]
  norm_num

/-- Refute concrete `Game.IndistinguishableWithin` for any generator whose outputs on `E n`
start with `false` (`headD true = false`), for every `Within` admitting `headZeroDistinguisher`
and every `ε n r < 1 / 2`. -/
theorem not_indistinguishableWithin_condEPPRG_of_head_false {G : List Bool → List Bool} {γ : ℕ}
    {E : ∀ n, Finset (BitString n)} {hE : ∀ n, (E n).Nonempty}
    {Resource : Type*} {Within : ℕ → Resource → Distinguisher → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hlen : 1 ≤ n + γ * Nat.log 2 n)
    (hfalse : ∀ x ∈ E n, (G (List.ofFn x)).headD true = false)
    (hw : Within n r headZeroDistinguisher) (hlt : ε n r < 1 / 2) :
    ¬ Game.IndistinguishableWithin (condEPPRGRealGame G E hE)
        (condEPPRGIdealGame γ) Within ε :=
  fun hsec => (not_le_of_gt hlt)
    ((advantage_condEPPRG_headZeroDistinguisher_eq_half hlen hfalse).symm ▸
      hsec n r headZeroDistinguisher hw)

/-- Refute asymptotic `CondEPPRG G μ γ α` whenever `G` outputs a leading `false` bit on all
`n`-bit inputs (`headD true = false`) and `μ n < 1 / 2` eventually (nonempty ideal length
`1 ≤ n + γ * Nat.log 2 n` follows eventually from `n ≥ 1`). -/
theorem not_condEPPRG_of_head_false {G : List Bool → List Bool} {μ : ℕ → ℝ} {γ α : ℕ}
    (hbad : ∀ᶠ n in atTop,
      (∀ z : List Bool, z.length = n → (G z).headD true = false) ∧ μ n < 1 / 2) :
    ¬ CondEPPRG G μ γ α := by
  rintro ⟨-, -, E, hE, hdist, -⟩
  obtain ⟨n, hn1, ⟨hfalse, hμ⟩, hle⟩ :=
    ((eventually_ge_atTop 1).and
      (hbad.and (hdist headZeroDistinguisher isPPT_headZeroDistinguisher))).exists
  have hadv := advantage_condEPPRG_headZeroDistinguisher_eq_half (E := E) (hE := hE) (γ := γ)
    (hn1.trans (Nat.le_add_right n _)) fun x _ => hfalse (List.ofFn x) List.length_ofFn
  rw [hadv] at hle
  norm_num at hle
  linarith

/-- Refute concrete `Game.IndistinguishableWithin` between two conditional real ensembles separated
by `headD true` (`G₀` outputs are nonempty starting with `false`; `G₁` outputs satisfy
`headD true = true`, i.e., start with `true` or are empty), achieving exact advantage `1`. -/
theorem not_indistinguishableWithin_condEPPRG_oppositeHead
    {G₀ G₁ : List Bool → List Bool}
    {E₀ E₁ : ∀ n, Finset (BitString n)}
    {hE₀ : ∀ n, (E₀ n).Nonempty} {hE₁ : ∀ n, (E₁ n).Nonempty}
    {Resource : Type*} {Within : ℕ → Resource → Distinguisher → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hfalse : ∀ x ∈ E₀ n, (G₀ (List.ofFn x)).headD true = false)
    (htrue : ∀ x ∈ E₁ n, (G₁ (List.ofFn x)).headD true = true)
    (hw : Within n r headZeroDistinguisher) (hlt : ε n r < 1) :
    ¬ Game.IndistinguishableWithin (condEPPRGRealGame G₀ E₀ hE₀)
        (condEPPRGRealGame G₁ E₁ hE₁) Within ε := by
  have hadv :
      Game.advantage (condEPPRGRealGame G₀ E₀ hE₀ headZeroDistinguisher n)
        (condEPPRGRealGame G₁ E₁ hE₁ headZeroDistinguisher n) = 1 := by
    apply NNReal.coe_injective
    rw [Game.coe_advantage,
      succProbability_condEPPRGRealGame_headZeroDistinguisher_of_head_eq false hfalse,
      succProbability_condEPPRGRealGame_headZeroDistinguisher_of_head_eq true htrue]
    norm_num
  exact fun hsec => (not_le_of_gt hlt) (hadv.symm ▸ hsec n r headZeroDistinguisher hw)

end Cslib.Crypto
