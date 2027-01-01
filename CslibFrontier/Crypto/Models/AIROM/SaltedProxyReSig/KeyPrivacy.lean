/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedProxyReSig.Defs
public import CslibFrontier.Languages.Probabilistic.Oracle.Latch
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Re-Signing Key Privacy in `BF-ROM`: Specifications, Experiments, and Core Bound

Unconditional (information-theoretic) `(P, T)`-`BF-ROM` key-privacy bounds for salted
random-oracle unidirectional proxy re-signatures, showing that the re-signing key
`rk = sgn skB (H (a, tagDeleg (pkA, pkB)))` is indistinguishable from a uniformly random element
of `X` whenever the hidden party's key is drawn uniformly from `SK` and `G.pkOf` is injective.

A unified `KeyPrivSpec` captures three concrete privacy modes:

* `delegateeKeyPrivSpec`: adversary receives `(a, skB, pkB, rk)` (even a corrupt delegator `B`)
  while delegatee `skA <- SK` is hidden (`|Hidden| = |SK|`).
* `delegatorKeyPrivSpec`: adversary receives `(a, skA, pkA, rk)` (even a corrupt delegatee `A`)
  while delegator `skB <- SK` is hidden (`|Hidden| = |SK|`).
* `proxyKeyPrivSpec`: eavesdropping proxy receives `(a, rk)` while both `skA, skB <- SK` are
  hidden (`|Hidden| = |SK|^2`).

## Main definitions

* `Cslib.Crypto.AIROM.SaltedProxyReSig.KeyPrivSpec`: parameterized key-privacy specification.
* `Cslib.Crypto.AIROM.SaltedProxyReSig.delegateeKeyPrivSpec`, `.delegatorKeyPrivSpec`,
  `.proxyKeyPrivSpec`: the three named key-privacy modes.
* `Cslib.Crypto.AIROM.SaltedProxyReSig.keyPrivRealExp`, `.keyPrivIdealExp`,
  `.keyPrivRealGame`, `.keyPrivIdealGame`: real and ideal experiments and `AI-ROM` games.

## Main results

* `Cslib.Crypto.AIROM.SaltedProxyReSig.isQueryBounded_keyPrivRealExp`,
  `.isQueryBounded_keyPrivIdealExp`: query bounds `T + 1`.
* `Cslib.Crypto.AIROM.SaltedProxyReSig.bfrom_keyPriv_le`: concrete `(P, T)`-`BF-ROM` bound
  `P / (|Salt| * |Hidden|) + T / |Hidden|` (valid for all `P, T : Nat`).
-/

namespace Cslib.Crypto.AIROM.SaltedProxyReSig

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Key-Privacy Specification and Experiments -/

/-- Parameterized specification of a re-signing key-privacy mode: samples public view `v <- View`
and hidden key `h <- Hidden`, evaluates `H (a, tag v h)` and masks it by the bijection `mask v h`,
requiring `h |-> tag v h` to be injective for every `v`. -/
public structure KeyPrivSpec (PK M X View Hidden : Type) where
  /-- Domain tag queried by `reKeyGen` for public view `v` and hidden key `h`. -/
  tag : View → Hidden → ReSigTag PK M
  /-- Bijection `Equiv X X` applied to the random-oracle output (namely `G.sgn skB`). -/
  mask : View → Hidden → X ≃ X
  /-- Distinct hidden keys address distinct random-oracle tags under every public view. -/
  tag_injective : ∀ v : View, Function.Injective (tag v)

/-- **Delegatee Key-Privacy Spec.** Adversary sees `(a, skB, pkOf skB, rk)` while delegatee
`skA <- SK` is hidden. Requires `Function.Injective G.pkOf`. -/
@[expose] public def delegateeKeyPrivSpec {SK PK M X GT : Type} [AddCommGroup X] [AddCommGroup GT]
    (G : PrsPairing SK PK X GT) (hpk : Function.Injective G.pkOf) :
    KeyPrivSpec PK M X SK SK where
  tag skB skA := tagDeleg (G.pkOf skA, G.pkOf skB)
  mask skB _ := (G.sgn skB).toEquiv
  tag_injective _skB _ _ h := hpk (Prod.mk.inj (tagDeleg_injective h)).1

/-- **Delegator Key-Privacy Spec.** Adversary sees `(a, skA, pkOf skA, rk)` while delegator
`skB <- SK` is hidden. Requires `Function.Injective G.pkOf`. -/
@[expose] public def delegatorKeyPrivSpec {SK PK M X GT : Type} [AddCommGroup X] [AddCommGroup GT]
    (G : PrsPairing SK PK X GT) (hpk : Function.Injective G.pkOf) :
    KeyPrivSpec PK M X SK SK where
  tag skA skB := tagDeleg (G.pkOf skA, G.pkOf skB)
  mask _ skB := (G.sgn skB).toEquiv
  tag_injective _skA _ _ h := hpk (Prod.mk.inj (tagDeleg_injective h)).2

/-- **Two-Party Proxy Key-Privacy Spec.** Eavesdropping proxy sees `(a, rk)` while both
`(skA, skB) <- SK x SK` are hidden. Requires `Function.Injective G.pkOf`. -/
@[expose] public def proxyKeyPrivSpec {SK PK M X GT : Type} [AddCommGroup X] [AddCommGroup GT]
    (G : PrsPairing SK PK X GT) (hpk : Function.Injective G.pkOf) :
    KeyPrivSpec PK M X Unit (SK × SK) where
  tag _ p := tagDeleg (G.pkOf p.1, G.pkOf p.2)
  mask _ p := (G.sgn p.2).toEquiv
  tag_injective _ p₁ p₂ h := by
    have hp := Prod.mk.inj (tagDeleg_injective h)
    exact Prod.ext (hpk hp.1) (hpk hp.2)

/-- Real key-privacy experiment: samples uniform salt `a`, public view `v`, and hidden key `h`,
computes `rk = spec.mask v h (H (a, spec.tag v h))`, and runs `B (a, v, rk)`. -/
@[expose] public noncomputable def keyPrivRealExp {PK Salt M X View Hidden : Type}
    [Fintype Salt] [Nonempty Salt] [Fintype View] [Nonempty View]
    [Fintype Hidden] [Nonempty Hidden]
    (spec : KeyPrivSpec PK M X View Hidden)
    (B : Salt × View × X → ProbOracleComp (fun _ : ReSigDomain Salt PK M => X) Bool) :
    ProbOracleComp (fun _ : ReSigDomain Salt PK M => X) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let v ← ProbOracleComp.sample ($ᵗ View)
  let h ← ProbOracleComp.sample ($ᵗ Hidden)
  let y ← ProbOracleComp.query (a, spec.tag v h)
  B (a, v, spec.mask v h y)

/-- Ideal key-privacy experiment: samples uniform salt `a`, public view `v`, and an independent
uniform `rk <- X`, and runs `B (a, v, rk)`. -/
@[expose] public noncomputable def keyPrivIdealExp {PK Salt M X View : Type}
    [Fintype Salt] [Nonempty Salt] [Fintype View] [Nonempty View] [Fintype X] [Nonempty X]
    (B : Salt × View × X → ProbOracleComp (fun _ : ReSigDomain Salt PK M => X) Bool) :
    ProbOracleComp (fun _ : ReSigDomain Salt PK M => X) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let v ← ProbOracleComp.sample ($ᵗ View)
  let rk ← ProbOracleComp.sample ($ᵗ X)
  B (a, v, rk)

/-- The real `AI-ROM` key-privacy game. -/
@[expose] public noncomputable def keyPrivRealGame {PK Salt M X View Hidden : Type}
    [Fintype PK] [DecidableEq PK] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype M] [DecidableEq M] [Fintype X] [Nonempty X]
    [Fintype View] [Nonempty View] [Fintype Hidden] [Nonempty Hidden]
    {S : ℕ} (spec : KeyPrivSpec PK M X View Hidden)
    (A : AIROMAdversary (ReSigDomain Salt PK M) X S (Salt × View × X) Bool) : Game :=
  airomGame (keyPrivRealExp spec) A

/-- The ideal `AI-ROM` key-privacy game. -/
@[expose] public noncomputable def keyPrivIdealGame {PK Salt M X View : Type}
    [Fintype PK] [DecidableEq PK] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype M] [DecidableEq M] [Fintype X] [Nonempty X]
    [Fintype View] [Nonempty View]
    {S : ℕ}
    (A : AIROMAdversary (ReSigDomain Salt PK M) X S (Salt × View × X) Bool) : Game :=
  airomGame keyPrivIdealExp A

/-- `keyPrivRealExp spec` lifts a `T`-query adversary to a `(T + 1)`-query experiment. -/
public theorem isQueryBounded_keyPrivRealExp {PK Salt M X View Hidden : Type}
    [Fintype Salt] [Nonempty Salt] [Fintype View] [Nonempty View]
    [Fintype Hidden] [Nonempty Hidden] {T : ℕ}
    (spec : KeyPrivSpec PK M X View Hidden)
    {B : Salt × View × X → ProbOracleComp (fun _ : ReSigDomain Salt PK M => X) Bool}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (keyPrivRealExp spec B).IsQueryBounded (T + 1) := by
  unfold keyPrivRealExp
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ View)).bind fun v =>
      (IsQueryBounded.sample ($ᵗ Hidden)).bind fun h =>
        (IsQueryBounded.query (a, spec.tag v h)).bind fun y => hB (a, v, spec.mask v h y)).mono ?_
  omega

/-- `keyPrivIdealExp` lifts a `T`-query adversary to a `(T + 1)`-query experiment. -/
public theorem isQueryBounded_keyPrivIdealExp {PK Salt M X View : Type}
    [Fintype Salt] [Nonempty Salt] [Fintype View] [Nonempty View] [Fintype X] [Nonempty X] {T : ℕ}
    {B : Salt × View × X → ProbOracleComp (fun _ : ReSigDomain Salt PK M => X) Bool}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (keyPrivIdealExp (PK := PK) (M := M) B).IsQueryBounded (T + 1) := by
  unfold keyPrivIdealExp
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ View)).bind fun v =>
      (IsQueryBounded.sample ($ᵗ X)).bind fun rk => hB (a, v, rk)).mono ?_
  omega

/-! ### Exact `BF-ROM` Key-Privacy Bound -/

/-- Expectation invariance for resampling an unfixed oracle coordinate `q0` under `O.toPMF`,
reindexed along a bijection `e : Equiv X X`. -/
public theorem sum_toReal_update_equiv {PK Salt M X : Type}
    [Fintype PK] [DecidableEq PK] [Fintype Salt] [DecidableEq Salt]
    [Fintype M] [DecidableEq M] [Fintype X] [Nonempty X] {P : ℕ}
    (O : BitFixingOracle (ReSigDomain Salt PK M) X P)
    (q₀ : ReSigDomain Salt PK M) (hfree : q₀ ∉ O.fixed) (e : X ≃ X)
    (g : X → (ReSigDomain Salt PK M → X) → ℝ) :
    ∑ H, (O.toPMF H).toReal * g (e (H q₀)) H =
      ∑ H, (O.toPMF H).toReal * (Fintype.card X : ℝ)⁻¹ * ∑ rk : X,
        g rk (Function.update H q₀ (e.symm rk)) := by
  classical
  conv_lhs => rw [← O.toPMF_bind_update_uniform hfree]
  simp only [Probability.PMF.bind_apply_toReal, PMF.map_apply, tsum_fintype, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun H _ => ?_
  calc _ = ∑ x, ∑ y : X, if x = Function.update H q₀ y then
            (O.toPMF H).toReal * ((PMF.uniformOfFintype X y).toReal * g (e (x q₀)) x)
          else 0 := Finset.sum_congr rfl fun x _ => by
        rw [ENNReal.toReal_sum fun y _ => by
          split_ifs
          · exact PMF.apply_ne_top _ _
          · exact ENNReal.zero_ne_top, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ => ?_
        split_ifs
        · ring
        · simp
    _ = ∑ y : X, (O.toPMF H).toReal * ((PMF.uniformOfFintype X y).toReal *
          g (e (Function.update H q₀ y q₀)) (Function.update H q₀ y)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_eq_single (Function.update H q₀ y)]
        · simp
        · intro x _ hx
          simp [hx]
        · intro hm
          exact absurd (Finset.mem_univ _) hm
    _ = (O.toPMF H).toReal * (Fintype.card X : ℝ)⁻¹ * ∑ rk : X,
          g rk (Function.update H q₀ (e.symm rk)) := by
        rw [mul_assoc, Finset.mul_sum, Finset.mul_sum]
        refine Fintype.sum_equiv e _ _ fun y => ?_
        simp only [Function.update_self, Equiv.symm_apply_apply,
          Probability.PMF.uniformOfFintype_apply_toReal]

/-- Pointwise real-vs-ideal difference bound on an unfixed coordinate `(a, spec.tag v h)`. -/
public theorem keyPriv_unfixed_diff_le {PK Salt M X View Hidden : Type}
    [Fintype PK] [DecidableEq PK] [Fintype Salt] [DecidableEq Salt]
    [Fintype M] [DecidableEq M] [Fintype X] [Nonempty X] {P : ℕ}
    (O : BitFixingOracle (ReSigDomain Salt PK M) X P)
    (spec : KeyPrivSpec PK M X View Hidden)
    (B : Salt × View × X → ProbOracleComp (fun _ : ReSigDomain Salt PK M => X) Bool)
    (a : Salt) (v : View) (h : Hidden) (hfree : (a, spec.tag v h) ∉ O.fixed) :
    |∑ H, (O.toPMF H).toReal *
        (Pr[(B (a, v, spec.mask v h (H (a, spec.tag v h)))).run fun q => pure (H q)] -
          (Fintype.card X : ℝ)⁻¹ * ∑ rk : X, Pr[(B (a, v, rk)).run fun q => pure (H q)])| ≤
      ∑ H, (O.toPMF H).toReal * (Fintype.card X : ℝ)⁻¹ * ∑ rk : X,
        predHitProb H (fun q => decide (q = (a, spec.tag v h))) (B (a, v, rk)) := by
  set q₀ : ReSigDomain Salt PK M := (a, spec.tag v h)
  have hres := sum_toReal_update_equiv O q₀ hfree (spec.mask v h)
    fun rk H => Pr[(B (a, v, rk)).run fun q => pure (H q)]
  have hsub :
      ∑ H, (O.toPMF H).toReal *
          (Pr[(B (a, v, spec.mask v h (H q₀))).run fun q => pure (H q)] -
            (Fintype.card X : ℝ)⁻¹ * ∑ rk : X, Pr[(B (a, v, rk)).run fun q => pure (H q)]) =
        ∑ H, (O.toPMF H).toReal * (Fintype.card X : ℝ)⁻¹ * ∑ rk : X,
          (Pr[(B (a, v, rk)).run fun q =>
              pure (Function.update H q₀ ((spec.mask v h).symm rk) q)] -
            Pr[(B (a, v, rk)).run fun q => pure (H q)]) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, hres]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun H _ => ?_
    ring
  rw [hsub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun H _ => ?_)
  rw [abs_mul, abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (by positivity))]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun rk _ => ?_)) (mul_nonneg ENNReal.toReal_nonneg (by positivity))
  exact abs_run_agree_sub_le (Function.update H q₀ ((spec.mask v h).symm rk)) H
    (fun q => decide (q = q₀))
    (fun q hq => Function.update_of_ne (by simpa using hq) _ _) (B (a, v, rk))

/-- Trivial `<= 1` real-vs-ideal difference bound for any coordinate `(a, spec.tag v h)`. -/
public theorem keyPriv_fixed_diff_le {PK Salt M X View Hidden : Type}
    [Fintype PK] [DecidableEq PK] [Fintype Salt] [DecidableEq Salt]
    [Fintype M] [DecidableEq M] [Fintype X] [Nonempty X] {P : ℕ}
    (O : BitFixingOracle (ReSigDomain Salt PK M) X P)
    (spec : KeyPrivSpec PK M X View Hidden)
    (B : Salt × View × X → ProbOracleComp (fun _ : ReSigDomain Salt PK M => X) Bool)
    (a : Salt) (v : View) (h : Hidden) :
    |∑ H, (O.toPMF H).toReal *
        (Pr[(B (a, v, spec.mask v h (H (a, spec.tag v h)))).run fun q => pure (H q)] -
          (Fintype.card X : ℝ)⁻¹ * ∑ rk : X, Pr[(B (a, v, rk)).run fun q => pure (H q)])| ≤ 1 := by
  have hX : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos (α := X)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun H _ => ?_).trans_eq
    (Probability.PMF.sum_toReal O.toPMF))
  rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  refine mul_le_of_le_one_right ENNReal.toReal_nonneg ?_
  have h1 : 0 ≤ Pr[(B (a, v, spec.mask v h (H (a, spec.tag v h)))).run fun q => pure (H q)] :=
    ENNReal.toReal_nonneg
  have h2 : Pr[(B (a, v, spec.mask v h (H (a, spec.tag v h)))).run fun q => pure (H q)] ≤ 1 :=
    Probability.PMF.toReal_apply_le_one _ _
  have h3 : 0 ≤ (Fintype.card X : ℝ)⁻¹ * ∑ rk : X, Pr[(B (a, v, rk)).run fun q => pure (H q)] :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
  have h4 : (Fintype.card X : ℝ)⁻¹ * ∑ rk : X, Pr[(B (a, v, rk)).run fun q => pure (H q)] ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun rk _ => Probability.PMF.toReal_apply_le_one _ _)
      (by positivity)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hX.ne']
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Summing query-hit probabilities over all hidden keys `h : Hidden` is at most `T`. -/
public theorem sum_predHitProb_spec_le {PK Salt M X View Hidden : Type}
    [DecidableEq PK] [DecidableEq Salt] [DecidableEq M]
    [Fintype Hidden] {T : ℕ}
    (spec : KeyPrivSpec PK M X View Hidden) (a : Salt) (v : View)
    (H : ReSigDomain Salt PK M → X)
    {prog : ProbOracleComp (fun _ : ReSigDomain Salt PK M => X) Bool}
    (hp : prog.IsQueryBounded T) :
    ∑ h : Hidden, predHitProb H (fun q => decide (q = (a, spec.tag v h))) prog ≤ (T : ℝ) := by
  classical
  let proj : ReSigDomain Salt PK M → Option Hidden := fun q =>
    if hq : ∃ h : Hidden, q = (a, spec.tag v h) then some (Classical.choose hq) else none
  have hpred (h : Hidden) :
      (fun q => decide (q = (a, spec.tag v h))) = fun q => decide (proj q = some h) := by
    funext q
    by_cases hq : q = (a, spec.tag v h)
    · have hex : ∃ h' : Hidden, q = (a, spec.tag v h') := ⟨h, hq⟩
      have hch : Classical.choose hex = h :=
        spec.tag_injective v (Prod.mk.inj ((Classical.choose_spec hex).symm.trans hq)).2
      have hproj : proj q = some h := by
        dsimp only [proj]
        rw [dite_eq_left hex, hch]
      rw [hproj, hq]
      simp
    · by_cases hex : ∃ h' : Hidden, q = (a, spec.tag v h')
      · have hne : Classical.choose hex ≠ h := fun heq =>
          hq ((Classical.choose_spec hex).trans (by rw [heq]))
        have hproj : proj q = some (Classical.choose hex) := by
          dsimp only [proj]
          rw [dite_eq_left hex]
        rw [hproj]
        simp [hq, hne]
      · have hproj : proj q = none := by
          dsimp only [proj]
          rw [dite_eq_right hex]
        rw [hproj]
        simp [hq]
  simp_rw [hpred]
  exact sum_predHitProb_le H proj hp

private theorem card_fixed_spec_le {PK Salt M X View Hidden : Type}
    [DecidableEq PK] [Fintype Salt] [DecidableEq Salt] [DecidableEq M]
    [Fintype Hidden] {P : ℕ}
    (O : BitFixingOracle (ReSigDomain Salt PK M) X P)
    (spec : KeyPrivSpec PK M X View Hidden) (v : View) :
    (∑ a : Salt, ∑ h : Hidden, if (a, spec.tag v h) ∈ O.fixed then (1 : ℝ) else 0) ≤ (P : ℝ) := by
  let f : Salt × Hidden → ReSigDomain Salt PK M := fun p => (p.1, spec.tag v p.2)
  have hfinj : Function.Injective f := fun p₁ p₂ h => by
    have hp := Prod.mk.inj h
    exact Prod.ext hp.1 (spec.tag_injective v hp.2)
  have hcard : (Finset.univ.filter fun p : Salt × Hidden => f p ∈ O.fixed).card ≤ P :=
    (Finset.card_le_card_of_injOn f (fun p hp => (Finset.mem_filter.mp hp).2)
      (fun _ _ _ _ h => hfinj h)).trans O.card_le
  rw [← Fintype.sum_prod_type']
  simpa [f, Finset.sum_boole] using (show ((Finset.univ.filter fun p : Salt × Hidden =>
    f p ∈ O.fixed).card : ℝ) ≤ (P : ℝ) by exact_mod_cast hcard)

private theorem sum_hit_avg_le {PK Salt M X View Hidden : Type}
    [Fintype PK] [DecidableEq PK] [Fintype Salt] [DecidableEq Salt]
    [Fintype M] [DecidableEq M] [Fintype X] [Nonempty X]
    [Fintype Hidden] {P T : ℕ}
    (O : BitFixingOracle (ReSigDomain Salt PK M) X P)
    (spec : KeyPrivSpec PK M X View Hidden)
    (B : Salt × View × X → ProbOracleComp (fun _ : ReSigDomain Salt PK M => X) Bool)
    (hB : ∀ c, (B c).IsQueryBounded T) (v : View) (a : Salt) :
    ∑ h : Hidden, ∑ H, (O.toPMF H).toReal * (Fintype.card X : ℝ)⁻¹ * ∑ rk : X,
      predHitProb H (fun q => decide (q = (a, spec.tag v h))) (B (a, v, rk)) ≤ (T : ℝ) := by
  classical
  have hX : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos (α := X)
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun H _ => ?_).trans_eq
    (by rw [← Finset.sum_mul, Probability.PMF.sum_toReal O.toPMF, one_mul])
  simp_rw [mul_assoc, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  rw [Finset.sum_comm]
  calc (Fintype.card X : ℝ)⁻¹ * ∑ rk : X, ∑ h : Hidden,
        predHitProb H (fun q => decide (q = (a, spec.tag v h))) (B (a, v, rk))
      ≤ (Fintype.card X : ℝ)⁻¹ * ∑ _rk : X, (T : ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Finset.sum_le_sum fun rk _ => sum_predHitProb_spec_le spec a v H (hB (a, v, rk))
    _ = (T : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hX.ne', one_mul]

private theorem keyPriv_coord_diff_le {PK Salt M X View Hidden : Type}
    [Fintype PK] [DecidableEq PK] [Fintype Salt] [DecidableEq Salt]
    [Fintype M] [DecidableEq M] [Fintype X] [Nonempty X] {P : ℕ}
    (O : BitFixingOracle (ReSigDomain Salt PK M) X P)
    (spec : KeyPrivSpec PK M X View Hidden)
    (B : Salt × View × X → ProbOracleComp (fun _ : ReSigDomain Salt PK M => X) Bool)
    (a : Salt) (v : View) (h : Hidden) :
    |∑ H, (O.toPMF H).toReal *
        (Pr[(B (a, v, spec.mask v h (H (a, spec.tag v h)))).run fun q => pure (H q)] -
          (Fintype.card X : ℝ)⁻¹ * ∑ rk : X, Pr[(B (a, v, rk)).run fun q => pure (H q)])| ≤
      (if (a, spec.tag v h) ∈ O.fixed then (1 : ℝ) else 0) +
        ∑ H, (O.toPMF H).toReal * (Fintype.card X : ℝ)⁻¹ * ∑ rk : X,
          predHitProb H (fun q => decide (q = (a, spec.tag v h))) (B (a, v, rk)) := by
  by_cases hmem : (a, spec.tag v h) ∈ O.fixed
  · rw [ite_eq_left hmem]
    have hnn : 0 ≤ ∑ H, (O.toPMF H).toReal * (Fintype.card X : ℝ)⁻¹ * ∑ rk : X,
        predHitProb H (fun q => decide (q = (a, spec.tag v h))) (B (a, v, rk)) :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (by positivity))
        (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
    linarith [keyPriv_fixed_diff_le O spec B a v h]
  · rw [ite_eq_right hmem, zero_add]
    exact keyPriv_unfixed_diff_le O spec B a v h hmem

/-- Per-view averaged `BF-ROM` key-privacy difference bound. -/
public theorem view_keyPriv_avg_le {PK Salt M X View Hidden : Type}
    [Fintype PK] [DecidableEq PK] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype M] [DecidableEq M] [Fintype X] [Nonempty X]
    [Fintype Hidden] [Nonempty Hidden] {P T : ℕ}
    (O : BitFixingOracle (ReSigDomain Salt PK M) X P)
    (spec : KeyPrivSpec PK M X View Hidden)
    (B : Salt × View × X → ProbOracleComp (fun _ : ReSigDomain Salt PK M => X) Bool)
    (hB : ∀ c, (B c).IsQueryBounded T) (v : View) :
    |(Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card Hidden : ℝ)⁻¹ * ∑ h : Hidden,
        ∑ H, (O.toPMF H).toReal *
          (Pr[(B (a, v, spec.mask v h (H (a, spec.tag v h)))).run fun q => pure (H q)] -
            (Fintype.card X : ℝ)⁻¹ * ∑ rk : X, Pr[(B (a, v, rk)).run fun q => pure (H q)])| ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Hidden : ℝ)) +
        (T : ℝ) / (Fintype.card Hidden : ℝ) := by
  have hSalt : (0 : ℝ) < Fintype.card Salt := by exact_mod_cast Fintype.card_pos (α := Salt)
  have hHid : (0 : ℝ) < Fintype.card Hidden := by exact_mod_cast Fintype.card_pos (α := Hidden)
  have hbound :
      |(Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card Hidden : ℝ)⁻¹ * ∑ h : Hidden,
          ∑ H, (O.toPMF H).toReal *
            (Pr[(B (a, v, spec.mask v h (H (a, spec.tag v h)))).run fun q => pure (H q)] -
              (Fintype.card X : ℝ)⁻¹ * ∑ rk : X, Pr[(B (a, v, rk)).run fun q => pure (H q)])| ≤
        (Fintype.card Salt : ℝ)⁻¹ * ((Fintype.card Hidden : ℝ)⁻¹ *
          ∑ a : Salt, ∑ h : Hidden, if (a, spec.tag v h) ∈ O.fixed then (1 : ℝ) else 0) +
        (Fintype.card Salt : ℝ)⁻¹ * ((Fintype.card Hidden : ℝ)⁻¹ *
          ∑ a : Salt, ∑ h : Hidden, ∑ H, (O.toPMF H).toReal * (Fintype.card X : ℝ)⁻¹ * ∑ rk : X,
            predHitProb H (fun q => decide (q = (a, spec.tag v h))) (B (a, v, rk))) := by
    calc _ ≤ (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card Hidden : ℝ)⁻¹ * ∑ h : Hidden,
              ((if (a, spec.tag v h) ∈ O.fixed then (1 : ℝ) else 0) +
                ∑ H, (O.toPMF H).toReal * (Fintype.card X : ℝ)⁻¹ * ∑ rk : X,
                  predHitProb H (fun q => decide (q = (a, spec.tag v h))) (B (a, v, rk))) := by
            rw [abs_mul, abs_of_nonneg (by positivity)]
            refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun a _ => ?_)) (by positivity)
            rw [abs_mul, abs_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun h _ => keyPriv_coord_diff_le O spec B a v h)) (by positivity)
      _ = _ := by
            simp_rw [Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
            ring
  have h1 : (Fintype.card Salt : ℝ)⁻¹ * ((Fintype.card Hidden : ℝ)⁻¹ *
      ∑ a : Salt, ∑ h : Hidden, if (a, spec.tag v h) ∈ O.fixed then (1 : ℝ) else 0) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Hidden : ℝ)) := by
    rw [div_eq_inv_mul, mul_inv, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (card_fixed_spec_le O spec v) (by positivity)) (by positivity)
  have h2 : (Fintype.card Salt : ℝ)⁻¹ * ((Fintype.card Hidden : ℝ)⁻¹ *
      ∑ a : Salt, ∑ h : Hidden, ∑ H, (O.toPMF H).toReal * (Fintype.card X : ℝ)⁻¹ * ∑ rk : X,
        predHitProb H (fun q => decide (q = (a, spec.tag v h))) (B (a, v, rk))) ≤
      (T : ℝ) / (Fintype.card Hidden : ℝ) := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun a _ => sum_hit_avg_le O spec B hB v a) (by positivity))
      (by positivity)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_eq_inv_mul]
    field_simp [hSalt.ne', hHid.ne']
  linarith

private theorem keyPriv_point_diff_eq {PK Salt M X View Hidden : Type}
    [Fintype Salt] [Nonempty Salt] [Fintype X] [Nonempty X]
    [Fintype View] [Nonempty View] [Fintype Hidden] [Nonempty Hidden]
    (spec : KeyPrivSpec PK M X View Hidden)
    (B : Salt × View × X → ProbOracleComp (fun _ : ReSigDomain Salt PK M => X) Bool)
    (H : ReSigDomain Salt PK M → X) :
    Pr[(keyPrivRealExp spec B).run fun q => pure (H q)] -
        Pr[(keyPrivIdealExp (PK := PK) (M := M) B).run fun q => pure (H q)] =
      (Fintype.card View : ℝ)⁻¹ * ∑ v : View, (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt,
        (Fintype.card Hidden : ℝ)⁻¹ * ∑ h : Hidden,
          (Pr[(B (a, v, spec.mask v h (H (a, spec.tag v h)))).run fun q => pure (H q)] -
            (Fintype.card X : ℝ)⁻¹ * ∑ rk : X, Pr[(B (a, v, rk)).run fun q => pure (H q)]) := by
  have hHid : (0 : ℝ) < Fintype.card Hidden := by exact_mod_cast Fintype.card_pos (α := Hidden)
  have hreal : Pr[(keyPrivRealExp spec B).run fun q => pure (H q)] =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card View : ℝ)⁻¹ * ∑ v : View,
        (Fintype.card Hidden : ℝ)⁻¹ * ∑ h : Hidden,
          Pr[(B (a, v, spec.mask v h (H (a, spec.tag v h)))).run fun q => pure (H q)] := by
    simp only [keyPrivRealExp, run_bind, run_sample, run_query, pure_bind,
      ProbComp.probability_bind, ProbComp.eval_uniform,
      Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul]
  have hideal : Pr[(keyPrivIdealExp (PK := PK) (M := M) B).run fun q => pure (H q)] =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card View : ℝ)⁻¹ * ∑ v : View,
        (Fintype.card Hidden : ℝ)⁻¹ * ∑ _h : Hidden,
          ((Fintype.card X : ℝ)⁻¹ * ∑ rk : X, Pr[(B (a, v, rk)).run fun q => pure (H q)]) := by
    simp only [keyPrivIdealExp, run_bind, run_sample, ProbComp.probability_bind,
      ProbComp.eval_uniform, Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div,
      div_eq_inv_mul]
    refine congrArg _ (Finset.sum_congr rfl fun a _ =>
      congrArg _ (Finset.sum_congr rfl fun v _ => ?_))
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hHid.ne']
  rw [hreal, hideal, ← mul_sub, ← Finset.sum_sub_distrib]
  have hmid :
      ∑ a : Salt, ((Fintype.card View : ℝ)⁻¹ * ∑ v : View, (Fintype.card Hidden : ℝ)⁻¹ *
          ∑ h : Hidden,
            Pr[(B (a, v, spec.mask v h (H (a, spec.tag v h)))).run fun q => pure (H q)] -
        (Fintype.card View : ℝ)⁻¹ * ∑ v : View, (Fintype.card Hidden : ℝ)⁻¹ * ∑ _h : Hidden,
          ((Fintype.card X : ℝ)⁻¹ * ∑ rk : X, Pr[(B (a, v, rk)).run fun q => pure (H q)])) =
        ∑ a : Salt, (Fintype.card View : ℝ)⁻¹ * ∑ v : View, (Fintype.card Hidden : ℝ)⁻¹ *
          ∑ h : Hidden,
            (Pr[(B (a, v, spec.mask v h (H (a, spec.tag v h)))).run fun q => pure (H q)] -
              (Fintype.card X : ℝ)⁻¹ * ∑ rk : X, Pr[(B (a, v, rk)).run fun q => pure (H q)]) :=
    Finset.sum_congr rfl fun a _ => by
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      refine congrArg _ (Finset.sum_congr rfl fun v _ => ?_)
      rw [← mul_sub, ← Finset.sum_sub_distrib]
  rw [hmid]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun h _ => by ring

section BFROMKeyPriv

variable {PK Salt M X View Hidden : Type}
  [Fintype PK] [DecidableEq PK] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype M] [DecidableEq M] [Fintype X] [Nonempty X]
  [Fintype View] [Nonempty View] [Fintype Hidden] [Nonempty Hidden]

private theorem keyPriv_diff_eq_sum {P : ℕ}
    (O : BitFixingOracle (ReSigDomain Salt PK M) X P)
    (spec : KeyPrivSpec PK M X View Hidden)
    (B : Salt × View × X → ProbOracleComp (fun _ : ReSigDomain Salt PK M => X) Bool) :
    Pr[bfromGame O (keyPrivRealExp spec) B] - Pr[bfromGame O keyPrivIdealExp B] =
      (Fintype.card View : ℝ)⁻¹ * ∑ v : View,
        (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card Hidden : ℝ)⁻¹ * ∑ h : Hidden,
          ∑ H, (O.toPMF H).toReal *
            (Pr[(B (a, v, spec.mask v h (H (a, spec.tag v h)))).run fun q => pure (H q)] -
              (Fintype.card X : ℝ)⁻¹ * ∑ rk : X, Pr[(B (a, v, rk)).run fun q => pure (H q)]) := by
  simp only [bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal,
    ← Finset.sum_sub_distrib, ← mul_sub, keyPriv_point_diff_eq]
  have hpush (H : ReSigDomain Salt PK M → X) :
      (O.toPMF H).toReal * ((Fintype.card View : ℝ)⁻¹ * ∑ v : View, (Fintype.card Salt : ℝ)⁻¹ *
          ∑ a : Salt, (Fintype.card Hidden : ℝ)⁻¹ * ∑ h : Hidden,
            (Pr[(B (a, v, spec.mask v h (H (a, spec.tag v h)))).run fun q => pure (H q)] -
              (Fintype.card X : ℝ)⁻¹ * ∑ rk : X, Pr[(B (a, v, rk)).run fun q => pure (H q)])) =
        (Fintype.card View : ℝ)⁻¹ * ∑ v : View, (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt,
          (Fintype.card Hidden : ℝ)⁻¹ * ∑ h : Hidden, (O.toPMF H).toReal *
            (Pr[(B (a, v, spec.mask v h (H (a, spec.tag v h)))).run fun q => pure (H q)] -
              (Fintype.card X : ℝ)⁻¹ * ∑ rk : X, Pr[(B (a, v, rk)).run fun q => pure (H q)]) := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun h _ => by ring
  simp_rw [hpush]
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]

/-- **Concrete `(P, T)`-`BF-ROM` Re-Signing Key-Privacy Bound.** Valid unconditionally for all
`P, T : Nat` (including `P = 0`, `T = 0`, and `|Salt| = 1`): every `T`-query distinguisher against
any `P`-bit-fixing oracle has advantage at most `P / (|Salt| * |Hidden|) + T / |Hidden|`. -/
public theorem bfrom_keyPriv_le {P T : ℕ}
    (O : BitFixingOracle (ReSigDomain Salt PK M) X P)
    (spec : KeyPrivSpec PK M X View Hidden)
    (B : Salt × View × X → ProbOracleComp (fun _ : ReSigDomain Salt PK M => X) Bool)
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (keyPrivRealExp spec) B)
      (bfromGame O keyPrivIdealExp B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Hidden : ℝ)) +
        (T : ℝ) / (Fintype.card Hidden : ℝ) := by
  have hView : (0 : ℝ) < Fintype.card View := by exact_mod_cast Fintype.card_pos (α := View)
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
    keyPriv_diff_eq_sum O spec B, abs_mul, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun v _ => view_keyPriv_avg_le O spec B hB v)) (by positivity)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hView.ne']

end BFROMKeyPriv

end Cslib.Crypto.AIROM.SaltedProxyReSig
