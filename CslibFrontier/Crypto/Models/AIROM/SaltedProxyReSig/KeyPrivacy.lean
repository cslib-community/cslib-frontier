/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedProxyReSig.Defs
import CslibFrontier.Languages.Probabilistic.Oracle.Latch
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Unknown-PK Re-Signing Key Privacy in `BF-ROM`: Specifications, Experiments, and Core Bound

Unconditional (information-theoretic) `(P, T)`-`BF-ROM` unknown-public-key re-signing key
pseudorandomness (key-anonymity) bounds for salted random-oracle unidirectional proxy
re-signatures. The theorems show that `rk = sgn skB (H (a, tagDeleg (pkA, pkB)))` is
indistinguishable from a uniformly random element of `X` whenever the hidden party's secret key is
drawn uniformly from `SK`, `G.pkOf` is injective, and the hidden party's **entire keypair
`(sk, G.pkOf sk)`** (including its public key) is unrevealed to the distinguisher.

Note on cryptographic modeling: this is **unknown-PK** re-signing key privacy / pseudorandomness,
not standard known-PK key privacy where honest public keys are given to the adversary (if both
`pkA` and `pkB` were revealed, a 1-query pairing check `pair (H (a, tagDeleg (pkA, pkB))) pkB =
pairGen rk`, or `sgn skB` under corrupt `B`, would distinguish real from uniform with advantage
`1 - 1 / |X|`).

A unified `KeyPrivSpec` captures three concrete unknown-PK privacy modes via `keyPrivRealExp`,
which hands the distinguisher `B` only `(a, v, rk)`:

* `delegateeKeyPrivSpec`: adversary receives `(a, skB, rk)` (`View := SK`, from which
  `pkB = G.pkOf skB` is computable), while the delegatee's entire keypair `(skA, G.pkOf skA)` is
  hidden (`|Hidden| = |SK|`; `pkA` is not revealed).
* `delegatorKeyPrivSpec`: adversary receives `(a, skA, rk)` (`View := SK`, from which
  `pkA = G.pkOf skA` is computable), while the delegator's entire keypair `(skB, G.pkOf skB)` is
  hidden (`|Hidden| = |SK|`; `pkB` is not revealed).
* `proxyKeyPrivSpec`: eavesdropping proxy receives `(a, (), rk)` (`View := Unit`), while both
  keypairs `(skA, G.pkOf skA)` and `(skB, G.pkOf skB)` are hidden (`|Hidden| = |SK|^2`; neither
  `pkA` nor `pkB` is revealed).

## Main definitions

* `Cslib.Crypto.AIROM.SaltedProxyReSig.KeyPrivSpec`: parameterized unknown-PK key-privacy spec.
* `Cslib.Crypto.AIROM.SaltedProxyReSig.delegateeKeyPrivSpec`, `.delegatorKeyPrivSpec`,
  `.proxyKeyPrivSpec`: the three named unknown-PK key-privacy modes.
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

/-- Parameterized specification of an unknown-PK re-signing key-privacy mode: samples salt `a`,
sole adversary key view `v <- View`, and unrevealed hidden key `h <- Hidden`, evaluates
`H (a, spec.tag v h)`, and masks it by the bijection `spec.mask v h`, requiring `h |-> tag v h`
to be injective for every `v`. -/
public structure KeyPrivSpec (PK M X View Hidden : Type) where
  /-- Domain tag queried by `reKeyGen` for public view `v` and hidden key `h`. -/
  tag : View → Hidden → ReSigTag PK M
  /-- Bijection `Equiv X X` applied to the random-oracle output (namely `G.sgn skB`). -/
  mask : View → Hidden → X ≃ X
  /-- Distinct hidden keys address distinct random-oracle tags under every public view. -/
  tag_injective : ∀ v : View, Function.Injective (tag v)

/-- **Unknown-PK Delegatee Key-Privacy Spec.** Adversary sees `(a, skB, rk)` (from which
`pkB = G.pkOf skB` is computable), while the delegatee's entire keypair `(skA, G.pkOf skA)` is
unrevealed (`skA <- SK`, `pkA` not given to `B`). Requires `Function.Injective G.pkOf`. -/
@[expose] public def delegateeKeyPrivSpec {SK PK M X GT : Type} [AddCommGroup X] [AddCommGroup GT]
    (G : PrsPairing SK PK X GT) (hpk : Function.Injective G.pkOf) :
    KeyPrivSpec PK M X SK SK where
  tag skB skA := tagDeleg (G.pkOf skA, G.pkOf skB)
  mask skB _ := AddEquiv.toEquiv (G.sgn skB)
  tag_injective _skB _ _ h := hpk (Prod.mk.inj (tagDeleg_injective h)).1

/-- **Unknown-PK Delegator Key-Privacy Spec.** Adversary sees `(a, skA, rk)` (from which
`pkA = G.pkOf skA` is computable), while the delegator's entire keypair `(skB, G.pkOf skB)` is
unrevealed (`skB <- SK`, `pkB` not given to `B`). Requires `Function.Injective G.pkOf`. -/
@[expose] public def delegatorKeyPrivSpec {SK PK M X GT : Type} [AddCommGroup X] [AddCommGroup GT]
    (G : PrsPairing SK PK X GT) (hpk : Function.Injective G.pkOf) :
    KeyPrivSpec PK M X SK SK where
  tag skA skB := tagDeleg (G.pkOf skA, G.pkOf skB)
  mask _ skB := AddEquiv.toEquiv (G.sgn skB)
  tag_injective _skA _ _ h := hpk (Prod.mk.inj (tagDeleg_injective h)).2

/-- **Unknown-PK Two-Party Proxy Key-Privacy Spec.** Eavesdropping proxy sees `(a, (), rk)` while
both keypairs `(skA, G.pkOf skA)` and `(skB, G.pkOf skB)` are unrevealed (`(skA, skB) <- SK x SK`,
neither public key given to `B`). Requires `Function.Injective G.pkOf`. -/
@[expose] public def proxyKeyPrivSpec {SK PK M X GT : Type} [AddCommGroup X] [AddCommGroup GT]
    (G : PrsPairing SK PK X GT) (hpk : Function.Injective G.pkOf) :
    KeyPrivSpec PK M X Unit (SK × SK) where
  tag _ p := tagDeleg (G.pkOf p.1, G.pkOf p.2)
  mask _ p := AddEquiv.toEquiv (G.sgn p.2)
  tag_injective _ p₁ p₂ h := by
    have hp := Prod.mk.inj (tagDeleg_injective h)
    exact Prod.ext (hpk hp.1) (hpk hp.2)

/-- Real unknown-PK key-privacy experiment: samples uniform salt `a`, sole adversary view `v`, and
unrevealed hidden key `h`, computes `rk = spec.mask v h (H (a, spec.tag v h))`, and runs
`B (a, v, rk)` (without revealing `h` or any public key derived from `h`). -/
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
  refine OracleComp.IsCostBounded.mono
    (OracleComp.IsCostBounded.bind (IsQueryBounded.sample ($ᵗ Salt)) fun a =>
      OracleComp.IsCostBounded.bind (IsQueryBounded.sample ($ᵗ View)) fun v =>
        OracleComp.IsCostBounded.bind (IsQueryBounded.sample ($ᵗ Hidden)) fun h =>
          OracleComp.IsCostBounded.bind (IsQueryBounded.query (a, spec.tag v h)) fun y =>
            hB (a, v, spec.mask v h y)) (by omega)

/-- `keyPrivIdealExp` lifts a `T`-query adversary to a `(T + 1)`-query experiment. -/
public theorem isQueryBounded_keyPrivIdealExp {PK Salt M X View : Type}
    [Fintype Salt] [Nonempty Salt] [Fintype View] [Nonempty View] [Fintype X] [Nonempty X] {T : ℕ}
    {B : Salt × View × X → ProbOracleComp (fun _ : ReSigDomain Salt PK M => X) Bool}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (keyPrivIdealExp (PK := PK) (M := M) B).IsQueryBounded (T + 1) := by
  unfold keyPrivIdealExp
  refine OracleComp.IsCostBounded.mono
    (OracleComp.IsCostBounded.bind (IsQueryBounded.sample ($ᵗ Salt)) fun a =>
      OracleComp.IsCostBounded.bind (IsQueryBounded.sample ($ᵗ View)) fun v =>
        OracleComp.IsCostBounded.bind (IsQueryBounded.sample ($ᵗ X)) fun rk =>
          hB (a, v, rk)) (by omega)

/-! ### Exact `BF-ROM` Key-Privacy Bound -/

private theorem sum_toReal_update_equiv {D X : Type} [Fintype D] [DecidableEq D]
    [Fintype X] [Nonempty X] {P : ℕ} (O : BitFixingOracle D X P)
    (q₀ : D) (hfree : q₀ ∉ O.fixed) (e : X ≃ X) (g : X → (D → X) → ℝ) :
    ∑ H, (O.toPMF H).toReal * g (e (H q₀)) H =
      ∑ H, (O.toPMF H).toReal * (Fintype.card X : ℝ)⁻¹ * ∑ rk : X,
        g rk (Function.update H q₀ (e.symm rk)) := by
  classical
  conv_lhs => rw [← O.toPMF_bind_update_uniform hfree]
  rw [Probability.PMF.sum_bind_mul]
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [Probability.PMF.sum_map_mul]
  simp_rw [Probability.PMF.uniformOfFintype_apply_toReal]
  rw [← Finset.mul_sum, ← mul_assoc]
  refine congrArg _ (Fintype.sum_equiv e _ _ fun y => by simp)

private theorem sum_predHitProb_spec_le {PK Salt M X View Hidden : Type}
    [DecidableEq PK] [DecidableEq Salt] [DecidableEq M] [Fintype Hidden] {T : ℕ}
    (spec : KeyPrivSpec PK M X View Hidden) (a : Salt) (v : View)
    (H : ReSigDomain Salt PK M → X)
    {prog : ProbOracleComp (fun _ : ReSigDomain Salt PK M => X) Bool}
    (hp : prog.IsQueryBounded T) :
    ∑ h : Hidden, predHitProb H (fun q => decide (q = (a, spec.tag v h))) prog ≤ (T : ℝ) := by
  classical
  let proj : ReSigDomain Salt PK M → Option Hidden := fun q =>
    if hq : ∃ h : Hidden, q = (a, spec.tag v h) then some (Classical.choose hq) else none
  have hpred (h : Hidden) :
      (fun q => decide (q = (a, spec.tag v h))) = fun q => decide (proj q = some h) :=
    funext fun q => by
      by_cases hex : ∃ h' : Hidden, q = (a, spec.tag v h')
      · have hiff : hex.choose = h ↔ q = (a, spec.tag v h) :=
          ⟨fun he => he ▸ hex.choose_spec,
            fun hq => spec.tag_injective v (Prod.mk.inj (hex.choose_spec.symm.trans hq)).2⟩
        simp [proj, dite_eq_left hex, hiff]
      · simp [proj, dite_eq_right hex, show q ≠ (a, spec.tag v h) from fun hq => hex ⟨h, hq⟩]
  simp_rw [hpred]
  exact sum_predHitProb_le H proj hp

section BFROMKeyPriv

variable {PK Salt M X View Hidden : Type}
  [Fintype PK] [DecidableEq PK] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype M] [DecidableEq M] [Fintype X] [Nonempty X]
  [Fintype View] [Nonempty View] [Fintype Hidden] [Nonempty Hidden]

omit [Nonempty Salt] [Fintype View] [Nonempty View] [Fintype Hidden] [Nonempty Hidden] in
private theorem keyPriv_coord_diff_le {P : ℕ}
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
    refine le_add_of_le_of_nonneg ((Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_congr rfl fun H _ => by
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]).trans_le <|
        Probability.PMF.sum_mul_le O.toPMF _ 1 fun H => by
          have hp (rk : X) : 0 ≤ Pr[(B (a, v, rk)).run fun q => pure (H q)] ∧
              Pr[(B (a, v, rk)).run fun q => pure (H q)] ≤ 1 :=
            ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩
          rw [← div_eq_inv_mul, ← Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div]
          have hi := Probability.PMF.sum_mul_le (PMF.uniformOfFintype X)
            (fun rk => Pr[(B (a, v, rk)).run fun q => pure (H q)]) 1 (fun rk => (hp rk).2)
          have hi0 : 0 ≤ ∑ rk : X, ((PMF.uniformOfFintype X) rk).toReal *
              Pr[(B (a, v, rk)).run fun q => pure (H q)] :=
            Finset.sum_nonneg fun rk _ => mul_nonneg ENNReal.toReal_nonneg (hp rk).1
          exact abs_sub_le_iff.mpr ⟨by linarith [(hp (spec.mask v h (H (a, spec.tag v h)))).2],
            by linarith [(hp (spec.mask v h (H (a, spec.tag v h)))).1]⟩)
      (Finset.sum_nonneg fun _ _ => mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (by positivity))
        (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg))
  · rw [ite_eq_right hmem, zero_add]
    set q₀ : ReSigDomain Salt PK M := (a, spec.tag v h)
    have hres := sum_toReal_update_equiv O q₀ hmem (spec.mask v h)
      fun rk H => Pr[(B (a, v, rk)).run fun q => pure (H q)]
    simp_rw [mul_sub, Finset.sum_sub_distrib, hres, mul_assoc, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← mul_sub, ← Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun H _ => ?_)
    rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, abs_mul, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun rk _ =>
        abs_run_agree_sub_le _ H (fun q => decide (q = q₀))
          (fun q hq => Function.update_of_ne (by simp_all) _ _) (B (a, v, rk))))
      (by positivity)) ENNReal.toReal_nonneg

omit [Fintype View] [Nonempty View] in
private theorem view_keyPriv_avg_le {P T : ℕ}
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
  have hcard :
      (∑ a : Salt, ∑ h : Hidden, if (a, spec.tag v h) ∈ O.fixed then (1 : ℝ) else 0) ≤ P := by
    rw [← Fintype.sum_prod_type']
    simpa [Finset.sum_boole] using (show ((Finset.univ.filter fun p : Salt × Hidden =>
      (p.1, spec.tag v p.2) ∈ O.fixed).card : ℝ) ≤ P by exact_mod_cast
      (Finset.card_le_card_of_injOn (fun p : Salt × Hidden => (p.1, spec.tag v p.2))
        (fun _ hp => (Finset.mem_filter.mp hp).2) fun _ _ _ _ h => Prod.ext (Prod.mk.inj h).1
          (spec.tag_injective v (Prod.mk.inj h).2)).trans O.card_le)
  have hhit (a : Salt) : ∑ h : Hidden, ∑ H, (O.toPMF H).toReal * (Fintype.card X : ℝ)⁻¹ *
      ∑ rk : X, predHitProb H (fun q => decide (q = (a, spec.tag v h))) (B (a, v, rk)) ≤ T := by
    classical
    rw [Finset.sum_comm]
    simp_rw [mul_assoc, ← Finset.mul_sum]
    refine Probability.PMF.sum_mul_le O.toPMF _ (T : ℝ) fun H => ?_
    rw [Finset.sum_comm, ← div_eq_inv_mul, ← Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div]
    exact Probability.PMF.sum_mul_le (PMF.uniformOfFintype X) _ (T : ℝ) fun rk =>
      sum_predHitProb_spec_le spec a v H (hB (a, v, rk))
  calc _ ≤ (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card Hidden : ℝ)⁻¹ * ∑ h : Hidden,
            ((if (a, spec.tag v h) ∈ O.fixed then (1 : ℝ) else 0) + ∑ H, (O.toPMF H).toReal *
              (Fintype.card X : ℝ)⁻¹ * ∑ rk : X,
                predHitProb H (fun q => decide (q = (a, spec.tag v h))) (B (a, v, rk))) := by
          rw [abs_mul, abs_of_nonneg (by positivity)]
          refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun a _ => ?_)) (by positivity)
          rw [abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun h _ => keyPriv_coord_diff_le O spec B a v h)) (by positivity)
    _ ≤ (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Hidden : ℝ)) +
          (T : ℝ) / (Fintype.card Hidden : ℝ) := by
          simp_rw [Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [mul_add, div_eq_inv_mul, mul_inv, mul_assoc]
          refine add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcard
            (by positivity)) (by positivity)) ((mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hhit a) (by positivity))
            (by positivity)).trans_eq ?_)
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_eq_inv_mul,
            mul_left_comm (Fintype.card Hidden : ℝ)⁻¹, ← mul_assoc,
            inv_mul_cancel₀ (by exact_mod_cast (Fintype.card_pos (α := Salt)).ne'), one_mul]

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
  simp only [bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal, keyPrivRealExp,
    keyPrivIdealExp, run_bind, run_sample, run_query, pure_bind, ProbComp.probability_bind,
    ProbComp.eval_uniform, Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul,
    ← Finset.sum_sub_distrib, ← mul_sub]
  have hsub {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (g : ℝ) :
      (Fintype.card ι : ℝ)⁻¹ * ∑ i, f i - g = (Fintype.card ι : ℝ)⁻¹ * ∑ i, (f i - g) := by
    rw [Finset.sum_sub_distrib, mul_sub, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast (Fintype.card_pos (α := ι)).ne'), one_mul]
  have hmul2 {ι : Type} [Fintype ι] (a b : ℝ) (f : ι → ℝ) :
      a * (b * ∑ i, f i) = ∑ i, a * b * f i := by rw [← mul_assoc, Finset.mul_sum]
  have hm (o s v h d : ℝ) : o * s * v * h * d = v * (s * (h * (o * d))) := by ring
  simp only [hsub, hmul2]
  simp_rw [hm]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_comm).trans ?_
  simp_rw [← Finset.mul_sum]

/-- **Concrete `(P, T)`-`BF-ROM` Unknown-PK Re-Signing Key-Privacy Bound.** Valid unconditionally
for all `P, T : Nat` (including `P = 0`, `T = 0`, and `|Salt| = 1`): every `T`-query distinguisher
seeing only `(a, v, rk)` (with the hidden party's keypair `(sk, G.pkOf sk)` unrevealed) has
advantage at most `P / (|Salt| * |Hidden|) + T / |Hidden|` against any `P`-bit-fixing oracle. -/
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
