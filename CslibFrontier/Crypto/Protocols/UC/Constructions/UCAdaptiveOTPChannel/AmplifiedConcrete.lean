/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.Separation
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.SeparationFsmt
import CslibFrontier.Probability.PMF.Bind

/-!
# Concrete quantitative bounds for adaptive UC OTP channels

Original results in this library's models (extending `UCAdaptiveOTPChannel.Separation`):

1. **Amplified concrete non-erasing separation (`bhWriteOnceSepEnvGen`):**
   `UCAdaptiveOTPChannel.Separation` constructs a `1`-bit distinguishing environment (`11` calls)
   showing advantage `≥ 1 / 2` between `(bhOTPChannel F d).withWriteOnce .nonErasing` and
   `(fsmtGroupAdaptive F d).withWriteOnce .nonErasing`. Parameterizing that `11`-call test over
   any subset of `1 ≤ M ≤ F.order (d κ)` group messages `k • g` (`k < M`) preserves real-world
   acceptance `1` while tightening every unrestricted simulator's acceptance to `≤ 1 / M`,
   yielding concrete adaptive advantage `≥ 1 - (M : ℝ≥0)⁻¹` (and `1 - (F.order (d κ) : ℝ≥0)⁻¹` at
   full group order). We lift this both to `¬ AdaptiveEmulatesWithin` and to concrete
   `¬ Game.IndistinguishableWithin` over arbitrary resource predicates `Within` admitting the
   `11`-call environment (including `Game.WithinQueries` for `q ≥ 11`).
2. **Concrete `4`-call `f_auth` vs. `f_smt` separation:**
   Shows in `4` calls (`Polynomial.C 4`: `1` coin draw, `send`, `leak`, and `status = ∅`) that an
   authenticated group-domain channel (`fauthGroupAdaptive F d`) cannot concretely emulate
   `fsmtGroupAdaptive F d`, with adaptive advantage `≥ 1 - (M : ℝ≥0)⁻¹` and corresponding
   `¬ AdaptiveEmulatesWithin` / `¬ Game.IndistinguishableWithin` bounds.
3. **Vanishing boundary check:**
   Observes that the `M = 1` boundary yields `1 - 1⁻¹ = 0`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.bhWriteOnceRealGame`,
  `Cslib.Crypto.Protocols.UC.bhWriteOnceIdealGame`: `Game.IndistinguishableWithin` views of the
  write-once executions for `bhWriteOnceSepEnvGen` (from `UCAdaptiveOTPChannel.Separation`).
* `Cslib.Crypto.Protocols.UC.fauthSmt`, `Cslib.Crypto.Protocols.UC.fauthGroupAdaptive`:
  `fauth` on `SmtInput` wrapped as an `AdaptiveProtocol`.
* `Cslib.Crypto.Protocols.UC.fauthVsFsmtSepEnv`,
  `Cslib.Crypto.Protocols.UC.fauthGroupRealGame`,
  `Cslib.Crypto.Protocols.UC.fsmtGroupIdealGame`: `4`-call authenticated-vs-secure adaptive
  distinguishing environment and game views.

## Main results

* `Cslib.Crypto.Protocols.UC.advantage_bhOTP_withWriteOnce_ge_one_sub_inv`,
  `Cslib.Crypto.Protocols.UC.advantage_bhOTP_withWriteOnce_ge_order`: amplified concrete lower
  bounds `1 - (M : ℝ≥0)⁻¹` and `1 - (F.order (d κ) : ℝ≥0)⁻¹`.
* `Cslib.Crypto.Protocols.UC.not_adaptiveEmulatesWithin_bhOTP_withWriteOnce_of_bound`,
  `Cslib.Crypto.Protocols.UC.not_adaptiveEmulatesWithin_bhOTP_withWriteOnce_order`,
  `Cslib.Crypto.Protocols.UC.not_indistinguishableWithin_bhOTP_withWriteOnce`,
  `Cslib.Crypto.Protocols.UC.not_indistinguishableWithin_bhOTP_withWriteOnce_withinQueries`:
  concrete adaptive UC and `Game.IndistinguishableWithin` impossibility bounds.
* `Cslib.Crypto.Protocols.UC.fauthVsFsmtSepEnv_polyBounded`,
  `Cslib.Crypto.Protocols.UC.eval_adaptiveExec_fauthVsFsmtSepEnv_real`,
  `Cslib.Crypto.Protocols.UC.eval_adaptiveExec_fauthVsFsmtSepEnv_ideal_le`,
  `Cslib.Crypto.Protocols.UC.advantage_fauth_fsmt_ge_one_sub_inv`,
  `Cslib.Crypto.Protocols.UC.not_adaptiveEmulatesWithin_fauth_fsmt`,
  `Cslib.Crypto.Protocols.UC.not_indistinguishableWithin_fauth_fsmt`,
  `Cslib.Crypto.Protocols.UC.not_indistinguishableWithin_fauth_fsmt_withinQueries`: `4`-call
  `f_auth` vs. `f_smt` concrete separation bounds.

## References

* [D. Beaver, S. Haber, *Cryptographic Protocols Provably Secure Against Dynamic
  Adversaries*][BeaverHaber1992], EUROCRYPT '92, LNCS 658, pp. 307–323, 1993.
* [R. Canetti, *Universally Composable Security*][Canetti2020], J. ACM 67(5), Art. 28, 2020,
  Sections 7.1.1–7.2.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Probability
open Machine (closeEval closeEval_pure closeEval_bind closeEval_map closeEval_sample
  mem_support_closeEval_pure)
open scoped ENNReal NNReal

private theorem qb_step {ι : Type} {spec : ι → Type} {α : Type} (q : ι)
    (k : spec q → ProbOracleComp spec α) (m : ℕ)
    (hk : ∀ r, OracleComp.IsQueryBounded (k r) m) :
    OracleComp.IsQueryBounded (ProbOracleComp.query q >>= k) (m + 1) :=
  (OracleComp.IsCostBounded.bind (OracleComp.IsCostBounded.query (Sum.inr q)) hk).mono
    (by simp [add_comm])

private theorem advantage_one_sub_inv_of_real_pure_ideal_le {gReal gIdeal : Game}
    {M : ℕ} (hMpos : 1 ≤ M) (hReal : gReal = PMF.pure true)
    (hIdeal : gIdeal true ≤ (M : ℝ≥0∞)⁻¹) :
    (1 - (M : ℝ≥0)⁻¹) ≤ Game.advantage gReal gIdeal := by
  have hnn : Game.succProbability gIdeal ≤ (M : ℝ≥0)⁻¹ := by
    have hfin : (M : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (by omega))
    simpa [Game.succProbability, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast] using
      ENNReal.toNNReal_mono hfin hIdeal
  rw [hReal, Game.advantage_pure_true_left, Game.failProbability_eq]
  have hle1 : Game.succProbability gIdeal ≤ 1 := Game.succProbability_le_one _
  refine NNReal.coe_le_coe.mp ?_
  rw [NNReal.coe_sub hle1, NNReal.coe_one, NNReal.coe_sub_def]
  have hi : (Game.succProbability gIdeal : ℝ) ≤ (M : ℝ)⁻¹ := by
    simpa using NNReal.coe_le_coe.mpr hnn
  have hcast : ((1 - (M : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ≤ 1 - (M : ℝ)⁻¹ := by
    by_cases h0 : (M : ℝ≥0)⁻¹ ≤ 1
    · rw [NNReal.coe_sub h0, NNReal.coe_one, NNReal.coe_inv, NNReal.coe_natCast]
    · have h1 : (1 : ℝ) ≤ M := by exact_mod_cast hMpos
      have hlt : (M : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
      have h0' : (M : ℝ≥0)⁻¹ ≤ 1 := by exact_mod_cast hlt
      exact absurd h0' h0
  exact hcast.trans (sub_le_sub_left hi 1)

/-- **Amplified concrete non-erasing adaptive UC separation:** for every `1 ≤ M ≤ F.order (d κ)`
and every unrestricted simulator `S`, `bhWriteOnceSepEnvGen F d M` separates
`(bhOTPChannel F d).withWriteOnce .nonErasing` (dummy adversary, `C₀ = ∅`) from
`(fsmtGroupAdaptive F d).withWriteOnce .nonErasing` with concrete advantage at least `1 - M⁻¹` in
`11` calls. -/
theorem advantage_bhOTP_withWriteOnce_ge_one_sub_inv (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc)
    (S : AdaptiveAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus FsmtWOView
      (AdaptiveNetQ 2 SmtInput BHNetQ) (AdaptiveNetR (List Bool) BHNetR BHWOView))
    {M : ℕ} (κ : ℕ) (hMpos : 1 ≤ M) (hMq : M ≤ F.order (d κ)) (z : List Bool) :
    (1 - (M : ℝ≥0)⁻¹) ≤ adaptiveAdvantage .adaptive
      ((bhOTPChannel F d).withWriteOnce .nonErasing)
      ((fsmtGroupAdaptive F d).withWriteOnce .nonErasing)
      (adaptiveDummyAdversary (fun _ => ∅) BHNetQ BHNetR) S
      (bhWriteOnceSepEnvGen F d M) κ z :=
  advantage_one_sub_inv_of_real_pure_ideal_le hMpos
    (eval_adaptiveExec_bhWriteOnceSepEnvGen_real F d M κ z)
    (eval_adaptiveExec_bhWriteOnceSepEnvGen_ideal_le F d S κ hMpos hMq z)

/-- Full-order specialization of `advantage_bhOTP_withWriteOnce_ge_one_sub_inv`: using the full
group message domain of size `F.order (d κ)` gives adaptive advantage at least
`1 - (F.order (d κ) : ℝ≥0)⁻¹` in `11` calls. -/
theorem advantage_bhOTP_withWriteOnce_ge_order (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc)
    (S : AdaptiveAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus FsmtWOView
      (AdaptiveNetQ 2 SmtInput BHNetQ) (AdaptiveNetR (List Bool) BHNetR BHWOView))
    (κ : ℕ) (z : List Bool) :
    (1 - (F.order (d κ) : ℝ≥0)⁻¹) ≤ adaptiveAdvantage .adaptive
      ((bhOTPChannel F d).withWriteOnce .nonErasing)
      ((fsmtGroupAdaptive F d).withWriteOnce .nonErasing)
      (adaptiveDummyAdversary (fun _ => ∅) BHNetQ BHNetR) S
      (bhWriteOnceSepEnvGen F d (F.order (d κ))) κ z :=
  advantage_bhOTP_withWriteOnce_ge_one_sub_inv F d S κ
    (Nat.Prime.one_lt (F.prime_order (d κ))).le le_rfl z

/-- Concrete impossibility in `AdaptiveEmulatesWithin`:
`(bhOTPChannel F d).withWriteOnce .nonErasing` cannot adaptively emulate
`(fsmtGroupAdaptive F d).withWriteOnce .nonErasing` with any concrete error satisfying
`ε 1 (Polynomial.C 11) κ < 1 - (M : ℝ≥0)⁻¹` (for `1 ≤ M ≤ F.order (d κ)`). -/
theorem not_adaptiveEmulatesWithin_bhOTP_withWriteOnce_of_bound
    (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) (g : Polynomial ℕ)
    (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) {M : ℕ} (κ : ℕ)
    (hMpos : 1 ≤ M) (hMq : M ≤ F.order (d κ)) (hε : ε 1 (Polynomial.C 11) κ < 1 - (M : ℝ≥0)⁻¹) :
    ¬ AdaptiveEmulatesWithin .adaptive
        ((bhOTPChannel F d).withWriteOnce .nonErasing)
        ((fsmtGroupAdaptive F d).withWriteOnce .nonErasing) g ε := by
  intro h
  obtain ⟨S, _, _, _, hadv⟩ := h _ _
    (adaptiveDummyAdversary (fun _ => ∅) BHNetQ BHNetR) 1
    (adaptiveDummyAdversary_polyBounded (fun _ => ∅) BHNetQ BHNetR)
  exact absurd ((advantage_bhOTP_withWriteOnce_ge_one_sub_inv F d S κ hMpos hMq []).trans
    (hadv (bhWriteOnceSepEnvGen F d M) (Polynomial.C 11)
      (bhWriteOnceSepEnvGen_polyBounded F d M) κ []))
    (not_le_of_gt hε)

/-- Full-order concrete impossibility in `AdaptiveEmulatesWithin`: rules out any error satisfying
`ε 1 (Polynomial.C 11) κ < 1 - (F.order (d κ) : ℝ≥0)⁻¹`. -/
theorem not_adaptiveEmulatesWithin_bhOTP_withWriteOnce_order
    (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) (g : Polynomial ℕ)
    (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ)
    (hε : ε 1 (Polynomial.C 11) κ < 1 - (F.order (d κ) : ℝ≥0)⁻¹) :
    ¬ AdaptiveEmulatesWithin .adaptive
        ((bhOTPChannel F d).withWriteOnce .nonErasing)
        ((fsmtGroupAdaptive F d).withWriteOnce .nonErasing) g ε :=
  not_adaptiveEmulatesWithin_bhOTP_withWriteOnce_of_bound F d g ε κ
    (Nat.Prime.one_lt (F.prime_order (d κ))).le le_rfl hε

/-- Real write-once execution game indexed by adaptive distinguishing environments for
`Game.IndistinguishableWithin`. -/
@[expose] noncomputable def bhWriteOnceRealGame (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (z : List Bool)
    (Z : AdaptiveEnvironment 2 SmtInput (List Bool) (AdaptiveNetQ 2 SmtInput BHNetQ)
      (AdaptiveNetR (List Bool) BHNetR BHWOView))
    (κ : ℕ) : Game :=
  (adaptiveExec .adaptive ((bhOTPChannel F d).withWriteOnce .nonErasing)
    (adaptiveDummyAdversary (fun _ => ∅) BHNetQ BHNetR) Z κ z).eval

/-- Ideal write-once execution game against simulator `S`, indexed by adaptive distinguishing
environments for `Game.IndistinguishableWithin`. -/
@[expose] noncomputable def bhWriteOnceIdealGame (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc)
    (S : AdaptiveAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus FsmtWOView
      (AdaptiveNetQ 2 SmtInput BHNetQ) (AdaptiveNetR (List Bool) BHNetR BHWOView))
    (z : List Bool)
    (Z : AdaptiveEnvironment 2 SmtInput (List Bool) (AdaptiveNetQ 2 SmtInput BHNetQ)
      (AdaptiveNetR (List Bool) BHNetR BHWOView))
    (κ : ℕ) : Game :=
  (adaptiveExec .adaptive ((fsmtGroupAdaptive F d).withWriteOnce .nonErasing) S Z κ z).eval

/-- General `Game.IndistinguishableWithin` impossibility over any `{Resource}` and predicate
`Within` admitting `bhWriteOnceSepEnvGen F d M` at `(κ, r)`: no simulator `S` achieves concrete
error `ε κ r < 1 - (M : ℝ≥0)⁻¹`. -/
theorem not_indistinguishableWithin_bhOTP_withWriteOnce {Resource : Type*}
    (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (S : AdaptiveAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus FsmtWOView
      (AdaptiveNetQ 2 SmtInput BHNetQ) (AdaptiveNetR (List Bool) BHNetR BHWOView))
    (z : List Bool)
    (Within : ℕ → Resource → AdaptiveEnvironment 2 SmtInput (List Bool)
      (AdaptiveNetQ 2 SmtInput BHNetQ) (AdaptiveNetR (List Bool) BHNetR BHWOView) → Prop)
    (ε : ℕ → Resource → ℝ≥0) {M : ℕ} (κ : ℕ) (r : Resource)
    (hMpos : 1 ≤ M) (hMq : M ≤ F.order (d κ))
    (hw : Within κ r (bhWriteOnceSepEnvGen F d M)) (hε : ε κ r < 1 - (M : ℝ≥0)⁻¹) :
    ¬ Game.IndistinguishableWithin (bhWriteOnceRealGame F d z)
        (bhWriteOnceIdealGame F d S z) Within ε := fun h =>
  absurd ((advantage_bhOTP_withWriteOnce_ge_one_sub_inv F d S κ hMpos hMq z).trans
    (h κ r (bhWriteOnceSepEnvGen F d M) hw)) (not_le_of_gt hε)

/-- Query-budgeted `Game.IndistinguishableWithin` impossibility: no simulator `S` achieves
concrete error `ε κ q < 1 - (M : ℝ≥0)⁻¹` against `11`-query environments (`Game.WithinQueries`)
whenever `11 ≤ q` and `1 ≤ M ≤ F.order (d κ)`. -/
theorem not_indistinguishableWithin_bhOTP_withWriteOnce_withinQueries
    (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (S : AdaptiveAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus FsmtWOView
      (AdaptiveNetQ 2 SmtInput BHNetQ) (AdaptiveNetR (List Bool) BHNetR BHWOView))
    (ε : ℕ → ℕ → ℝ≥0) {M q : ℕ} (κ : ℕ) (hq : 11 ≤ q) (hMpos : 1 ≤ M)
    (hMq : M ≤ F.order (d κ)) (hε : ε κ q < 1 - (M : ℝ≥0)⁻¹) :
    ¬ Game.IndistinguishableWithin (bhWriteOnceRealGame F d [])
        (bhWriteOnceIdealGame F d S []) Game.WithinQueries ε :=
  not_indistinguishableWithin_bhOTP_withWriteOnce F d S [] Game.WithinQueries ε κ q hMpos hMq
    (OracleComp.IsCostBounded.of_le
      ((bhWriteOnceSepEnvGen_polyBounded F d M κ []).mono (by simpa using hq))
      fun x => by cases x <;> simp) hε

/-! ### Concrete `4`-call `f_auth` vs. `f_smt` separation -/

/-- `fauth` wrapped to accept `SmtInput` directly for `F.isElem (d κ, ·)` messages. -/
@[expose] def fauthSmt (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) :
    IdealFunctionality 2 SmtInput (List Bool) AuthBackdoor (Option (List Bool)) where
  State := AuthState
  init κ _ := pure { secParam := κ }
  onInput i x s := pure (AuthState.input (fun k w => F.isElem (d k, w)) i
    (match x with | .send w => .send w | .recv => .recv) s)
  onBackdoor q s := pure (AuthState.backdoor q s)

/-- Group-domain authenticated channel wrapped as an `AdaptiveProtocol` with empty corruption
leakage beyond the ideal `fauth` channel itself. -/
@[expose] def fauthGroupAdaptive (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) :
    AdaptiveProtocol 2 SmtInput (List Bool) AuthBackdoor (Option (List Bool))
      (Option (List Bool)) :=
  (fauthSmt F d).toAdaptive (fun _ _ _ => none)

private abbrev FauthNetQ : Type := AdaptiveNetQ 2 SmtInput AuthBackdoor
private abbrev FauthNetR : Type :=
  AdaptiveNetR (List Bool) (Option (List Bool)) (Option (List Bool))
private abbrev FauthExecSpec :=
  adaptiveExecSpec 2 SmtInput (List Bool) FauthNetQ FauthNetR
private abbrev FauthIdealSim : Type 1 :=
  AdaptiveAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus (Option (List Bool))
    FauthNetQ FauthNetR

/-- Explicit `4`-call adaptive distinguishing environment (`1` coin draw + `3` oracle queries)
separating `fauthGroupAdaptive F d` from `fsmtGroupAdaptive F d`: sends a uniform `k • g`, leaks
from the network backdoor, verifies `status = ∅`, and checks exact equality with
`F.encode (d κ) (k • g)`. -/
def fauthVsFsmtSepEnv (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) (M : ℕ) :
    AdaptiveEnvironment 2 SmtInput (List Bool) (AdaptiveNetQ 2 SmtInput AuthBackdoor)
      (AdaptiveNetR (List Bool) (Option (List Bool)) (Option (List Bool))) := fun κ _ => do
  let k ← ProbOracleComp.sample (ProbComp.unifFin (M - 1))
  let wM := F.encode (d κ) ((k.val : ZMod (F.order (d κ))) • F.generator (d κ))
  let _ ← ProbOracleComp.query (spec := FauthExecSpec) (.inl (.party 0 (.send wM)))
  let r ← ProbOracleComp.query (spec := FauthExecSpec) (.inr (.net .leak))
  let c ← ProbOracleComp.query (spec := FauthExecSpec) (.inl .status)
  let c' : Finset (Fin 2) := c
  return (match r with
    | .net (some w) => decide (c' = ∅) && decide (w = wM)
    | _ => false)

/-- `fauthVsFsmtSepEnv` makes at most `4` calls (`1` coin draw and `3` oracle queries) at every
security parameter. -/
theorem fauthVsFsmtSepEnv_polyBounded (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (M : ℕ) : (fauthVsFsmtSepEnv F d M).PolyBounded (Polynomial.C 4) := fun κ _ => by
  rw [Polynomial.eval_C]
  have hk : OracleComp.IsQueryBounded
      (ProbOracleComp.sample (spec := FauthExecSpec) (ProbComp.unifFin (M - 1))) 1 := by
    rw [ProbOracleComp.sample_unifFin]; exact OracleComp.IsCostBounded.query (Sum.inl _)
  have htail (w : List Bool) : OracleComp.IsQueryBounded
      (do
        let _ ← ProbOracleComp.query (spec := FauthExecSpec) (.inl (.party 0 (.send w)))
        let r ← ProbOracleComp.query (spec := FauthExecSpec) (.inr (.net .leak))
        let c ← ProbOracleComp.query (spec := FauthExecSpec) (.inl .status)
        let c' : Finset (Fin 2) := c
        pure (match r with
          | .net (some w') => decide (c' = ∅) && decide (w' = w)
          | _ => false)) 3 :=
    qb_step _ _ 2 fun _ => qb_step _ _ 1 fun _ => qb_step _ _ 0 fun _ =>
      OracleComp.IsCostBounded.pure _ 0
  have htail' : ∀ k : Fin (M - 1 + 1), OracleComp.IsQueryBounded
      (do
        let wM := F.encode (d κ) ((k.val : ZMod (F.order (d κ))) • F.generator (d κ))
        let _ ← ProbOracleComp.query (spec := FauthExecSpec) (.inl (.party 0 (.send wM)))
        let r ← ProbOracleComp.query (spec := FauthExecSpec) (.inr (.net .leak))
        let c ← ProbOracleComp.query (spec := FauthExecSpec) (.inl .status)
        let c' : Finset (Fin 2) := c
        pure (match r with
          | .net (some w) => decide (c' = ∅) && decide (w = wM)
          | _ => false)) 3 := fun _ => htail _
  exact (OracleComp.IsCostBounded.bind hk htail').mono (by omega)

/-- Against `fauthGroupAdaptive F d` and the adaptive dummy adversary (`C₀ = ∅`),
`fauthVsFsmtSepEnv` outputs `true` with probability `1`. -/
theorem eval_adaptiveExec_fauthVsFsmtSepEnv_real (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (M κ : ℕ) (z : List Bool) :
    (adaptiveExec .adaptive (fauthGroupAdaptive F d)
      (adaptiveDummyAdversary (fun _ => ∅) AuthBackdoor (Option (List Bool)))
      (fauthVsFsmtSepEnv F d M) κ z).eval = PMF.pure true := by
  rw [adaptiveExec_dummyAdversary]
  let P := fauthGroupAdaptive F d
  let R := adaptiveRouter .adaptive P κ ∅
  change closeEval (R.link (fauthVsFsmtSepEnv F d M κ z)) = PMF.pure true
  dsimp only [Machine.link, fauthVsFsmtSepEnv]
  rw [closeEval_bind, closeEval_sample]
  have hinit : R.init.eval = PMF.pure
      (AdaptiveRouterState.mk ({ secParam := κ } : (P.machine κ).State) ∅
        (fun i => [P.view κ i { secParam := κ }])) := by
    change ProbComp.eval (pure ({ secParam := κ } : AuthState) >>= fun s₀ =>
      pure (AdaptiveRouterState.mk (P.applyInitialCorruptions κ ∅ s₀) ∅
        (fun i => [P.view κ i (P.applyInitialCorruptions κ ∅ s₀)]) : R.State)) = _
    have hfold : P.applyInitialCorruptions κ ∅ { secParam := κ } = { secParam := κ } := by
      have hfin : List.finRange 2 = [0, 1] := by decide
      simp only [AdaptiveProtocol.applyInitialCorruptions, hfin,
        P, fauthGroupAdaptive, IdealFunctionality.toAdaptive, ite_self]
      rfl
    erw [pure_bind, hfold, ProbComp.eval_pure]
    rfl
  erw [hinit, PMF.pure_bind, closeEval_map]
  erw [Machine.runFrom_bind, closeEval_bind, Machine.runFrom_sample, closeEval_map,
    closeEval_sample, PMF.bind_map, PMF.map_bind]
  refine (PMF.bind_congr_on_support _ _ _ fun k _ => ?_).trans (PMF.bind_const _ _)
  dsimp only [Function.comp_def]
  let wM := F.encode (d κ) ((k.val : ZMod (F.order (d κ))) • F.generator (d κ))
  have hvalid : F.isElem (d κ, wM) = true := F.isElem_encode _ _
  let tr0 : Fin 2 → List (Option (List Bool)) := fun i => [P.view κ i { secParam := κ }]
  let tr1 : Fin 2 → List (Option (List Bool)) :=
    fun j => tr0 j ++ [P.view κ j { secParam := κ, slot := { msg := some wM } }]
  let tr2 : Fin 2 → List (Option (List Bool)) :=
    fun j => tr1 j ++ [P.view κ j { secParam := κ, slot := { msg := some wM } }]
  have hstep1 : (R.handle (.inl (.party 0 (.send wM)))).run
      (AdaptiveRouterState.mk { secParam := κ } ∅ tr0) =
      pure (none, AdaptiveRouterState.mk { secParam := κ, slot := { msg := some wM } } ∅ tr1) := by
    dsimp only [R, P, adaptiveRouter, fauthGroupAdaptive, IdealFunctionality.toAdaptive, fauthSmt,
      AuthState.input, AuthSlot.submit, StateT.run, tr0, tr1]
    simp [hvalid]; rfl
  have hstep2 : (R.handle (.inr (.net .leak))).run
      (AdaptiveRouterState.mk { secParam := κ, slot := { msg := some wM } } ∅ tr1) =
      pure (.net (some wM),
        AdaptiveRouterState.mk { secParam := κ, slot := { msg := some wM } } ∅ tr2) := by
    dsimp only [R, P, adaptiveRouter, fauthGroupAdaptive, IdealFunctionality.toAdaptive, fauthSmt,
      AuthState.backdoor, StateT.run, AdaptiveProtocol.recordSnapshot, tr1, tr2]
    simp
  have hstep3 : (R.handle (.inl .status)).run
      (AdaptiveRouterState.mk { secParam := κ, slot := { msg := some wM } } ∅ tr2) =
      pure ((∅ : Finset (Fin 2)),
        AdaptiveRouterState.mk { secParam := κ, slot := { msg := some wM } } ∅ tr2) := rfl
  erw [Machine.runFrom_bind, Machine.runFrom_query, hstep1, pure_bind,
    Machine.runFrom_bind, Machine.runFrom_query, hstep2, pure_bind,
    Machine.runFrom_bind, Machine.runFrom_query, hstep3, pure_bind,
    Machine.runFrom_pure, closeEval_pure, PMF.pure_map]
  simp only [wM, decide_true, Bool.and_self]

private abbrev FsmtRouterState := AdaptiveRouterState SmtState (Option (List Bool)) 2

private structure FsmtNoCorruptRel (w₁ w₂ : List Bool) (r₁ r₂ : FsmtRouterState) : Prop where
  cor1 : r₁.corrupted = ∅
  cor2 : r₂.corrupted = ∅
  msg1 : r₁.inner.msg = some w₁
  msg2 : r₂.inner.msg = some w₂
  fieldsEq : { r₁.inner with msg := none } = { r₂.inner with msg := none }

private theorem fsmtNoCorruptRel_inner {w₁ w₂ : List Bool} {r₁ r₂ : FsmtRouterState}
    (h : FsmtNoCorruptRel w₁ w₂ r₁ r₂) :
    ∃ sp arm live ra del,
      r₁.inner = SmtState.mk sp (some w₁) arm live ra del ∧
      r₂.inner = SmtState.mk sp (some w₂) arm live ra del := by
  have hm1 := h.msg1; have hm2 := h.msg2; have hfl := h.fieldsEq
  cases hi1 : r₁.inner; cases hi2 : r₂.inner
  simp only [hi1, hi2] at hm1 hm2 hfl; subst hm1 hm2
  have hf := congrArg (fun s : SmtState =>
    (s.secParam, s.armed, s.live, s.receiverActive, s.delivered)) hfl
  simp only [Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨_, _, _, _, _, rfl, rfl⟩

private theorem fsmtRouter_handle_corrupted_subset (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (κ : ℕ) (init : Finset (Fin 2))
    (rq : AdaptivePartyQ 2 SmtInput ⊕ AdaptiveNetQ 2 SmtInput SmtBackdoor) (st : FsmtRouterState)
    {z : _ × FsmtRouterState}
    (hst : z ∈ (closeEval (((adaptiveRouter .adaptive (fsmtGroupAdaptive F d) κ init).handle
      rq).run st)).support) :
    st.corrupted ⊆ z.2.corrupted := by
  let Fsm := fsmtGroupAdaptive F d
  cases rq with
  | inl pq =>
    cases pq with
    | party i _ =>
      dsimp only [adaptiveRouter, StateT.run] at hst
      by_cases hi : i ∈ st.corrupted
      · simp only [hi, ↓reduceIte, fsmtGroupAdaptive, IdealFunctionality.toAdaptive, fsmt,
          StateT.run, ProbOracleComp.sample_pure] at hst
        erw [closeEval_pure, PMF.mem_support_pure_iff] at hst
        exact (congrArg (fun p => p.2.corrupted) hst).symm ▸ Finset.Subset.rfl
      · simp only [hi, ↓reduceIte] at hst
        erw [closeEval_pure, PMF.mem_support_pure_iff] at hst
        exact (congrArg (fun p => p.2.corrupted) hst).symm ▸ Finset.Subset.rfl
    | status =>
      dsimp only [adaptiveRouter, StateT.run] at hst
      erw [closeEval_pure, PMF.mem_support_pure_iff] at hst
      exact (congrArg (fun p => p.2.corrupted) hst).symm ▸ Finset.Subset.rfl
  | inr nq =>
    cases nq with
    | party i _ =>
      dsimp only [adaptiveRouter, StateT.run] at hst
      by_cases hi : i ∈ st.corrupted
      · simp only [hi, ↓reduceIte, fsmtGroupAdaptive, IdealFunctionality.toAdaptive, fsmt,
          StateT.run, ProbOracleComp.sample_pure] at hst
        erw [closeEval_pure, PMF.mem_support_pure_iff] at hst
        exact (congrArg (fun p => p.2.corrupted) hst).symm ▸ Finset.Subset.rfl
      · simp only [hi, ↓reduceIte] at hst
        erw [closeEval_pure, PMF.mem_support_pure_iff] at hst
        exact (congrArg (fun p => p.2.corrupted) hst).symm ▸ Finset.Subset.rfl
    | corrupt j =>
      dsimp only [adaptiveRouter, StateT.run] at hst
      by_cases hj : j ∈ st.corrupted <;> simp only [hj, ↓reduceIte] at hst
      · erw [closeEval_pure, PMF.mem_support_pure_iff] at hst
        exact (congrArg (fun p => p.2.corrupted) hst).symm ▸ Finset.Subset.rfl
      · erw [closeEval_pure, PMF.mem_support_pure_iff] at hst
        exact (congrArg (fun p => p.2.corrupted) hst).symm ▸ Finset.subset_insert j _
    | net _ =>
      dsimp only [adaptiveRouter, Fsm, fsmtGroupAdaptive, IdealFunctionality.toAdaptive,
        fsmt, StateT.run] at hst
      simp only [ProbOracleComp.sample_pure, pure_bind] at hst
      erw [closeEval_pure, PMF.mem_support_pure_iff] at hst
      exact (congrArg (fun p => p.2.corrupted) hst).symm ▸ Finset.Subset.rfl

private theorem fsmtExec_dead_keep (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (S : FauthIdealSim) (κ : ℕ)
    (q : AdaptivePartyQ 2 SmtInput ⊕ FauthNetQ)
    (sS : (S.machine κ).State) (rs : FsmtRouterState) (hd : decide (rs.corrupted ≠ ∅) = true)
    {out : adaptiveExecSpec 2 SmtInput (List Bool) FauthNetQ FauthNetR q}
    {sS' : (S.machine κ).State} {rs' : FsmtRouterState}
    (hx : (out, sS', rs') ∈ (closeEval (((adaptiveExecMachine .adaptive
      (fsmtGroupAdaptive F d) S κ).handle q).run (sS, rs))).support) :
    decide (rs'.corrupted ≠ ∅) = true := by
  let Fsm := fsmtGroupAdaptive F d
  rcases q with (⟨i, u⟩ | _) | nq
  · have h := adaptiveExecMachine_handle_inl_party .adaptive Fsm S κ i u sS rs
    have hx' := congrArg (fun p => (closeEval p).support) h ▸ hx
    by_cases hi : i ∈ rs.corrupted <;>
      simp only [hi, ↓reduceIte, Fsm, fsmtGroupAdaptive, IdealFunctionality.toAdaptive,
        fsmt, StateT.run, ProbOracleComp.sample_pure] at hx'
    · exact congrArg (fun x => decide (x.2.2.corrupted ≠ ∅))
        (mem_support_closeEval_pure.mp hx') ▸ hd
    · exact congrArg (fun x => decide (x.2.2.corrupted ≠ ∅))
        (mem_support_closeEval_pure.mp hx') ▸ hd
  · have h := adaptiveExecMachine_handle_inl_status .adaptive Fsm S κ sS rs
    have heq := mem_support_closeEval_pure.mp (congrArg (fun p => (closeEval p).support) h ▸ hx)
    exact congrArg (fun x => decide (x.2.2.corrupted ≠ ∅)) heq ▸ hd
  · have hm : closeEval (((adaptiveExecMachine .adaptive Fsm S κ).handle (.inr nq)).run (sS, rs)) =
        (closeEval ((adaptiveRouter .adaptive Fsm κ (S.initial κ)).runFrom
          (liftAdaptiveNet (((S.machine κ).handle nq).run sS)) rs)).map
          (Equiv.prodAssoc _ _ _) := closeEval_map _ _
    obtain ⟨p, hp, hpeq⟩ := (PMF.mem_support_map_iff _ _ _).mp (congrArg PMF.support hm ▸ hx)
    have hdeq : rs' = p.2 := (Prod.mk.inj (Prod.mk.inj hpeq).2).2.symm
    have hsub : rs.corrupted ⊆ p.2.corrupted := by
      refine Machine.mem_support_closeEval_runFrom_invariant (adaptiveRouter .adaptive Fsm κ _)
        (fun _ => True) (fun a b => a.corrupted ⊆ b.corrupted) (fun _ => Finset.Subset.rfl)
        (fun h1 h2 => h1.trans h2) _
        (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _) rs hp ?_
      exact fun rq st _ _ hst => fsmtRouter_handle_corrupted_subset F d κ (S.initial κ) rq st hst
    exact hdeq ▸ decide_eq_true fun he =>
      of_decide_eq_true hd (Finset.subset_empty.mp (hsub.trans (he ▸ Finset.Subset.rfl)))

private def fauthLeakProg (w : List Bool) : ProbOracleComp FauthExecSpec (Option (List Bool)) := do
  let _ ← ProbOracleComp.query (spec := FauthExecSpec) (.inl (.party 0 (.send w)))
  let r ← ProbOracleComp.query (spec := FauthExecSpec) (.inr (.net .leak))
  let c ← ProbOracleComp.query (spec := FauthExecSpec) (.inl .status)
  let c' : Finset (Fin 2) := c
  return match r with | .net (some w') => if c' = ∅ then some w' else none | _ => none

private theorem fsmtNoCorruptRel_backdoor (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (w₁ w₂ : List Bool) (bq : SmtBackdoor) (s₁ s₂ : FsmtRouterState)
    (hs : FsmtNoCorruptRel w₁ w₂ s₁ s₂) :
    let Fsm := fsmtGroupAdaptive F d
    (SmtState.backdoor bq s₁.inner).1 = (SmtState.backdoor bq s₂.inner).1 ∧
    FsmtNoCorruptRel w₁ w₂
      (Fsm.recordSnapshot κ (SmtState.backdoor bq s₁.inner).2 ∅ s₁.trace)
      (Fsm.recordSnapshot κ (SmtState.backdoor bq s₂.inner).2 ∅ s₂.trace) := by
  obtain ⟨sp, arm, live, ra, del, hi1, hi2⟩ := fsmtNoCorruptRel_inner hs
  rw [hi1, hi2]
  cases bq <;> simp only [SmtState.backdoor, AdaptiveProtocol.recordSnapshot] <;>
    (try split_ifs) <;> exact ⟨by simp, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

private theorem fsmtLeakRouter_couple_step (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (S : FauthIdealSim) (κ : ℕ) (w₁ w₂ wT : List Bool)
    (post : (FauthNetR × (S.machine κ).State) × FsmtRouterState →
      ProbOracleComp OracleSpec.empty (Option (List Bool)))
    (_htrap : ∀ x s₁, decide (s₁.corrupted ≠ ∅) = true → closeEval (post (x, s₁)) (some wT) = 0)
    (rq : AdaptiveNetQ 2 SmtInput SmtBackdoor)
    (s₁ s₂ : FsmtRouterState) (hs : FsmtNoCorruptRel w₁ w₂ s₁ s₂)
    (k₁ k₂ : _ → ProbOracleComp OracleSpec.empty (Option (List Bool)))
    (hcont : ∀ r t₁ t₂, FsmtNoCorruptRel w₁ w₂ t₁ t₂ →
      closeEval (k₁ (r, t₁)) (some wT) ≤ closeEval (k₂ (r, t₂)) (some wT))
    (htrap' : ∀ r t, decide (t.corrupted ≠ ∅) = true → closeEval (k₁ (r, t)) (some wT) = 0) :
    let R := adaptiveRouter .adaptive (fsmtGroupAdaptive F d) κ ∅
    closeEval (R.runFrom (ProbOracleComp.query (.inr rq)) s₁ >>= k₁) (some wT) ≤
      closeEval (R.runFrom (ProbOracleComp.query (.inr rq)) s₂ >>= k₂) (some wT) := by
  intro R
  have hstep (s : FsmtRouterState) (k : _ → ProbOracleComp OracleSpec.empty (Option (List Bool))) :
      R.runFrom (ProbOracleComp.query (.inr rq)) s >>= k = (R.handle (.inr rq)).run s >>= k :=
    congrArg (· >>= k) (Machine.runFrom_query R (.inr rq) s)
  refine le_trans (le_trans (congrArg (fun p => closeEval p (some wT)) (hstep s₁ k₁)).le ?_)
    (congrArg (fun p => closeEval p (some wT)) (hstep s₂ k₂)).symm.le
  rcases rq with ⟨i, u⟩ | j | bq
  · dsimp only [R, adaptiveRouter, StateT.run]
    simp only [hs.cor1, hs.cor2, Finset.notMem_empty, ↓reduceIte]
    exact le_trans (le_trans (congrArg (fun p => closeEval p (some wT)) (pure_bind _ k₁)).le
      (hcont (.party none) s₁ s₂ hs))
      (congrArg (fun p => closeEval p (some wT)) (pure_bind _ k₂)).symm.le
  · dsimp only [R, adaptiveRouter, StateT.run]
    simp only [hs.cor1, Finset.notMem_empty, ↓reduceIte, Finset.insert_empty]
    have hd : decide (({ s₁ with corrupted := {j} } : FsmtRouterState).corrupted ≠ ∅) = true :=
      decide_eq_true fun he => Finset.notMem_empty j (he ▸ Finset.mem_singleton_self j)
    exact (congrArg (fun p => closeEval p (some wT)) (pure_bind _ k₁)).le.trans
      ((htrap' _ { s₁ with corrupted := {j} } hd).le.trans zero_le)
  · have hp (s : FsmtRouterState) (hc : s.corrupted = ∅)
        (k : _ → ProbOracleComp OracleSpec.empty (Option (List Bool))) :
        (R.handle (.inr (.net bq))).run s >>= k =
          k (.net (SmtState.backdoor bq s.inner).1,
            (fsmtGroupAdaptive F d).recordSnapshot κ
              (SmtState.backdoor bq s.inner).2 ∅ s.trace) := by
      dsimp only [R, adaptiveRouter, fsmtGroupAdaptive, IdealFunctionality.toAdaptive, fsmt,
        StateT.run]
      simp only [hc, ProbOracleComp.sample_pure, pure_bind]; exact pure_bind _ _
    obtain ⟨hrep, hrel⟩ := fsmtNoCorruptRel_backdoor F d κ w₁ w₂ bq s₁ s₂ hs
    exact le_trans (le_trans (congrArg (fun p => closeEval p (some wT))
      (hp s₁ hs.cor1 k₁)).le (hrep ▸ hcont _ _ _ hrel))
      (congrArg (fun p => closeEval p (some wT)) (hp s₂ hs.cor2 k₂)).symm.le

private theorem fsmtLeakPost_dead_zero (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (S : FauthIdealSim) (κ : ℕ) (wT : List Bool)
    (x : FauthNetR × (S.machine κ).State) (s₁ : FsmtRouterState)
    (hd : decide (s₁.corrupted ≠ ∅) = true) :
    let Fsm := fsmtGroupAdaptive F d
    let M := adaptiveExecMachine .adaptive Fsm S κ
    closeEval (M.runFrom (do
      let c ← ProbOracleComp.query (spec := FauthExecSpec) (.inl .status)
      let c' : Finset (Fin 2) := c
      pure (match x.1 with | .net (some w') => if c' = ∅ then some w' else none | _ => none))
      (x.2, s₁) >>= fun y => pure y.1) (some wT) = 0 := by
  intro Fsm M
  erw [Machine.runFrom_bind, Machine.runFrom_query,
    adaptiveExecMachine_handle_inl_status .adaptive Fsm S κ x.2 s₁]
  erw [pure_bind, closeEval_pure, PMF.pure_apply]
  cases x.1 with
  | party _ => simp
  | corrupt _ => simp
  | net o => cases o <;> simp [of_decide_eq_true hd]

private theorem fsmtLeakRouter_couple (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (S : FauthIdealSim) (κ : ℕ) (sS : (S.machine κ).State)
    (w₁ w₂ wT : List Bool) (r₁ r₂ : FsmtRouterState) (hr : FsmtNoCorruptRel w₁ w₂ r₁ r₂) :
    let Fsm := fsmtGroupAdaptive F d
    let M := adaptiveExecMachine .adaptive Fsm S κ
    let R := adaptiveRouter .adaptive Fsm κ ∅
    let post (p : (FauthNetR × (S.machine κ).State) × FsmtRouterState) :
        ProbOracleComp OracleSpec.empty (Option (List Bool)) :=
      M.runFrom (do
        let c ← ProbOracleComp.query (spec := FauthExecSpec) (.inl .status)
        let c' : Finset (Fin 2) := c
        pure (match p.1.1 with | .net (some w') => if c' = ∅ then some w' else none | _ => none))
        (p.1.2, p.2) >>= fun y => pure y.1
    closeEval (R.runFrom (liftAdaptiveNet (((S.machine κ).handle (.net .leak)).run sS)) r₁ >>=
      post) (some wT) ≤
    closeEval (R.runFrom (liftAdaptiveNet (((S.machine κ).handle (.net .leak)).run sS)) r₂ >>=
      post) (some wT) := by
  intro Fsm M R post
  refine Machine.closeEval_runFrom_interpret_le_intertwine R R
    (fun q => ProbOracleComp.query
      (spec := adaptiveProtocolSpec 2 SmtInput (List Bool) SmtBackdoor SmtStatus
        (Option (List Bool))) (.inr q))
    (fun q => ProbOracleComp.query
      (spec := adaptiveProtocolSpec 2 SmtInput (List Bool) SmtBackdoor SmtStatus
        (Option (List Bool))) (.inr q))
    (fun _ => True) (FsmtNoCorruptRel w₁ w₂) (fun s => decide (s.corrupted ≠ ∅) = true) _
    (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _)
    r₁ r₂ hr post post (some wT) ?_ ?_ ?_ ?_
  · intro x t₁ t₂ ht
    have hs (t : FsmtRouterState) (hc : t.corrupted = ∅) :
        closeEval (post (x, t)) = PMF.pure (match x.1 with
          | .net (some w') => some w' | _ => none) := by
      dsimp only [post]
      erw [Machine.runFrom_bind, Machine.runFrom_query,
        adaptiveExecMachine_handle_inl_status .adaptive Fsm S κ x.2 t]
      rw [hc]; erw [pure_bind, closeEval_pure]
      cases x.1 with
      | party _ => rfl
      | corrupt _ => rfl
      | net o => cases o <;> simp
    rw [hs t₁ ht.cor1, hs t₂ ht.cor2]
  · exact fun x s₁ hd => fsmtLeakPost_dead_zero F d S κ wT x s₁ hd
  · intro rq s₁ z _ hd hz
    rw [Machine.runFrom_query] at hz
    have hsub := fsmtRouter_handle_corrupted_subset F d κ ∅ (.inr rq) s₁ hz
    exact decide_eq_true fun he =>
      of_decide_eq_true hd (Finset.subset_empty.mp (hsub.trans (he ▸ Finset.Subset.rfl)))
  · intro rq s₁ s₂ k₁ k₂ _ hs hcont _htrap
    exact fsmtLeakRouter_couple_step F d S κ w₁ w₂ wT post
      (fun x s₁ hd => fsmtLeakPost_dead_zero F d S κ wT x s₁ hd)
      rq s₁ s₂ hs k₁ k₂ hcont _htrap

private theorem fsmtLeak_dead_none (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (S : FauthIdealSim) (κ : ℕ) (sS : (S.machine κ).State) (w₁ wT : List Bool)
    (rs₀ : FsmtRouterState) (hd₀ : decide (rs₀.corrupted ≠ ∅) = true) :
    let M := adaptiveExecMachine .adaptive (fsmtGroupAdaptive F d) S κ
    (closeEval (M.runFrom (fauthLeakProg w₁) (sS, rs₀))).map Prod.fst (some wT) = 0 := by
  intro M
  have hi : ∀ y ∈ (closeEval (M.runFrom (fauthLeakProg w₁) (sS, rs₀))).support, y.1 = none := by
    intro y hy
    dsimp (config := { zeta := false }) only [fauthLeakProg] at hy
    have hq : closeEval (M.runFrom (fauthLeakProg w₁) (sS, rs₀)) =
        (closeEval (M.runFrom (ProbOracleComp.query (spec := FauthExecSpec)
          (.inl (.party 0 (.send w₁))) >>= fun _ =>
          ProbOracleComp.query (spec := FauthExecSpec) (.inr (.net .leak))) (sS, rs₀))).bind
          fun x => closeEval (M.runFrom (do
            let c ← ProbOracleComp.query (spec := FauthExecSpec) (.inl .status)
            let c' : Finset (Fin 2) := c
            pure (match x.1 with
              | .net (some w) => if c' = ∅ then some w else none | _ => none)) x.2) := by
      dsimp (config := { zeta := false }) only [fauthLeakProg]
      refine (congrArg closeEval ?_).trans (closeEval_bind _ _)
      refine (Machine.runFrom_bind M _ _ _).trans ?_
      have hmid : (fun p₁ : FauthExecSpec (.inl (.party 0 (.send w₁))) × M.State => M.runFrom
            (ProbOracleComp.query (spec := FauthExecSpec) (.inr (.net .leak)) >>= fun r =>
              ProbOracleComp.query (spec := FauthExecSpec) (.inl .status) >>= fun c =>
                let c' : Finset (Fin 2) := c
                pure (match r with
                  | .net (some w') => if c' = ∅ then some w' else none | _ => none)) p₁.2) =
            (fun p₁ : FauthExecSpec (.inl (.party 0 (.send w₁))) × M.State => M.runFrom
              (ProbOracleComp.query (spec := FauthExecSpec) (.inr (.net .leak))) p₁.2 >>=
              fun x => M.runFrom (do
                let c ← ProbOracleComp.query (spec := FauthExecSpec) (.inl .status)
                let c' : Finset (Fin 2) := c
                pure (match x.1 with
                  | .net (some w) => if c' = ∅ then some w else none | _ => none)) x.2) := by
        funext p₁; erw [Machine.runFrom_bind]
      refine (congrArg (_ >>= ·) hmid).trans ?_
      refine (bind_assoc _ _ _).symm.trans ?_
      exact congrArg (· >>= _) (Machine.runFrom_bind M
        (ProbOracleComp.query (spec := FauthExecSpec) (.inl (.party 0 (.send w₁))))
        (fun _ => ProbOracleComp.query (spec := FauthExecSpec) (.inr (.net .leak))) (sS, rs₀)).symm
    obtain ⟨x, hx, hy⟩ := (PMF.mem_support_bind_iff _ _ _).mp (congrArg PMF.support hq ▸ hy)
    have hdx := Machine.mem_support_closeEval_runFrom_invariant M (fun _ => True)
      (fun a b => decide (a.2.corrupted ≠ ∅) = true → decide (b.2.corrupted ≠ ∅) = true)
      (fun _ h => h) (fun h1 h2 h => h2 (h1 h)) _
      (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _)
      (sS, rs₀) hx (fun q ⟨sA, r⟩ {z} _ hz hd' => fsmtExec_dead_keep F d S κ q sA r hd' hz) hd₀
    erw [Machine.runFrom_bind, Machine.runFrom_query,
      adaptiveExecMachine_handle_inl_status .adaptive (fsmtGroupAdaptive F d) S κ x.2.1 x.2.2,
      closeEval_bind, closeEval_pure, PMF.pure_bind, Machine.runFrom_pure, closeEval_pure] at hy
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
    cases x.1 with
    | net r => cases r <;> simp [of_decide_eq_true hdx]
    | _ => simp
  rw [PMF.map_apply]
  exact tsum_eq_zero_iff.mpr fun y => by
    by_cases hy : y ∈ (closeEval (M.runFrom (fauthLeakProg w₁) (sS, rs₀))).support
    · simp [hi y hy]
    · simp [not_not.mp (mt (PMF.mem_support_iff _ y).mpr hy)]

private theorem fsmtLeak_step_honest (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (S : FauthIdealSim) (κ : ℕ) (hc0 : S.initial κ = ∅) (sS : (S.machine κ).State)
    (rs₀ : FsmtRouterState) (hrs₀ : rs₀ = AdaptiveRouterState.mk { secParam := κ } ∅
      (fun i => [(fsmtGroupAdaptive F d).view κ i { secParam := κ }]))
    (w : List Bool) (hw : F.isElem (d κ, w) = true) :
    let Fsm := fsmtGroupAdaptive F d
    let M := adaptiveExecMachine .adaptive Fsm S κ
    (closeEval (M.runFrom (fauthLeakProg w) (sS, rs₀))).map Prod.fst =
      closeEval ((adaptiveRouter .adaptive Fsm κ ∅).runFrom
        (liftAdaptiveNet (((S.machine κ).handle (.net .leak)).run sS))
        (AdaptiveRouterState.mk { secParam := κ, msg := some w } ∅
          (fun j => rs₀.trace j ++ [Fsm.view κ j { secParam := κ, msg := some w }])) >>=
        fun p => M.runFrom (do
          let c ← ProbOracleComp.query (spec := FauthExecSpec) (.inl .status)
          let c' : Finset (Fin 2) := c
          pure (match p.1.1 with
            | .net (some w') => if c' = ∅ then some w' else none
            | _ => none)) (p.1.2, p.2) >>= fun y => pure y.1) := by
  intro Fsm M
  subst hrs₀
  let initR : FsmtRouterState := AdaptiveRouterState.mk { secParam := κ } ∅
    (fun i => [Fsm.view κ i { secParam := κ }])
  let postR : FsmtRouterState := AdaptiveRouterState.mk { secParam := κ, msg := some w } ∅
    (fun j => initR.trace j ++ [Fsm.view κ j { secParam := κ, msg := some w }])
  have hp1 : (M.handle (.inl (.party 0 (.send w)))).run (sS, initR) =
      pure (none, (sS, postR)) := by
    refine (adaptiveExecMachine_handle_inl_party .adaptive Fsm S κ 0 (.send w) sS initR).trans ?_
    simp only [initR, postR, Finset.notMem_empty, ↓reduceIte, Fsm, fsmtGroupAdaptive,
      IdealFunctionality.toAdaptive, fsmtGroupReveal, fsmt, SmtState.input, StateT.run,
      ProbOracleComp.sample_pure, hw, Option.isNone_none, Bool.and_self, Bool.false_and,
      Bool.false_eq_true, pure_bind, AdaptiveProtocol.recordSnapshot]
    rfl
  have hq : M.runFrom (fauthLeakProg w) (sS, initR) =
      ((adaptiveRouter .adaptive Fsm κ ∅).runFrom
        (liftAdaptiveNet (((S.machine κ).handle (.net .leak)).run sS)) postR >>= fun p =>
        M.runFrom (do
          let c ← ProbOracleComp.query (spec := FauthExecSpec) (.inl .status)
          let c' : Finset (Fin 2) := c
          pure (match p.1.1 with
            | .net (some w') => if c' = ∅ then some w' else none
            | _ => none)) (p.1.2, p.2)) := by
    dsimp only [fauthLeakProg]
    erw [Machine.runFrom_bind, Machine.runFrom_query, hp1, pure_bind, Machine.runFrom_bind,
      Machine.runFrom_query]
    dsimp only [M, adaptiveExecMachine, Machine.comp, liftAdaptiveAdversary, Machine.liftRight,
      liftAdaptiveNet, StateT.run]
    rw [hc0, map_eq_bind_pure_comp, bind_assoc]
    dsimp only [Function.comp_def]
    congr 1
  rw [hq, ← closeEval_map]; congr 1
  simp only [map_eq_bind_pure_comp, bind_assoc]; rfl

private theorem fsmtLeak_couple (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (S : FauthIdealSim) (κ : ℕ) (sS : (S.machine κ).State) (w₁ w₂ : List Bool)
    (hw₁ : F.isElem (d κ, w₁) = true) (hw₂ : F.isElem (d κ, w₂) = true) (wT : List Bool) :
    let Fsm := fsmtGroupAdaptive F d
    let M := adaptiveExecMachine .adaptive Fsm S κ
    let rs₀ : FsmtRouterState :=
      AdaptiveRouterState.mk { secParam := κ } (S.initial κ)
        (fun i => [Fsm.view κ i { secParam := κ }])
    (closeEval (M.runFrom (fauthLeakProg w₁) (sS, rs₀))).map Prod.fst (some wT) ≤
      (closeEval (M.runFrom (fauthLeakProg w₂) (sS, rs₀))).map Prod.fst (some wT) := by
  intro Fsm M rs₀
  by_cases hc0 : S.initial κ = ∅
  · have hrs : rs₀ = AdaptiveRouterState.mk { secParam := κ } ∅
        (fun i => [Fsm.view κ i { secParam := κ }]) := by simp [rs₀, hc0]
    rw [hrs, fsmtLeak_step_honest F d S κ hc0 sS _ rfl w₁ hw₁,
      fsmtLeak_step_honest F d S κ hc0 sS _ rfl w₂ hw₂]
    exact fsmtLeakRouter_couple F d S κ sS w₁ w₂ wT _ _ ⟨rfl, rfl, rfl, rfl, rfl⟩
  · exact (fsmtLeak_dead_none F d S κ sS w₁ wT rs₀ (decide_eq_true hc0)).le.trans zero_le

private theorem fsmtLeakProg_step_eval (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (S : FauthIdealSim) (M κ : ℕ) (hMpos : 1 ≤ M) (sS : (S.machine κ).State) :
    let Fsm := fsmtGroupAdaptive F d
    let R := adaptiveExecMachine .adaptive Fsm S κ
    let ws₀ : SmtState := { secParam := κ }
    let rs₀ : FsmtRouterState :=
      AdaptiveRouterState.mk ws₀ (S.initial κ) (fun i => [Fsm.view κ i ws₀])
    let wOf (j : Fin (M - 1 + 1)) : List Bool :=
      F.encode (d κ) ((j.val : ZMod (F.order (d κ))) • F.generator (d κ))
    closeEval (R.runFrom (fauthVsFsmtSepEnv F d M κ []) (sS, rs₀)) =
      (ProbComp.unifFin (M - 1)).eval.bind fun k =>
        closeEval (R.runFrom (fauthLeakProg (wOf k) >>= fun o =>
          pure (decide (o = some (wOf k)))) (sS, rs₀)) := by
  intro Fsm R ws₀ rs₀ wOf
  have : NeZero M := ⟨by omega⟩
  have henv (k : Fin (M - 1 + 1)) :
      (do
        let _ ← ProbOracleComp.query (spec := FauthExecSpec) (.inl (.party 0 (.send (wOf k))))
        let r ← ProbOracleComp.query (spec := FauthExecSpec) (.inr (.net .leak))
        let c ← ProbOracleComp.query (spec := FauthExecSpec) (.inl .status)
        let c' : Finset (Fin 2) := c
        return (match r with
          | .net (some w) => decide (c' = ∅) && decide (w = wOf k)
          | _ => false)) =
        (fauthLeakProg (wOf k) >>= fun o => pure (decide (o = some (wOf k)))) := by
    simp (config := { zeta := false }) only [fauthLeakProg, bind_assoc]
    congr 1; funext _; congr 1; funext r; congr 1; funext c
    cases r with
    | net o =>
      cases o with
      | none => simp
      | some w =>
        have h_eq (c'' : Finset (Fin 2)) :
            (pure (decide (c'' = ∅) && decide (w = wOf k)) :
              ProbOracleComp FauthExecSpec Bool) =
            (pure (if c'' = ∅ then some w else none) >>= fun o =>
              pure (decide (o = some (wOf k)))) := by
          by_cases hc : c'' = ∅ <;> simp [hc]
        exact h_eq c
    | _ => simp
  dsimp only [fauthVsFsmtSepEnv]
  erw [Machine.runFrom_bind, closeEval_bind, Machine.runFrom_sample, closeEval_map,
    closeEval_sample, PMF.bind_map]
  exact PMF.bind_congr_on_support _ _ _ fun k _ => by
    dsimp only [Function.comp_def]; erw [henv k]

private theorem fsmtLeakProg_ideal_le_inv (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (S : FauthIdealSim) (M κ : ℕ) (hMpos : 1 ≤ M) (hMq : M ≤ F.order (d κ))
    (sS : (S.machine κ).State) :
    let Fsm := fsmtGroupAdaptive F d
    let R := adaptiveExecMachine .adaptive Fsm S κ
    let ws₀ : SmtState := { secParam := κ }
    let rs₀ : FsmtRouterState :=
      AdaptiveRouterState.mk ws₀ (S.initial κ) (fun i => [Fsm.view κ i ws₀])
    (closeEval (R.runFrom (fauthVsFsmtSepEnv F d M κ []) (sS, rs₀))).map Prod.fst true ≤
      (M : ℝ≥0∞)⁻¹ := by
  classical
  intro Fsm R ws₀ rs₀
  have : NeZero M := ⟨by omega⟩
  have hcast : M - 1 + 1 = M := Nat.sub_add_cancel hMpos
  let wOf (j : Fin (M - 1 + 1)) : List Bool :=
    F.encode (d κ) ((j.val : ZMod (F.order (d κ))) • F.generator (d κ))
  have heach (j : Fin (M - 1 + 1)) :
      (closeEval (R.runFrom (fauthLeakProg (wOf j) >>= fun o =>
        pure (decide (o = some (wOf j)))) (sS, rs₀))).map Prod.fst true =
      (closeEval (R.runFrom (fauthLeakProg (wOf j)) (sS, rs₀))).map Prod.fst (some (wOf j)) := by
    erw [Machine.runFrom_bind]
    rw [closeEval_bind, PMF.map_bind, PMF.bind_apply, PMF.map_apply]
    simp only [Machine.runFrom_pure, closeEval_pure, PMF.pure_map, PMF.pure_apply]
    exact tsum_congr fun x => by by_cases hx : x.1 = some (wOf j) <;> simp [hx, eq_comm]
  have hinj : Function.Injective (fun j : Fin (M - 1 + 1) => some (wOf j)) := by
    intro j₁ j₂ h
    have h3 := F.smul_generator_injective (d κ) (F.encode_injective (d κ) (Option.some.inj h))
    have h4 := congrArg ZMod.val h3
    have : NeZero (F.order (d κ)) := ⟨Nat.Prime.ne_zero (F.prime_order (d κ))⟩
    rw [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (lt_of_lt_of_le j₁.isLt (hcast ▸ hMq)),
      Nat.mod_eq_of_lt (lt_of_lt_of_le j₂.isLt (hcast ▸ hMq))] at h4
    exact Fin.ext h4
  have hsum : ∑ j : Fin (M - 1 + 1),
      (closeEval (R.runFrom (fauthLeakProg (wOf j) >>= fun o =>
        pure (decide (o = some (wOf j)))) (sS, rs₀))).map Prod.fst true ≤ 1 := by
    simp_rw [heach]
    refine (Finset.sum_le_sum fun j _ => fsmtLeak_couple F d S κ sS _
      (F.encode (d κ) 0) (F.isElem_encode _ _) (F.isElem_encode _ _) (wOf j)).trans ?_
    rw [← Finset.sum_image (f := (closeEval (R.runFrom (fauthLeakProg (F.encode (d κ) 0))
      (sS, rs₀))).map Prod.fst) (g := fun j => some (wOf j)) fun _ _ _ _ h => hinj h]
    exact (sum_le_tsum _).trans (PMF.tsum_coe _).le
  rw [fsmtLeakProg_step_eval F d S M κ hMpos sS, PMF.map_bind, PMF.bind_apply,
    ProbComp.eval_unifFin, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, ← Finset.mul_sum]
  calc (↑(M - 1 + 1) : ℝ≥0∞)⁻¹ * ∑ j : Fin (M - 1 + 1),
        (closeEval (R.runFrom (fauthLeakProg (wOf j) >>= fun o =>
          pure (decide (o = some (wOf j)))) (sS, rs₀))).map Prod.fst true
      ≤ (↑(M - 1 + 1) : ℝ≥0∞)⁻¹ * 1 := mul_le_mul_of_nonneg_left hsum zero_le
    _ = (M : ℝ≥0∞)⁻¹ := by rw [mul_one, hcast]

/-- For **every** unrestricted adaptive simulator `S`, the ideal execution of `fauthVsFsmtSepEnv`
against `fsmtGroupAdaptive F d` outputs `true` with probability at most `(M : ℝ≥0∞)⁻¹` whenever
`1 ≤ M ≤ F.order (d κ)`. -/
theorem eval_adaptiveExec_fauthVsFsmtSepEnv_ideal_le (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc)
    (S : AdaptiveAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus (Option (List Bool))
      (AdaptiveNetQ 2 SmtInput AuthBackdoor)
      (AdaptiveNetR (List Bool) (Option (List Bool)) (Option (List Bool))))
    {M : ℕ} (κ : ℕ) (hMpos : 1 ≤ M) (hMq : M ≤ F.order (d κ)) (z : List Bool) :
    (adaptiveExec .adaptive (fsmtGroupAdaptive F d) S
      (fauthVsFsmtSepEnv F d M) κ z).eval true ≤ (M : ℝ≥0∞)⁻¹ := by
  let Fsm := fsmtGroupAdaptive F d
  let R := adaptiveExecMachine .adaptive Fsm S κ
  let ws₀ : SmtState := { secParam := κ }
  have hfold : Fsm.applyInitialCorruptions κ (S.initial κ) ws₀ = ws₀ := by
    have hfin : List.finRange 2 = [0, 1] := by decide
    simp only [AdaptiveProtocol.applyInitialCorruptions, hfin,
      Fsm, fsmtGroupAdaptive, IdealFunctionality.toAdaptive, ite_self]
    rfl
  change closeEval (R.link (fauthVsFsmtSepEnv F d M κ z)) true ≤ (M : ℝ≥0∞)⁻¹
  dsimp only [Machine.link]
  refine (congrArg (fun p => closeEval p true)
    (sample_adaptiveExecMachine_init .adaptive Fsm S κ _)).le.trans ?_
  change closeEval (ProbOracleComp.sample (pure ws₀) >>= fun _ => _) true ≤ (M : ℝ≥0∞)⁻¹
  rw [ProbOracleComp.sample_pure, pure_bind, closeEval_bind, closeEval_sample, PMF.bind_apply]
  refine (tsum_le_tsum (g := fun sS => (S.machine κ).init.eval sS * (M : ℝ≥0∞)⁻¹) fun sS =>
    mul_le_mul' le_rfl ?_).trans ?_
  · rw [closeEval_map, hfold]
    exact fsmtLeakProg_ideal_le_inv F d S M κ hMpos hMq sS
  · rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- Concrete `4`-call separation of `fauthGroupAdaptive` vs. `fsmtGroupAdaptive`: every unrestricted
simulator has distinguishing advantage at least `1 - (M : ℝ≥0)⁻¹` when `1 ≤ M ≤ F.order (d κ)`. -/
theorem advantage_fauth_fsmt_ge_one_sub_inv (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc)
    (S : AdaptiveAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus (Option (List Bool))
      (AdaptiveNetQ 2 SmtInput AuthBackdoor)
      (AdaptiveNetR (List Bool) (Option (List Bool)) (Option (List Bool))))
    {M : ℕ} (κ : ℕ) (hMpos : 1 ≤ M) (hMq : M ≤ F.order (d κ)) (z : List Bool) :
    (1 - (M : ℝ≥0)⁻¹) ≤ adaptiveAdvantage .adaptive
      (fauthGroupAdaptive F d) (fsmtGroupAdaptive F d)
      (adaptiveDummyAdversary (fun _ => ∅) AuthBackdoor (Option (List Bool))) S
      (fauthVsFsmtSepEnv F d M) κ z :=
  advantage_one_sub_inv_of_real_pure_ideal_le hMpos
    (eval_adaptiveExec_fauthVsFsmtSepEnv_real F d M κ z)
    (eval_adaptiveExec_fauthVsFsmtSepEnv_ideal_le F d S κ hMpos hMq z)

/-- Concrete impossibility in `AdaptiveEmulatesWithin`: `fauthGroupAdaptive F d` cannot adaptively
emulate `fsmtGroupAdaptive F d` with any concrete error satisfying
`ε 1 (Polynomial.C 4) κ < 1 - M⁻¹`. -/
theorem not_adaptiveEmulatesWithin_fauth_fsmt (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (g : Polynomial ℕ) (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0)
    {M : ℕ} (κ : ℕ) (hMpos : 1 ≤ M) (hMq : M ≤ F.order (d κ))
    (hε : ε 1 (Polynomial.C 4) κ < 1 - (M : ℝ≥0)⁻¹) :
    ¬ AdaptiveEmulatesWithin .adaptive (fauthGroupAdaptive F d) (fsmtGroupAdaptive F d) g ε := by
  intro h
  obtain ⟨S, _, _, _, hadv⟩ := h _ _
    (adaptiveDummyAdversary (fun _ => ∅) AuthBackdoor (Option (List Bool))) 1
    (adaptiveDummyAdversary_polyBounded (fun _ => ∅) AuthBackdoor (Option (List Bool)))
  exact absurd ((advantage_fauth_fsmt_ge_one_sub_inv F d S κ hMpos hMq []).trans
    (hadv (fauthVsFsmtSepEnv F d M) (Polynomial.C 4) (fauthVsFsmtSepEnv_polyBounded F d M) κ []))
    (not_le_of_gt hε)

/-- Real execution game of `fauthGroupAdaptive F d` with the dummy adversary for
`Game.IndistinguishableWithin`. -/
@[expose] noncomputable def fauthGroupRealGame (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (z : List Bool)
    (Z : AdaptiveEnvironment 2 SmtInput (List Bool) (AdaptiveNetQ 2 SmtInput AuthBackdoor)
      (AdaptiveNetR (List Bool) (Option (List Bool)) (Option (List Bool))))
    (κ : ℕ) : Game :=
  (adaptiveExec .adaptive (fauthGroupAdaptive F d)
    (adaptiveDummyAdversary (fun _ => ∅) AuthBackdoor (Option (List Bool))) Z κ z).eval

/-- Ideal execution game of `fsmtGroupAdaptive F d` against simulator `S` for
`Game.IndistinguishableWithin`. -/
@[expose] noncomputable def fsmtGroupIdealGame (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc)
    (S : AdaptiveAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus (Option (List Bool))
      (AdaptiveNetQ 2 SmtInput AuthBackdoor)
      (AdaptiveNetR (List Bool) (Option (List Bool)) (Option (List Bool))))
    (z : List Bool)
    (Z : AdaptiveEnvironment 2 SmtInput (List Bool) (AdaptiveNetQ 2 SmtInput AuthBackdoor)
      (AdaptiveNetR (List Bool) (Option (List Bool)) (Option (List Bool))))
    (κ : ℕ) : Game :=
  (adaptiveExec .adaptive (fsmtGroupAdaptive F d) S Z κ z).eval

/-- General `Game.IndistinguishableWithin` separation of `fauthGroupAdaptive` vs.
`fsmtGroupAdaptive` over any `{Resource}` and `Within` admitting `fauthVsFsmtSepEnv F d M` at
`(κ, r)`. -/
theorem not_indistinguishableWithin_fauth_fsmt {Resource : Type*}
    (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (S : AdaptiveAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus (Option (List Bool))
      (AdaptiveNetQ 2 SmtInput AuthBackdoor)
      (AdaptiveNetR (List Bool) (Option (List Bool)) (Option (List Bool))))
    (z : List Bool)
    (Within : ℕ → Resource → AdaptiveEnvironment 2 SmtInput (List Bool)
      (AdaptiveNetQ 2 SmtInput AuthBackdoor)
      (AdaptiveNetR (List Bool) (Option (List Bool)) (Option (List Bool))) → Prop)
    (ε : ℕ → Resource → ℝ≥0) {M : ℕ} (κ : ℕ) (r : Resource)
    (hMpos : 1 ≤ M) (hMq : M ≤ F.order (d κ)) (hw : Within κ r (fauthVsFsmtSepEnv F d M))
    (hε : ε κ r < 1 - (M : ℝ≥0)⁻¹) :
    ¬ Game.IndistinguishableWithin (fauthGroupRealGame F d z) (fsmtGroupIdealGame F d S z)
        Within ε := fun h =>
  absurd ((advantage_fauth_fsmt_ge_one_sub_inv F d S κ hMpos hMq z).trans
    (h κ r (fauthVsFsmtSepEnv F d M) hw)) (not_le_of_gt hε)

/-- Query-budgeted `Game.IndistinguishableWithin` impossibility between `fauthGroupAdaptive` and
`fsmtGroupAdaptive` at `4 ≤ q` queries (`Game.WithinQueries`). -/
theorem not_indistinguishableWithin_fauth_fsmt_withinQueries
    (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (S : AdaptiveAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus (Option (List Bool))
      (AdaptiveNetQ 2 SmtInput AuthBackdoor)
      (AdaptiveNetR (List Bool) (Option (List Bool)) (Option (List Bool))))
    (ε : ℕ → ℕ → ℝ≥0) {M q : ℕ} (κ : ℕ) (hq : 4 ≤ q) (hMpos : 1 ≤ M)
    (hMq : M ≤ F.order (d κ)) (hε : ε κ q < 1 - (M : ℝ≥0)⁻¹) :
    ¬ Game.IndistinguishableWithin (fauthGroupRealGame F d []) (fsmtGroupIdealGame F d S [])
        Game.WithinQueries ε :=
  not_indistinguishableWithin_fauth_fsmt F d S [] Game.WithinQueries ε κ q hMpos hMq
    (OracleComp.IsCostBounded.of_le
      ((fauthVsFsmtSepEnv_polyBounded F d M κ []).mono (by simpa using hq))
      fun x => by cases x <;> simp) hε

end Cslib.Crypto.Protocols.UC
