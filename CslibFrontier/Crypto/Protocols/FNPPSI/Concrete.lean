/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.Paillier.Concrete
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.FNPPSI.Security
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel

/-!
# Concrete security, finite-control reductions, and sharpness for FNP-PSI

Establishes explicit concrete security surfaces, `< 1` operating regimes, finite-control reduction
transfers, concrete-to-asymptotic recovery, and boundary sharpness/refutation witnesses over
`CslibFrontier.Crypto.Protocols.FNPPSI` and `CslibFrontier.Crypto.Protocols.FNPPSI.Security`:

1. **Concrete correctness, `< 1` operating regime, and singleton tightness:**
   `fnpCorrectnessGame` packages `fnpRun` failure against `X ∩ Finset.image ys Finset.univ`.
   `fnpCorrectnessGame_succWithin` and `fnpCorrectnessGame_succWithin_of_desc` bound failure
   probability by `fnpCorrectnessError nX nY N = (nX * nY : ℝ≥0) / N`. At one distinct singleton
   pair `({x}, fun _ => y)` obeying `fnpUnitGuard {x} y`,
   `succProbability_fnpCorrectnessGame_singleton` shows failure probability is exactly `N⁻¹`,
   attaining `fnpCorrectnessError 1 1 N`.
2. **Concrete `0`-error server privacy and guard/injectivity sharpness:**
   `fnpServerPrivacy_indistinguishableWithin` certifies `0` distinguishing advantage between
   `fnpServerResp c ys` and `fnpSim (X ∩ Finset.image ys Finset.univ) nY` under `fnpUnitGuard` and
   injectivity of `ys`. Conversely, dropping `fnpUnitGuard` at a nontrivial divisor `p ∣ N` yields
   `fnpFactorServerDistinguisher` with exact advantage `1 - p⁻¹`
   (`advantage_fnpFactorServerDistinguisher_eq`, refuting `< 1 - p⁻¹` concrete bounds in
   `not_fnpServerPrivacy_indistinguishableWithin_of_nonUnit`) and failure probability `q⁻¹` in
   `fnpCorrectnessGame` exceeding `1 / (p * q)` (`succProbability_fnpCorrectnessGame_nonUnit_eq`);
   dropping injectivity of `ys` yields `fnpRepeatServerDistinguisher` with exact advantage `1 - N⁻¹`
   (`advantage_fnpRepeatServerDistinguisher_eq`,
   `not_fnpServerPrivacy_indistinguishableWithin_of_nonInjective`).
3. **Word-level finite-control client privacy and asymptotic recovery:**
   `exists_withinStageControl_fnpWordHybridAdversary` lifts `Encryption.WithinStageControl` across
   `fnpWordHybridAdversary` via adversary- and `n`-independent `SampleKeepStageOverhead` pairs
   (`fnpStageControlProfile`). Composing with `Paillier.Concrete` transfers concrete Paillier
   IND-CPA bounds (`fnpWordClient_indcpaControlWithin_of_paillier`) and concrete `WithinDCRControl`
   bounds (`fnpWordClient_indcpaControlWithin_of_closeTo`,
   `fnpWordClient_indcpaControlWithin_paillier`, `fnpWordClient_indcpaControlWithin_nativePaillier`)
   into `fnpConcreteClientError` and `fnpNativeConcreteClientError`, establishes sufficient `< 1`
   bounds (`fnpConcreteClientError_lt_one_of_bounds`,
   `fnpNativeConcreteClientError_lt_one_of_bounds`), and recovers uniform strict-PPT
   `Encryption.INDCPAOn` (`fnpWordClientPrivate_of_paillierControlWithin`,
   `fnpWordClientPrivate_of_dcrControlWithin`, `fnpWordClientPrivate_native_of_dcrControlWithin`).
4. **Word-level client-privacy boundaries and concrete breaks:**
   When `nX n = 0`, `advantage_fnpWordClientGame_eq_zero_of_nX_zero` shows `0` IND-CPA advantage.
   When `1 ≤ nX n`, `fnpTotientCPAAdv` distinguishes `[]` from `[0]` with advantage `1` against any
   fixed-modulus key generator (`advantage_fnpWordClientGame_totientCPAAdv_eq_one`,
   `not_fnpWordClient_indistinguishableWithin_const`) and against `Paillier.nativeKeyGen` on `n < 3`
   (`advantage_nativeFNPWordClientGame_totientCPAAdv_lt_three`).

## Main definitions

* `Cslib.Crypto.Protocols.FNPPSI.fnpCorrectnessError`,
  `Cslib.Crypto.Protocols.FNPPSI.fnpCorrectnessGame`: concrete correctness error surface and game.
* `Cslib.Crypto.Protocols.FNPPSI.fnpFactorServerDistinguisher`,
  `Cslib.Crypto.Protocols.FNPPSI.fnpRepeatServerDistinguisher`: concrete server-privacy separation
  distinguishers for missing unit-guard and injectivity hypotheses.
* `Cslib.Crypto.Protocols.FNPPSI.fnpStageControlProfile`,
  `Cslib.Crypto.Protocols.FNPPSI.fnpConcreteClientError`,
  `Cslib.Crypto.Protocols.FNPPSI.fnpNativeConcreteClientError`: finite-control profile map and
  concrete client-privacy error surfaces.
* `Cslib.Crypto.Protocols.FNPPSI.fnpTotientCPAAdv`: explicit uniform strict-PPT word-level
  client-privacy attacker using candidate factors `(p, q)`.

## Main results

* `Cslib.Crypto.Protocols.FNPPSI.fnpCorrectnessGame_succWithin`,
  `Cslib.Crypto.Protocols.FNPPSI.fnpCorrectnessGame_succWithin_of_desc`,
  `Cslib.Crypto.Protocols.FNPPSI.succProbability_fnpCorrectnessGame_singleton`,
  `Cslib.Crypto.Protocols.FNPPSI.succProbability_fnpCorrectnessGame_nonUnit_eq`: concrete
  correctness bounds, singleton attainment, and non-unit failure probability.
* `Cslib.Crypto.Protocols.FNPPSI.fnpServerPrivacy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.FNPPSI.advantage_fnpFactorServerDistinguisher_eq`,
  `Cslib.Crypto.Protocols.FNPPSI.not_fnpServerPrivacy_indistinguishableWithin_of_nonUnit`,
  `Cslib.Crypto.Protocols.FNPPSI.advantage_fnpRepeatServerDistinguisher_eq`,
  `Cslib.Crypto.Protocols.FNPPSI.not_fnpServerPrivacy_indistinguishableWithin_of_nonInjective`:
  concrete `0`-error server privacy and quantitative sharpness for `fnpUnitGuard` and injectivity.
* `Cslib.Crypto.Protocols.FNPPSI.exists_withinStageControl_fnpWordHybridAdversary`,
  `Cslib.Crypto.Protocols.FNPPSI.fnpWordClient_indcpaControlWithin_of_paillier`,
  `Cslib.Crypto.Protocols.FNPPSI.fnpWordClient_indcpaControlWithin_of_closeTo`,
  `Cslib.Crypto.Protocols.FNPPSI.fnpWordClient_indcpaControlWithin_paillier`,
  `Cslib.Crypto.Protocols.FNPPSI.fnpWordClient_indcpaControlWithin_nativePaillier`,
  `Cslib.Crypto.Protocols.FNPPSI.fnpConcreteClientError_lt_one_of_bounds`,
  `Cslib.Crypto.Protocols.FNPPSI.fnpNativeConcreteClientError_lt_one_of_bounds`: finite-control
  concrete client-privacy transfers and `< 1` parameter regimes.
* `Cslib.Crypto.Protocols.FNPPSI.fnpWordClientPrivate_of_paillierControlWithin`,
  `Cslib.Crypto.Protocols.FNPPSI.fnpWordClientPrivate_of_dcrControlWithin`,
  `Cslib.Crypto.Protocols.FNPPSI.fnpWordClientPrivate_native_of_dcrControlWithin`: asymptotic
  `Encryption.INDCPAOn` recovery from finite-control concrete bounds.
* `Cslib.Crypto.Protocols.FNPPSI.advantage_fnpWordClientGame_eq_zero_of_nX_zero`,
  `Cslib.Crypto.Protocols.FNPPSI.isPPT_fnpTotientCPAAdv`,
  `Cslib.Crypto.Protocols.FNPPSI.advantage_fnpWordClientGame_totientCPAAdv_eq_one`,
  `Cslib.Crypto.Protocols.FNPPSI.advantage_nativeFNPWordClientGame_totientCPAAdv_lt_three`,
  `Cslib.Crypto.Protocols.FNPPSI.not_fnpWordClient_indistinguishableWithin_const`: word-level
  client-privacy boundaries and concrete refutations.

## References

* M. J. Freedman, K. Nissim, B. Pinkas, *Efficient Private Matching and Set Intersection*,
  EUROCRYPT 2004 (algorithmic background as formalized in `CslibFrontier.Crypto.Protocols.FNPPSI`;
  concrete security surfaces and separation bounds are this module's formalization).
-/

public section

namespace Cslib.Crypto.Protocols.FNPPSI

open Cslib Cslib.Crypto Cslib.Probability.ControlTime
open Turing.MultiTapeTM Encoding BalancedModulus Encryption
open scoped ENNReal NNReal

/-! ### Section 1: Concrete correctness bounds, `< 1` regime, and tightness -/

/-- Concrete correctness-failure error surface `(nX * nY : ℝ≥0) / N` for FNP-PSI. -/
@[expose] noncomputable def fnpCorrectnessError (nX nY N : ℕ) : ℝ≥0 :=
  ((nX * nY : ℕ) : ℝ≥0) / N

/-- Concrete correctness game for FNP-PSI: an adversary draws `(X, ys)` and wins when `fnpRun`
outputs a set distinct from `X ∩ Finset.image ys Finset.univ`. -/
@[expose] noncomputable def fnpCorrectnessGame (N nX nY : ℕ) [NeZero N]
    (A : ProbComp (Finset (ZMod N) × (Fin nY → ZMod N))) : Game :=
  A.eval.bind fun p =>
    (ProbComp.eval (fnpRun nX p.1 p.2)).map fun out =>
      decide (out ≠ p.1 ∩ Finset.image p.2 Finset.univ)

/-- **Concrete correctness of FNP-PSI.** Whenever `N.Coprime N.totient` and every adversary input
pair `(X, ys)` has `X.card ≤ nX` and satisfies `fnpUnitGuard X (ys j)` outside `X`, `fnpRun` fails
with probability at most `fnpCorrectnessError nX nY N = (nX * nY : ℝ≥0) / N`. -/
theorem fnpCorrectnessGame_succWithin (N : ℕ → ℕ) [∀ κ, NeZero (N κ)]
    (hcop : ∀ κ, (N κ).Coprime (N κ).totient) (nX nY : ℕ → ℕ) :
    Game.SuccWithin
      (fun A κ => fnpCorrectnessGame (N κ) (nX κ) (nY κ) (A κ))
      (fun κ (_ : Unit)
        (A : ∀ κ, ProbComp (Finset (ZMod (N κ)) × (Fin (nY κ) → ZMod (N κ)))) =>
        ∀ p ∈ (A κ).eval.support,
          p.1.card ≤ nX κ ∧ ∀ j, p.2 j ∉ p.1 → fnpUnitGuard p.1 (p.2 j))
      (fun κ _ => fnpCorrectnessError (nX κ) (nY κ) (N κ)) := by
  intro κ _ A hA
  have hbound : ((A κ).eval.bind fun p => (ProbComp.eval (fnpRun (nX κ) p.1 p.2)).map fun out =>
      decide (out ≠ p.1 ∩ Finset.image p.2 Finset.univ)) true ≤
      ((nX κ * nY κ : ℕ) : ℝ≥0∞) / N κ := by
    refine Probability.PMF.bind_apply_le_on_support (A κ).eval fun p hp => ?_
    rcases hA p hp with ⟨hcard, hguard⟩
    have hle := toOuterMeasure_fnpRun_ne_inter_le (hcop κ) hcard p.2 hguard
    have hmap : ((ProbComp.eval (fnpRun (nX κ) p.1 p.2)).map
        fun out => decide (out ≠ p.1 ∩ Finset.image p.2 Finset.univ)) true =
        (ProbComp.eval (fnpRun (nX κ) p.1 p.2)).toOuterMeasure
          {out | out ≠ p.1 ∩ Finset.image p.2 Finset.univ} := by
      rw [PMF.map_apply, PMF.toOuterMeasure_apply]
      refine tsum_congr fun out => ?_
      by_cases h : out = p.1 ∩ Finset.image p.2 Finset.univ <;> simp [h]
    rw [hmap]
    refine hle.trans (ENNReal.div_le_div_right ?_ _)
    exact_mod_cast Nat.mul_le_mul hcard ((Finset.card_filter_le Finset.univ _).trans_eq
      (Finset.card_fin (nY κ)))
  ennreal_to_nnreal [Game.succProbability, fnpCorrectnessGame, fnpCorrectnessError] using hbound

/-- **Concrete correctness over balanced-modulus descriptions (`Desc`).** Automatically supplies
`NeZero d.modulus`, `gcd(N, φ(N)) = 1`, and `fnpUnitGuard` whenever all elements of `X ∪ image ys`
have least representatives strictly below `min d.p d.q`. -/
theorem fnpCorrectnessGame_succWithin_of_desc (d : ℕ → Desc) (nX nY : ℕ → ℕ) :
    Game.SuccWithin
      (fun A κ => fnpCorrectnessGame (d κ).modulus (nX κ) (nY κ) (A κ))
      (fun κ (_ : Unit)
        (A : ∀ κ, ProbComp (Finset (ZMod (d κ).modulus) × (Fin (nY κ) → ZMod (d κ).modulus))) =>
        ∀ p ∈ (A κ).eval.support,
          p.1.card ≤ nX κ ∧
            (∀ x ∈ p.1, x.val < min (d κ).p (d κ).q) ∧
            (∀ j, (p.2 j).val < min (d κ).p (d κ).q))
      (fun κ _ => fnpCorrectnessError (nX κ) (nY κ) (d κ).modulus) := by
  intro κ _ A hA
  refine fnpCorrectnessGame_succWithin (fun κ => (d κ).modulus)
    (fun κ => (d κ).coprime_totient) nX nY κ () A fun p hp => ?_
  rcases hA p hp with ⟨hcard, hx, hy⟩
  refine ⟨hcard, fun j hj => fnpUnitGuard_of_lt_min_prime (d κ).property.prime_fst
    (d κ).property.prime_snd rfl (fun z hz => ?_) hj⟩
  rcases Finset.mem_insert.mp hz with rfl | hzX
  · exact hy j
  · exact hx z hzX

private theorem eval_pi_fin1 {α : Type} [Finite α] (g : Fin 1 → ProbComp α) :
    ProbComp.eval (OracleComp.pi g) = (ProbComp.eval (g 0)).map fun a _ => a := by
  classical
  rw [ProbComp.eval_pi]
  refine PMF.ext fun f => ?_
  rw [Probability.PMF.pi_apply, Fin.prod_univ_one, PMF.map_apply]
  have heq (a : α) : (f = fun _ => a) ↔ f 0 = a :=
    ⟨fun h => congrFun h 0, fun h => funext fun i => by rw [Subsingleton.elim i 0, h]⟩
  simp only [heq]
  rw [← tsum_ite_eq (f 0) fun a => (ProbComp.eval (g 0)) a]
  exact tsum_congr fun a => by simp [eq_comm]

private theorem bind_eval_pi_fin2 {α β : Type} [Finite α] (g : Fin 2 → ProbComp α)
    (k : (Fin 2 → α) → PMF β) :
    (ProbComp.eval (OracleComp.pi g)).bind k =
      (ProbComp.eval (g 0)).bind fun a₀ =>
        (ProbComp.eval (g 1)).bind fun a₁ => k (fun i => if i = 0 then a₀ else a₁) := by
  let e : (α × α) ≃ (Fin 2 → α) :=
    { toFun := fun p i => if i = 0 then p.1 else p.2
      invFun := fun f => (f 0, f 1)
      left_inv := fun _ => rfl
      right_inv := fun f => funext fun i => by fin_cases i <;> rfl }
  rw [ProbComp.eval_pi]
  refine PMF.ext fun b => ?_
  simp only [PMF.bind_apply, Probability.PMF.pi_apply, Fin.prod_univ_two]
  rw [← e.tsum_eq]
  have hrew : (fun p : α × α =>
      (g 0).eval (e p 0) * (g 1).eval (e p 1) * k (e p) b) =
      fun p => (g 0).eval p.1 * (g 1).eval p.2 * k (fun i => if i = 0 then p.1 else p.2) b := rfl
  rw [hrew, tsum_prod (f := fun x y =>
    (g 0).eval x * (g 1).eval y * k (fun i => if i = 0 then x else y) b)]
  refine tsum_congr fun a₀ => ?_
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun a₁ => mul_assoc _ _ _

private theorem eval_fnpServerRespOne_of_mem_support {N nX : ℕ} [NeZero N]
    (hcop : N.Coprime N.totient) {X : Finset (ZMod N)} {c : Fin (nX + 1) → (ZMod (N ^ 2))ˣ}
    (hc : c ∈ (fnpClientMsg nX X).eval.support) (hX : X.card ≤ nX) (y : ZMod N) :
    (ProbComp.eval (fnpServerRespOne c y)).map (paillierDecrypt N N.totient) =
      (Probability.PMF.uniformOfFintype (ZMod N)).map
        fun r => r * Polynomial.eval y (fnpRootPoly X) + y := by
  have henc := mem_support_fnpHomEval hc hX y
  simp only [fnpServerRespOne, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.map_bind, PMF.pure_map]
  rw [← PMF.bind_pure_comp]
  refine congrArg (PMF.bind _) (funext fun r => ?_)
  have hcongr : ∀ encY ∈ (ProbComp.eval (paillierEncrypt N y)).support,
      PMF.pure (paillierDecrypt N N.totient (fnpHomEval c y ^ r.val * encY)) =
        PMF.pure (r * Polynomial.eval y (fnpRootPoly X) + y) := fun encY hencY => by
    obtain ⟨r₁, hr₁⟩ := mem_support_paillierEncrypt.1 henc
    obtain ⟨r₂, hr₂⟩ := mem_support_paillierEncrypt.1 hencY
    have hpow : fnpHomEval c y ^ r.val =
        Paillier.oneAddPowHom N (.ofAdd (r * Polynomial.eval y (fnpRootPoly X))) *
          Paillier.powSelfHom N (r₁ ^ r.val) := by
      rw [hr₁, mul_pow, ← map_pow (Paillier.oneAddPowHom N), ← map_pow (Paillier.powSelfHom N),
        ← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val]
    have hmul : fnpHomEval c y ^ r.val * encY =
        Paillier.oneAddPowHom N (.ofAdd (r * Polynomial.eval y (fnpRootPoly X) + y)) *
          Paillier.powSelfHom N (r₁ ^ r.val * r₂) := by
      rw [hpow, hr₂, mul_mul_mul_comm, ← map_mul (Paillier.oneAddPowHom N),
        ← map_mul (Paillier.powSelfHom N), ofAdd_add]
    rw [hmul, paillierDecrypt_oneAddPowHom_mul hcop, toAdd_ofAdd]
  rw [Probability.PMF.bind_congr_on_support _ _ _ hcongr, PMF.bind_const]
  rfl

private theorem eval_fnpServerResp_fin1 {N n : ℕ} [NeZero N] (c : Fin n → (ZMod (N ^ 2))ˣ)
    (y : ZMod N) {β : Type} (f : (ZMod (N ^ 2))ˣ → β) :
    (ProbComp.eval (fnpServerResp c (fun _ : Fin 1 => y))).map (fun resp => f (resp 0)) =
      (ProbComp.eval (fnpServerRespOne c y)).map f := by
  simp only [fnpServerResp, ProbComp.eval_bind, eval_pi_fin1, ProbComp.eval_uniform,
    ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, Function.comp_def]
  rw [← PMF.bind_pure_comp, PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun resp0 => ?_)
  simp [PMF.bind_const]

private theorem eval_fnpSim_empty_fin1_decrypt {N : ℕ} [NeZero N] (hcop : N.Coprime N.totient) :
    (ProbComp.eval (fnpSim (N := N) ∅ 1)).map (fun resp => paillierDecrypt N N.totient (resp 0)) =
      Probability.PMF.uniformOfFintype (ZMod N) := by
  simp only [fnpSim, Finset.toList_empty, List.getElem?_nil, fnpSimSlot, eval_pi_fin1,
    ProbComp.eval_uniform, pmf_norm]
  refine (congrArg (PMF.bind _) (funext fun u => ?_)).trans (PMF.bind_pure _)
  refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure u) fun resp hresp => by
    rw [paillierDecrypt_of_mem_support hcop hresp, PMF.bind_const]).trans (PMF.bind_const _ _)

private theorem decide_fnpClientOutput_singleton_fin1 {N : ℕ} (x : ZMod N) :
    (fun resp : Fin 1 → (ZMod (N ^ 2))ˣ => decide (fnpClientOutput {x} resp ≠ ∅)) =
      (fun u => decide (u = x)) ∘ fun resp => paillierDecrypt N N.totient (resp 0) := by
  funext resp
  have himg : Finset.image (fun j : Fin 1 => paillierDecrypt N N.totient (resp j))
      Finset.univ = {paillierDecrypt N N.totient (resp 0)} := by
    ext z
    simp [Subsingleton.elim _ (0 : Fin 1)]
  simp only [Function.comp_apply, fnpClientOutput, himg, decide_eq_decide]
  by_cases h0 : paillierDecrypt N N.totient (resp 0) = x <;> simp [h0]

private theorem natCast_ne_zero_of_lt_mul {p q : ℕ} (hp0 : 0 < p) (hq : 1 < q) :
    (p : ZMod (p * q)) ≠ 0 := fun h0 => by
  have hval := congrArg ZMod.val h0
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_mul_of_one_lt_right hp0 hq), ZMod.val_zero] at hval
  omega

/-- **Singleton correctness tightness.** For any modulus `N` with `gcd(N, φ(N)) = 1`, distinct
elements `y ≠ x` obeying `fnpUnitGuard {x} y`, and `1 ≤ nX`, `fnpCorrectnessGame N nX 1` on
`({x}, fun _ => y)` fails with probability exact `N⁻¹`, attaining `fnpCorrectnessError 1 1 N` with
zero slack. -/
theorem succProbability_fnpCorrectnessGame_singleton {N : ℕ} [NeZero N]
    (hcop : N.Coprime N.totient) {nX : ℕ} (hnX : 1 ≤ nX)
    {x y : ZMod N} (hxy : y ≠ x) (hfug : fnpUnitGuard {x} y) :
    Game.succProbability (fnpCorrectnessGame N nX 1 (pure ({x}, fun _ => y))) =
      (N : ℝ≥0)⁻¹ := by
  let ys : Fin 1 → ZMod N := fun _ => y
  have hinter : ({x} : Finset (ZMod N)) ∩ Finset.image ys Finset.univ = ∅ := by
    ext z
    simp [ys, hxy]
  have hinj : Function.Injective ys := fun _ _ _ => Subsingleton.elim _ _
  have hserv : ∀ c ∈ (ProbComp.eval (fnpClientMsg nX {x})).support,
      ProbComp.eval (fnpServerResp c ys) = ProbComp.eval (fnpSim ∅ 1) := fun c hc => by
    simpa only [hinter] using
      eval_fnpServerResp_eq_eval_fnpSim hc (by simpa using hnX) hinj fun _ _ => hfug
  have hrun : fnpCorrectnessGame N nX 1 (pure ({x}, ys)) =
      (Probability.PMF.uniformOfFintype (ZMod N)).map fun u => decide (u = x) := by
    simp only [fnpCorrectnessGame, fnpRun, hinter, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.pure_bind, PMF.map_bind, PMF.pure_map]
    rw [Probability.PMF.bind_congr_on_support _ _ _ fun c hc => by rw [hserv c hc],
      PMF.bind_const]
    rw [show (fun a : Fin 1 → (ZMod (N ^ 2))ˣ =>
        PMF.pure (decide (fnpClientOutput {x} a ≠ ∅))) =
        PMF.pure ∘ (fun resp => decide (fnpClientOutput {x} resp ≠ ∅)) from rfl,
      PMF.bind_pure_comp, decide_fnpClientOutput_singleton_fin1 x, ← PMF.map_comp,
      eval_fnpSim_empty_fin1_decrypt hcop]
  rw [hrun, Game.succProbability, Probability.PMF.map_decide_eq_apply_true,
    Probability.PMF.uniformOfFintype_apply, ZMod.card]
  simp

/-! ### Section 2: Concrete server privacy and unit-guard / injectivity sharpness -/

/-- **Concrete `0`-error server privacy for FNP-PSI.** Whenever `X.card ≤ nX`, `c` lies in the
support of `fnpClientMsg nX X`, `ys` is injective, and `fnpUnitGuard X (ys j)` holds outside `X`,
`fnpServerResp c ys` has exact distinguishing advantage `0` from `fnpSim` against arbitrary
unbounded distinguishers. -/
theorem fnpServerPrivacy_indistinguishableWithin (N : ℕ → ℕ) [∀ κ, NeZero (N κ)]
    (nX nY : ℕ → ℕ) (X : ∀ κ, Finset (ZMod (N κ))) (ys : ∀ κ, Fin (nY κ) → ZMod (N κ))
    (c : ∀ κ, Fin (nX κ + 1) → (ZMod ((N κ) ^ 2))ˣ)
    (hX : ∀ κ, (X κ).card ≤ nX κ)
    (hc : ∀ κ, c κ ∈ (ProbComp.eval (fnpClientMsg (nX κ) (X κ))).support)
    (hinj : ∀ κ, Function.Injective (ys κ))
    (hguard : ∀ κ (j : Fin (nY κ)), ys κ j ∉ X κ → fnpUnitGuard (X κ) (ys κ j)) :
    Game.IndistinguishableWithin
      (fun (D : ∀ κ, (Fin (nY κ) → (ZMod ((N κ) ^ 2))ˣ) → Game) κ =>
        (ProbComp.eval (fnpServerResp (c κ) (ys κ))).bind (D κ))
      (fun (D : ∀ κ, (Fin (nY κ) → (ZMod ((N κ) ^ 2))ˣ) → Game) κ =>
        (ProbComp.eval (fnpSim (X κ ∩ Finset.image (ys κ) Finset.univ) (nY κ))).bind (D κ))
      (fun (_ : ℕ) (_ : Unit) _ => True)
      (fun _ _ => 0) := by
  intro κ _ D _
  dsimp only
  rw [eval_fnpServerResp_eq_eval_fnpSim (hc κ) (hX κ) (hinj κ) (hguard κ), Game.advantage_self]

/-- Server-response distinguisher checking whether the decrypted response slot `0` is divisible by
a candidate factor `p`. -/
@[expose] noncomputable def fnpFactorServerDistinguisher (N t p : ℕ) :
    (Fin 1 → (ZMod (N ^ 2))ˣ) → Game :=
  fun resp => PMF.pure (decide ((paillierDecrypt N t (resp 0)).val % p = 0))

private theorem uniform_zmod_mod_eq_zero_apply_true {N d : ℕ} [NeZero N] (hd : 0 < d)
    (hdvd : d ∣ N) :
    ((Probability.PMF.uniformOfFintype (ZMod N)).map
      fun u : ZMod N => decide (u.val % d = 0)) true = (d : ℝ≥0∞)⁻¹ := by
  let q := N / d
  have hN : d * q = N := Nat.mul_div_cancel' hdvd
  have hq : 0 < q := Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) hdvd) hd
  have hcard : ({u : ZMod N | u.val % d = 0} : Finset (ZMod N)).card = q := by
    let e : Fin q ≃ {u : ZMod N // u.val % d = 0} :=
      { toFun := fun k =>
          ⟨((k.val * d : ℕ) : ZMod N), by
            have hlt : k.val * d < N :=
              (Nat.mul_lt_mul_of_pos_right k.isLt hd).trans_eq (by rw [mul_comm, hN])
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mul_mod_left]⟩
        invFun := fun u =>
          ⟨u.val.val / d, Nat.div_lt_of_lt_mul ((ZMod.val_lt u.val).trans_eq hN.symm)⟩
        left_inv := fun k => Fin.ext (by
          have hlt : k.val * d < N :=
            (Nat.mul_lt_mul_of_pos_right k.isLt hd).trans_eq (by rw [mul_comm, hN])
          rw [Fin.val_mk, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mul_div_cancel _ hd])
        right_inv := fun u => Subtype.ext (ZMod.val_injective N (by
          have hdiv : d ∣ u.val.val := Nat.dvd_of_mod_eq_zero u.property
          have hlt : u.val.val / d * d < N := by
            rw [mul_comm (u.val.val / d) d, Nat.mul_div_cancel' hdiv]
            exact ZMod.val_lt u.val
          change ((u.val.val / d * d : ℕ) : ZMod N).val = u.val.val
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, mul_comm (u.val.val / d) d,
            Nat.mul_div_cancel' hdiv])) }
    rw [← Fintype.card_subtype]
    exact (Fintype.card_congr e).symm.trans (Fintype.card_fin q)
  rw [PMF.map_apply, tsum_fintype]
  simp_rw [eq_comm (a := true), decide_eq_true_eq]
  rw [← Finset.sum_filter]
  simp_rw [Probability.PMF.uniformOfFintype_apply, ZMod.card]
  rw [Finset.sum_const, hcard, nsmul_eq_mul, ← hN, Nat.cast_mul,
    ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (ENNReal.natCast_ne_top d)), mul_left_comm,
    ENNReal.mul_inv_cancel (by exact_mod_cast hq.ne') (ENNReal.natCast_ne_top q), mul_one]

private theorem succProbability_fnpFactorServerDistinguisher_real {p q nX : ℕ}
    [NeZero (p * q)] (hcop : (p * q).Coprime (p * q).totient) (hnX : 1 ≤ nX)
    {c : Fin (nX + 1) → (ZMod ((p * q) ^ 2))ˣ}
    (hc : c ∈ (ProbComp.eval (fnpClientMsg nX ({0} : Finset (ZMod (p * q))))).support) :
    Game.succProbability ((ProbComp.eval (fnpServerResp c (fun _ : Fin 1 =>
      (p : ZMod (p * q))))).bind (fnpFactorServerDistinguisher (p * q) (p * q).totient p)) =
      1 := by
  let N := p * q
  let ys : Fin 1 → ZMod N := fun _ => (p : ZMod N)
  have hmap : (ProbComp.eval (fnpServerResp c ys)).bind
      (fnpFactorServerDistinguisher N N.totient p) =
      ((ProbComp.eval (fnpServerRespOne c (p : ZMod N))).map
        (paillierDecrypt N N.totient)).map fun v => decide (v.val % p = 0) := by
    change (ProbComp.eval (fnpServerResp c ys)).bind
        (PMF.pure ∘ fun resp =>
          decide ((paillierDecrypt N N.totient (resp 0)).val % p = 0)) = _
    rw [PMF.bind_pure_comp, PMF.map_comp]
    exact eval_fnpServerResp_fin1 c (p : ZMod N) fun x =>
      decide ((paillierDecrypt N N.totient x).val % p = 0)
  have hall : ∀ r : ZMod N,
      (r * Polynomial.eval (p : ZMod N) (fnpRootPoly {0}) + p).val % p = 0 := fun r => by
    rw [fnpRootPoly, Finset.prod_singleton, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, sub_zero]
    have heq : r * (p : ZMod N) + p = (((r.val + 1) * p : ℕ) : ZMod N) := by
      push_cast
      rw [ZMod.natCast_zmod_val]
      ring
    rw [heq, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_mul_right p q), Nat.mul_mod_left]
  change Game.succProbability ((ProbComp.eval (fnpServerResp c ys)).bind
    (fnpFactorServerDistinguisher N N.totient p)) = 1
  rw [hmap, eval_fnpServerRespOne_of_mem_support hcop hc (by simpa using hnX) (p : ZMod N),
    PMF.map_comp]
  have hconst : (Probability.PMF.uniformOfFintype (ZMod N)).map
      ((fun v : ZMod N => decide (v.val % p = 0)) ∘
        fun r => r * Polynomial.eval (p : ZMod N) (fnpRootPoly {0}) + p) = PMF.pure true := by
    refine PMF.ext fun b => ?_
    cases b
    · simp only [PMF.map_apply, Function.comp_apply, hall, decide_true, Bool.false_eq_true,
        ↓reduceIte, tsum_zero, PMF.pure_apply]
    · simp only [PMF.map_apply, Function.comp_apply, hall, decide_true, ↓reduceIte,
        Probability.PMF.uniformOfFintype_apply, ZMod.card, tsum_fintype, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, PMF.pure_apply]
      exact ENNReal.mul_inv_cancel (by exact_mod_cast NeZero.ne N) (ENNReal.natCast_ne_top N)
  rw [hconst, Game.succProbability, PMF.pure_apply]
  simp

/-- **Quantitative sharpness of `fnpUnitGuard` for server privacy.** For `N = p * q` with `1 < p`,
`1 < q`, and `gcd(N, φ(N)) = 1`, setting `X = {0}` and `ys _ = (p : ZMod N)` violates
`fnpUnitGuard {0} (p : ZMod N)` and allows `fnpFactorServerDistinguisher N N.totient p` to separate
`fnpServerResp c ys` from `fnpSim` with exact distinguishing advantage `1 - p⁻¹`. -/
theorem advantage_fnpFactorServerDistinguisher_eq {p q nX : ℕ} (hp : 1 < p) (hq : 1 < q)
    [NeZero (p * q)] (hcop : (p * q).Coprime (p * q).totient) (hnX : 1 ≤ nX)
    {c : Fin (nX + 1) → (ZMod ((p * q) ^ 2))ˣ}
    (hc : c ∈ (ProbComp.eval (fnpClientMsg nX ({0} : Finset (ZMod (p * q))))).support) :
    let N := p * q
    let ys : Fin 1 → ZMod N := fun _ => (p : ZMod N)
    ¬ fnpUnitGuard ({0} : Finset (ZMod N)) (p : ZMod N) ∧
      Game.advantage
        ((ProbComp.eval (fnpServerResp c ys)).bind (fnpFactorServerDistinguisher N N.totient p))
        ((ProbComp.eval (fnpSim ({0} ∩ Finset.image ys Finset.univ) 1)).bind
          (fnpFactorServerDistinguisher N N.totient p)) = 1 - (p : ℝ≥0)⁻¹ := by
  dsimp only
  let N := p * q
  let ys : Fin 1 → ZMod N := fun _ => (p : ZMod N)
  have hpne : (p : ZMod N) ≠ 0 := natCast_ne_zero_of_lt_mul (by omega) hq
  have hnotunit : ¬ fnpUnitGuard ({0} : Finset (ZMod N)) (p : ZMod N) := by
    rw [fnpUnitGuard, fnpRootPoly, Finset.prod_singleton, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, sub_zero, ZMod.isUnit_iff_coprime]
    intro hcop_p
    have hdvd := Nat.dvd_gcd (dvd_refl p) (dvd_mul_right p q)
    rw [hcop_p] at hdvd
    exact absurd (Nat.le_of_dvd Nat.zero_lt_one hdvd) (by omega)
  have hinter : ({0} : Finset (ZMod N)) ∩ Finset.image ys Finset.univ = ∅ := by
    ext z
    simp [ys, hpne.symm]
  have hreal : Game.succProbability
      ((ProbComp.eval (fnpServerResp c ys)).bind (fnpFactorServerDistinguisher N N.totient p)) =
      1 := succProbability_fnpFactorServerDistinguisher_real hcop hnX hc
  have hideal : Game.succProbability
      ((ProbComp.eval (fnpSim ({0} ∩ Finset.image ys Finset.univ) 1)).bind
        (fnpFactorServerDistinguisher N N.totient p)) = (p : ℝ≥0)⁻¹ := by
    rw [hinter]
    have hsim : (ProbComp.eval (fnpSim ∅ 1)).bind
        (fnpFactorServerDistinguisher N N.totient p) =
        (Probability.PMF.uniformOfFintype (ZMod N)).map fun u : ZMod N =>
          decide (u.val % p = 0) := by
      change (ProbComp.eval (fnpSim ∅ 1)).bind
          (PMF.pure ∘ fun resp =>
            decide ((paillierDecrypt N N.totient (resp 0)).val % p = 0)) = _
      rw [PMF.bind_pure_comp, show (fun resp : Fin 1 → (ZMod (N ^ 2))ˣ =>
          decide ((paillierDecrypt N N.totient (resp 0)).val % p = 0)) =
          (fun u : ZMod N => decide (u.val % p = 0)) ∘
            fun resp => paillierDecrypt N N.totient (resp 0) from rfl,
        ← PMF.map_comp, eval_fnpSim_empty_fin1_decrypt hcop]
    rw [hsim]
    ennreal_to_nnreal [Game.succProbability] using
      uniform_zmod_mod_eq_zero_apply_true (Nat.zero_lt_of_lt hp) (dvd_mul_right p q)
  refine ⟨hnotunit, ?_⟩
  have hinv : (p : ℝ≥0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hp.le)
  rw [Game.advantage, hreal, hideal, NNReal.nnDist_eq, tsub_eq_zero_of_le hinv,
    max_eq_left zero_le]

/-- Concrete server-privacy refutation for non-unit evaluation: no `Game.IndistinguishableWithin`
bound below `1 - p⁻¹` can hold when `fnpUnitGuard` fails at a divisor `p ∣ N`. -/
theorem not_fnpServerPrivacy_indistinguishableWithin_of_nonUnit {p q nX : ℕ} (hp : 1 < p)
    (hq : 1 < q) [NeZero (p * q)] (hcop : (p * q).Coprime (p * q).totient) (hnX : 1 ≤ nX)
    {c : Fin (nX + 1) → (ZMod ((p * q) ^ 2))ˣ}
    (hc : c ∈ (ProbComp.eval (fnpClientMsg nX ({0} : Finset (ZMod (p * q))))).support)
    {ε : ℝ≥0} (hε : ε < 1 - (p : ℝ≥0)⁻¹) :
    let N := p * q
    let ys : Fin 1 → ZMod N := fun _ => (p : ZMod N)
    ¬ Game.IndistinguishableWithin
      (fun (D : (Fin 1 → (ZMod (N ^ 2))ˣ) → Game) _ =>
        (ProbComp.eval (fnpServerResp c ys)).bind D)
      (fun (D : (Fin 1 → (ZMod (N ^ 2))ˣ) → Game) _ =>
        (ProbComp.eval (fnpSim ({0} ∩ Finset.image ys Finset.univ) 1)).bind D)
      (fun (_ : ℕ) (_ : Unit) _ => True)
      (fun _ _ => ε) := by
  dsimp only
  refine Game.IndistinguishableWithin.not_of_lt 0 ()
    (fnpFactorServerDistinguisher (p * q) (p * q).totient p) trivial ?_
  simpa only [(advantage_fnpFactorServerDistinguisher_eq hp hq hcop hnX hc).2] using hε

private theorem eval_fnpCorrectnessGame_nonUnit_eq {p q nX : ℕ} (hp : 1 < p) (hq : 1 < q)
    [NeZero (p * q)] (hcop : (p * q).Coprime (p * q).totient) (hnX : 1 ≤ nX) :
    fnpCorrectnessGame (p * q) nX 1 (pure ({0}, fun _ : Fin 1 => (p : ZMod (p * q)))) =
      (Probability.PMF.uniformOfFintype (ZMod (p * q))).map fun u : ZMod (p * q) =>
        decide (u.val % q = 0) := by
  let N := p * q
  let ys : Fin 1 → ZMod N := fun _ => (p : ZMod N)
  have hpne : (p : ZMod N) ≠ 0 := natCast_ne_zero_of_lt_mul (by omega) hq
  have hinter : ({0} : Finset (ZMod N)) ∩ Finset.image ys Finset.univ = ∅ := by
    ext z
    simp [ys, hpne.symm]
  have hperm : ∀ c ∈ (ProbComp.eval (fnpClientMsg nX ({0} : Finset (ZMod N)))).support,
      ((ProbComp.eval (fnpServerResp c ys)).map fun resp =>
        decide (fnpClientOutput {0} resp ≠ ∅)) =
        ((Probability.PMF.uniformOfFintype (ZMod N)).map fun r : ZMod N =>
          decide (r * (p : ZMod N) + (p : ZMod N) = 0)) := by
    intro c hc
    rw [decide_fnpClientOutput_singleton_fin1 (0 : ZMod N)]
    change (ProbComp.eval (fnpServerResp c (fun _ : Fin 1 => (p : ZMod N)))).map
      (fun resp => ((fun u => decide (u = 0)) ∘ paillierDecrypt N N.totient) (resp 0)) = _
    rw [eval_fnpServerResp_fin1 c (p : ZMod N) _, ← PMF.map_comp,
      eval_fnpServerRespOne_of_mem_support hcop hc (by simpa using hnX) (p : ZMod N),
      PMF.map_comp]
    simp only [fnpRootPoly, Finset.prod_singleton, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, sub_zero, Function.comp_def]
    rfl
  have hrun : fnpCorrectnessGame N nX 1 (pure ({0}, ys)) =
      (Probability.PMF.uniformOfFintype (ZMod N)).map fun r : ZMod N =>
        decide (r * (p : ZMod N) + (p : ZMod N) = 0) := by
    simp only [fnpCorrectnessGame, fnpRun, hinter, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.pure_bind, PMF.map_bind, PMF.pure_map]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ =>
      (Probability.PMF.uniformOfFintype (ZMod N)).map fun r : ZMod N =>
        decide (r * (p : ZMod N) + (p : ZMod N) = 0)) fun c hc => ?_).trans (PMF.bind_const _ _)
    rw [show (fun a : Fin 1 → (ZMod (N ^ 2))ˣ =>
        PMF.pure (decide (fnpClientOutput {0} a ≠ ∅))) =
        PMF.pure ∘ (fun resp => decide (fnpClientOutput {0} resp ≠ ∅)) from rfl,
      PMF.bind_pure_comp, hperm c hc]
  have hmul : ∀ u : ZMod N, (u * (p : ZMod N) = 0) ↔ u.val % q = 0 := fun u => by
    have hcast : u * (p : ZMod N) = ((u.val * p : ℕ) : ZMod N) := by simp
    rw [hcast, ZMod.natCast_eq_zero_iff]
    refine ⟨fun hdvd => Nat.mod_eq_zero_of_dvd (Nat.dvd_of_mul_dvd_mul_right
      (Nat.zero_lt_of_lt hp) (by simpa [N, mul_comm] using hdvd)), fun hmod => ?_⟩
    rcases Nat.dvd_of_mod_eq_zero hmod with ⟨k, hk⟩
    exact ⟨k, by
      rw [hk]
      dsimp [N]
      ring⟩
  change fnpCorrectnessGame N nX 1 (pure ({0}, ys)) = _
  rw [hrun, show (fun r : ZMod N => decide (r * (p : ZMod N) + (p : ZMod N) = 0)) =
      fun r => decide ((r + 1) * (p : ZMod N) = 0) from
    funext fun r => by simp [add_mul, one_mul], ← PMF.bind_pure_comp]
  relabel_uniform (Equiv.addRight (1 : ZMod N)) with r
  simp only [Equiv.coe_addRight, hmul]
  rfl

/-- **Correctness failure under `fnpUnitGuard` violation.** At `N = p * q` (`1 < p`, `1 < q`,
`gcd(N, φ(N)) = 1`), `X = {0}` and `ys _ = (p : ZMod N)` produce false positive `{0} ≠ ∅` with
probability exact `q⁻¹` (strictly exceeding `1 / (p * q)`). -/
theorem succProbability_fnpCorrectnessGame_nonUnit_eq {p q nX : ℕ} (hp : 1 < p) (hq : 1 < q)
    [NeZero (p * q)] (hcop : (p * q).Coprime (p * q).totient) (hnX : 1 ≤ nX) :
    let N := p * q
    Game.succProbability
      (fnpCorrectnessGame N nX 1 (pure ({0}, fun _ : Fin 1 => (p : ZMod N)))) = (q : ℝ≥0)⁻¹ := by
  dsimp only
  change (fnpCorrectnessGame (p * q) nX 1
    (pure ({0}, fun _ : Fin 1 => (p : ZMod (p * q))))).succProbability = (q : ℝ≥0)⁻¹
  rw [eval_fnpCorrectnessGame_nonUnit_eq hp hq hcop hnX]
  ennreal_to_nnreal [Game.succProbability] using
    uniform_zmod_mod_eq_zero_apply_true (Nat.zero_lt_of_lt hq) (dvd_mul_left q p)

/-- Server-response distinguisher testing whether both response slots decrypt to `0`. -/
@[expose] noncomputable def fnpRepeatServerDistinguisher (N t : ℕ) :
    (Fin 2 → (ZMod (N ^ 2))ˣ) → Game :=
  fun resp => PMF.pure
    (decide (paillierDecrypt N t (resp 0) = 0 ∧ paillierDecrypt N t (resp 1) = 0))

private theorem bind_fnpRepeatServerDistinguisher_pi {N : ℕ}
    (g : Fin 2 → ProbComp (ZMod (N ^ 2))ˣ) :
    ((ProbComp.eval (OracleComp.pi g)).bind fun resp =>
      (ProbComp.eval (ProbComp.uniform (Equiv.Perm (Fin 2)))).bind fun π =>
        fnpRepeatServerDistinguisher N N.totient (resp ∘ π)) =
      (ProbComp.eval (g 0)).bind fun c₀ =>
        (ProbComp.eval (g 1)).map fun c₁ =>
          decide (paillierDecrypt N N.totient c₀ = 0 ∧
            paillierDecrypt N N.totient c₁ = 0) := by
  have hperm (f : Fin 2 → (ZMod (N ^ 2))ˣ) (π : Equiv.Perm (Fin 2)) :
      (paillierDecrypt N N.totient (f (π 0)) = 0 ∧ paillierDecrypt N N.totient (f (π 1)) = 0) ↔
        (paillierDecrypt N N.totient (f 0) = 0 ∧ paillierDecrypt N N.totient (f 1) = 0) := by
    have hne : π 0 ≠ π 1 := π.injective.ne (by decide)
    have hfin (x : Fin 2) : x = 0 ∨ x = 1 := by
      rcases x with ⟨_ | _ | _, hx⟩ <;> [exact Or.inl rfl; exact Or.inr rfl; omega]
    rcases hfin (π 0) with h0 | h0 <;> rcases hfin (π 1) with h1 | h1 <;> simp_all [and_comm]
  have hcongr (resp : Fin 2 → (ZMod (N ^ 2))ˣ) :
      ((ProbComp.eval (ProbComp.uniform (Equiv.Perm (Fin 2)))).bind fun π =>
        fnpRepeatServerDistinguisher N N.totient (resp ∘ π)) =
        PMF.pure (decide (paillierDecrypt N N.totient (resp 0) = 0 ∧
          paillierDecrypt N N.totient (resp 1) = 0)) := by
    have heq : ∀ π : Equiv.Perm (Fin 2),
        fnpRepeatServerDistinguisher N N.totient (resp ∘ π) =
          PMF.pure (decide (paillierDecrypt N N.totient (resp 0) = 0 ∧
            paillierDecrypt N N.totient (resp 1) = 0)) := fun π => by
      simp [fnpRepeatServerDistinguisher, hperm resp π]
    simp [heq, PMF.bind_const]
  simp_rw [hcongr]
  rw [bind_eval_pi_fin2]
  exact congrArg (PMF.bind _) (funext fun _ => PMF.bind_pure_comp _ _)

private theorem succProbability_fnpRepeatServerDistinguisher_real {N nX : ℕ} [NeZero N]
    (hcop : N.Coprime N.totient) (hnX : 1 ≤ nX) {c : Fin (nX + 1) → (ZMod (N ^ 2))ˣ}
    (hc : c ∈ (ProbComp.eval (fnpClientMsg nX ({0} : Finset (ZMod N)))).support) :
    Game.succProbability ((ProbComp.eval (fnpServerResp c (fun _ : Fin 2 => (0 : ZMod N)))).bind
      (fnpRepeatServerDistinguisher N N.totient)) = 1 := by
  let ys : Fin 2 → ZMod N := fun _ => 0
  have hserv0 : ((ProbComp.eval (fnpServerRespOne c 0)).map
      (paillierDecrypt N N.totient)) = PMF.pure 0 := by
    rw [eval_fnpServerRespOne_of_mem_support hcop hc (by simpa using hnX) 0]
    simp only [fnpRootPoly, Finset.prod_singleton, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, sub_zero, mul_zero, zero_add]
    exact PMF.map_const _ 0
  have hdec_supp : ∀ resp₀ ∈ (ProbComp.eval (fnpServerRespOne c 0)).support,
      paillierDecrypt N N.totient resp₀ = 0 := fun resp₀ hresp₀ => by
    have hmem : paillierDecrypt N N.totient resp₀ ∈
        ((ProbComp.eval (fnpServerRespOne c 0)).map (paillierDecrypt N N.totient)).support :=
      (PMF.mem_support_map_iff _ _ _).mpr ⟨resp₀, hresp₀, rfl⟩
    simpa [hserv0] using hmem
  have hcongr : (ProbComp.eval (fnpServerResp c ys)).bind
      (fnpRepeatServerDistinguisher N N.totient) = PMF.pure true := by
    simp only [fnpServerResp, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, PMF.bind_bind]
    rw [bind_fnpRepeatServerDistinguisher_pi]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun c₀ hc₀ =>
      ?_).trans (PMF.bind_const _ _)
    rw [← PMF.bind_pure_comp]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun c₁ hc₁ =>
      ?_).trans (PMF.bind_const _ _)
    simp [hdec_supp c₀ hc₀, hdec_supp c₁ hc₁]
  change Game.succProbability
    ((ProbComp.eval (fnpServerResp c ys)).bind (fnpRepeatServerDistinguisher N N.totient)) = 1
  rw [hcongr]
  simp [Game.succProbability]

private theorem succProbability_fnpRepeatServerDistinguisher_ideal {N : ℕ} [NeZero N]
    (hcop : N.Coprime N.totient) :
    Game.succProbability
      ((ProbComp.eval (fnpSim ({0} : Finset (ZMod N)) 2)).bind
        (fnpRepeatServerDistinguisher N N.totient)) = (N : ℝ≥0)⁻¹ := by
  have hlist : ({0} : Finset (ZMod N)).toList = [0] := Finset.toList_singleton 0
  have hmap : (ProbComp.eval (fnpSim ({0} : Finset (ZMod N)) 2)).bind
      (fnpRepeatServerDistinguisher N N.totient) =
      (Probability.PMF.uniformOfFintype (ZMod N)).map fun u : ZMod N => decide (u = 0) := by
    simp only [fnpSim, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, PMF.bind_bind]
    rw [bind_fnpRepeatServerDistinguisher_pi, hlist]
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, List.getElem?_cons_zero,
      List.getElem?_cons_succ, List.getElem?_nil, fnpSimSlot, ProbComp.eval_bind,
      ProbComp.eval_uniform]
    rw [Probability.PMF.bind_congr_on_support _ _ (fun _ =>
      (Probability.PMF.uniformOfFintype (ZMod N)).map fun u : ZMod N => decide (u = 0))
        fun c₀ hc₀ => ?_]
    · exact PMF.bind_const _ _
    · rw [paillierDecrypt_of_mem_support hcop hc₀]
      simp only [true_and]
      rw [← PMF.bind_pure_comp, PMF.bind_bind]
      refine congrArg (PMF.bind _) (funext fun u => ?_)
      refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure (decide (u = 0)))
        fun c₁ hc₁ => ?_).trans (PMF.bind_const _ _)
      simp [paillierDecrypt_of_mem_support hcop hc₁]
  rw [hmap, Game.succProbability, Probability.PMF.map_decide_eq_apply_true,
    Probability.PMF.uniformOfFintype_apply, ZMod.card]
  simp

/-- **Quantitative sharpness of `Function.Injective ys` for server privacy.** For any `1 < N`
with `gcd(N, φ(N)) = 1`, `X = {0}`, and repeated non-injective query vector `ys = ![0, 0]`,
`fnpRepeatServerDistinguisher N N.totient` separates `fnpServerResp c ys` from `fnpSim {0} 2`
with exact distinguishing advantage `1 - N⁻¹`. -/
theorem advantage_fnpRepeatServerDistinguisher_eq {N nX : ℕ} (hN : 1 < N) [NeZero N]
    (hcop : N.Coprime N.totient) (hnX : 1 ≤ nX)
    {c : Fin (nX + 1) → (ZMod (N ^ 2))ˣ}
    (hc : c ∈ (ProbComp.eval (fnpClientMsg nX ({0} : Finset (ZMod N)))).support) :
    let ys : Fin 2 → ZMod N := fun _ => 0
    ¬ Function.Injective ys ∧
      Game.advantage
        ((ProbComp.eval (fnpServerResp c ys)).bind (fnpRepeatServerDistinguisher N N.totient))
        ((ProbComp.eval (fnpSim ({0} ∩ Finset.image ys Finset.univ) 2)).bind
          (fnpRepeatServerDistinguisher N N.totient)) = 1 - (N : ℝ≥0)⁻¹ := by
  dsimp only
  let ys : Fin 2 → ZMod N := fun _ => 0
  have hninj : ¬ Function.Injective ys := fun hinj => absurd (@hinj 0 1 rfl) (by decide)
  have hinter : ({0} : Finset (ZMod N)) ∩ Finset.image ys Finset.univ = {0} := by
    ext z
    simp [ys]
  have hreal : Game.succProbability
      ((ProbComp.eval (fnpServerResp c ys)).bind (fnpRepeatServerDistinguisher N N.totient)) =
      1 := succProbability_fnpRepeatServerDistinguisher_real hcop hnX hc
  have hideal : Game.succProbability
      ((ProbComp.eval (fnpSim ({0} ∩ Finset.image ys Finset.univ) 2)).bind
        (fnpRepeatServerDistinguisher N N.totient)) = (N : ℝ≥0)⁻¹ := by
    rw [hinter]
    exact succProbability_fnpRepeatServerDistinguisher_ideal hcop
  refine ⟨hninj, ?_⟩
  have hinv : (N : ℝ≥0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hN.le)
  rw [Game.advantage, hreal, hideal, NNReal.nnDist_eq, tsub_eq_zero_of_le hinv,
    max_eq_left zero_le]

/-- Concrete server-privacy refutation for repeated non-injective queries: no
`Game.IndistinguishableWithin` bound below `1 - N⁻¹` can hold on `ys = ![0, 0]`. -/
theorem not_fnpServerPrivacy_indistinguishableWithin_of_nonInjective {N nX : ℕ} (hN : 1 < N)
    [NeZero N] (hcop : N.Coprime N.totient) (hnX : 1 ≤ nX)
    {c : Fin (nX + 1) → (ZMod (N ^ 2))ˣ}
    (hc : c ∈ (ProbComp.eval (fnpClientMsg nX ({0} : Finset (ZMod N)))).support)
    {ε : ℝ≥0} (hε : ε < 1 - (N : ℝ≥0)⁻¹) :
    let ys : Fin 2 → ZMod N := fun _ => 0
    ¬ Game.IndistinguishableWithin
      (fun (D : (Fin 2 → (ZMod (N ^ 2))ˣ) → Game) _ =>
        (ProbComp.eval (fnpServerResp c ys)).bind D)
      (fun (D : (Fin 2 → (ZMod (N ^ 2))ˣ) → Game) _ =>
        (ProbComp.eval (fnpSim ({0} ∩ Finset.image ys Finset.univ) 2)).bind D)
      (fun (_ : ℕ) (_ : Unit) _ => True)
      (fun _ _ => ε) := by
  dsimp only
  refine Game.IndistinguishableWithin.not_of_lt 0 ()
    (fnpRepeatServerDistinguisher N N.totient) trivial ?_
  simpa only [(advantage_fnpRepeatServerDistinguisher_eq hN hcop hnX hc).2] using hε

/-! ### Section 3: Word-level finite-control client privacy and asymptotic recovery -/

/-- Lift a two-stage `StageControlProfile` through separate `choose` and `guess`
`SampleKeepStageOverhead` constants for `fnpWordHybridAdversary`. -/
@[expose] def fnpStageControlProfile (ovC ovG : SampleKeepStageOverhead)
    (B : StageControlProfile) : StageControlProfile where
  choose := ovC.controlProfile B.choose
  guess := ovG.controlProfile B.guess

/-- Polynomial closure of `(fnpStageControlProfile ovC ovG B).choose.profile`. -/
theorem fnpStageControlProfile_choose_polynomiallyBounded
    (ovC ovG : SampleKeepStageOverhead) {B : StageControlProfile}
    (hB : PolynomiallyBounded B.choose.profile) :
    PolynomiallyBounded (fnpStageControlProfile ovC ovG B).choose.profile :=
  ovC.polynomiallyBounded_profile hB

/-- Polynomial closure of `(fnpStageControlProfile ovC ovG B).guess.profile`. -/
theorem fnpStageControlProfile_guess_polynomiallyBounded
    (ovC ovG : SampleKeepStageOverhead) {B : StageControlProfile}
    (hB : PolynomiallyBounded B.guess.profile) :
    PolynomiallyBounded (fnpStageControlProfile ovC ovG B).guess.profile :=
  ovG.polynomiallyBounded_profile hB

/-- **Finite-control reduction lift for `fnpWordHybridAdversary`:** there exist fixed overheads
`ovC, ovG : SampleKeepStageOverhead` (independent of `adversary`, `n`, and `B`) lifting every
`WithinStageControl (encList encNat) n B adversary` attacker to `WithinStageControl encNat n
(fnpStageControlProfile ovC ovG B) (fnpWordHybridAdversary nX adversary)`. -/
theorem exists_withinStageControl_fnpWordHybridAdversary {nX : ℕ → ℕ}
    (hnX : ComputableInPolyTime nX encUnary encUnary) :
    ∃ ovC ovG : SampleKeepStageOverhead,
      ∀ (n : ℕ) (adversary : AdversaryOf (List ℕ)) (B : StageControlProfile),
        WithinStageControl (encList encNat) n B adversary →
        WithinStageControl encNat n (fnpStageControlProfile ovC ovG B)
          (fnpWordHybridAdversary nX adversary) := by
  obtain ⟨postC, hpostC, hdecompC⟩ := exists_fnpWordHybridAdversary_choose_decomp hnX
  have hsampC : Probability.IsPPTOn (encProd encUnary encBits) encUnary
      (fun x => ProbComp.sampleDyadicIndex (nX x.1 + 1)) := by
    have hbd : ComputableInPolyTime (fun x : ℕ × List Bool => nX x.1 + 1)
        (encProd encUnary encBits) encUnary := by fun_prop
    exact Probability.isPPTOn_sampleDyadicIndex hbd
  obtain ⟨ovC, _, _, _, _, hC⟩ := exists_withinControlProfile_sampleKeepPrepPost hsampC
    (by fun_prop : ComputableInPolyTime (fun z : (ℕ × List Bool) × ℕ => z.1) _ _) hpostC
  obtain ⟨sampG, prepG, postG, hsampG, hprepG, hpostG, hdecompG⟩ :=
    exists_fnpWordHybridAdversary_guess_decomp
  obtain ⟨ovG, _, _, _, _, hG⟩ :=
    exists_withinControlProfile_sampleKeepPrepPost hsampG hprepG hpostG
  refine ⟨ovC, ovG, fun n adversary B ⟨hchoose, hguess⟩ => ⟨?_, ?_⟩⟩
  · refine (hC n B.choose (fun x => adversary.choose x.1 x.2) hchoose).congr fun ⟨k, pk⟩ => ?_
    exact (hdecompC adversary k pk).symm
  · refine (hG n B.guess (fun ⟨k, st, ct⟩ => adversary.guess k st ct) hguess).congr
      fun ⟨k, st, ct⟩ => ?_
    exact (hdecompG nX adversary k st ct).symm

/-- Concrete finite-control client-privacy error surface for `Paillier.keyGen gen`
(`dyadicSize (d + 1) * (2 * εDCR + 10 / 2 ^ n)`). -/
@[expose] noncomputable def fnpConcreteClientError (d : ℕ) (εDCR : ℝ≥0) (n : ℕ) : ℝ≥0 :=
  (Probability.dyadicSize (d + 1) : ℝ≥0) * (2 * εDCR + 10 / 2 ^ n)

/-- Concrete finite-control client-privacy error surface for `Paillier.nativeKeyGen`
(`dyadicSize (d + 1) * (2 * εDCR + (12 * n ^ 2 + 12 * n + 14) / 2 ^ n)`). -/
@[expose] noncomputable def fnpNativeConcreteClientError (d : ℕ) (εDCR : ℝ≥0) (n : ℕ) : ℝ≥0 :=
  (Probability.dyadicSize (d + 1) : ℝ≥0) *
    (2 * εDCR + ((12 * n ^ 2 + 12 * n + 14 : ℕ) : ℝ≥0) / 2 ^ n)

private theorem fnpClientError_lt_one_of_parts {d n k : ℕ} {εDCR : ℝ≥0}
    (hε : 2 * (Probability.dyadicSize (d + 1) : ℝ≥0) * εDCR ≤ 1 / 2)
    (hpow : 2 * Probability.dyadicSize (d + 1) * k < 2 ^ n) :
    (Probability.dyadicSize (d + 1) : ℝ≥0) * (2 * εDCR + (k : ℝ≥0) / 2 ^ n) < 1 := by
  have h1 : (Probability.dyadicSize (d + 1) : ℝ≥0) * (2 * εDCR) ≤ 1 / 2 := by
    calc (Probability.dyadicSize (d + 1) : ℝ≥0) * (2 * εDCR)
        = 2 * (Probability.dyadicSize (d + 1) : ℝ≥0) * εDCR := by ring
      _ ≤ 1 / 2 := hε
  have h2 : (Probability.dyadicSize (d + 1) : ℝ≥0) * ((k : ℝ≥0) / 2 ^ n) < 1 / 2 := by
    rw [← mul_div_assoc, div_lt_iff₀ (pow_pos (by norm_num) n)]
    have hcast : ((2 * Probability.dyadicSize (d + 1) * k : ℕ) : ℝ≥0) < (2 : ℝ≥0) ^ n := by
      exact_mod_cast hpow
    calc (Probability.dyadicSize (d + 1) : ℝ≥0) * (k : ℝ≥0)
        = ((2 * Probability.dyadicSize (d + 1) * k : ℕ) : ℝ≥0) * (1 / 2) := by
          push_cast
          ring
      _ < (2 : ℝ≥0) ^ n * (1 / 2) := mul_lt_mul_of_pos_right hcast (by norm_num)
      _ = 1 / 2 * (2 : ℝ≥0) ^ n := by ring
  rw [mul_add]
  exact (add_lt_add_of_le_of_lt h1 h2).trans_eq (by norm_num)

/-- Sufficient non-vacuous `< 1` operating regime for `fnpConcreteClientError`: when
`2 * dyadicSize (d + 1) * εDCR ≤ 1 / 2` and `20 * dyadicSize (d + 1) < 2 ^ n`,
`fnpConcreteClientError d εDCR n < 1`. -/
theorem fnpConcreteClientError_lt_one_of_bounds {d n : ℕ} {εDCR : ℝ≥0}
    (hε : 2 * (Probability.dyadicSize (d + 1) : ℝ≥0) * εDCR ≤ 1 / 2)
    (hpow : 20 * Probability.dyadicSize (d + 1) < 2 ^ n) :
    fnpConcreteClientError d εDCR n < 1 :=
  fnpClientError_lt_one_of_parts hε
    (Nat.mul_right_comm 2 (Probability.dyadicSize (d + 1)) 10 ▸ hpow)

/-- Sufficient non-vacuous `< 1` operating regime for `fnpNativeConcreteClientError`: when
`2 * dyadicSize (d + 1) * εDCR ≤ 1 / 2` and
`2 * dyadicSize (d + 1) * (12 * n ^ 2 + 12 * n + 14) < 2 ^ n`,
`fnpNativeConcreteClientError d εDCR n < 1`. -/
theorem fnpNativeConcreteClientError_lt_one_of_bounds {d n : ℕ} {εDCR : ℝ≥0}
    (hε : 2 * (Probability.dyadicSize (d + 1) : ℝ≥0) * εDCR ≤ 1 / 2)
    (hpow : 2 * Probability.dyadicSize (d + 1) * (12 * n ^ 2 + 12 * n + 14) < 2 ^ n) :
    fnpNativeConcreteClientError d εDCR n < 1 :=
  fnpClientError_lt_one_of_parts hε hpow

/-- **Finite-control concrete client-privacy transfer from Paillier IND-CPA.** Lifts any concrete
`Game.IndistinguishableWithin` bound for Paillier (`Paillier.validMessages`, `keyGen`,
`Paillier.encrypt`) against `WithinStageControl encNat` into FNP-PSI word-level client privacy
with loss `dyadicSize (nX n + 1)` and adversary-independent stage overheads `ovC, ovG`. -/
theorem fnpWordClient_indcpaControlWithin_of_paillier {nX : ℕ → ℕ}
    (hnX : ComputableInPolyTime nX encUnary encUnary)
    (keyGen : ℕ → ProbComp (List Bool × List Bool)) :
    ∃ ovC ovG : SampleKeepStageOverhead, ∀ {εCPA : ℕ → StageControlProfile → ℝ≥0},
      Game.IndistinguishableWithin
        (fun D n => ProbComp.eval (gameOn Paillier.validMessages keyGen Paillier.encrypt D false n))
        (fun D n => ProbComp.eval (gameOn Paillier.validMessages keyGen Paillier.encrypt D true n))
        (WithinStageControl encNat) εCPA →
      Game.IndistinguishableWithin
        (fun A n =>
          ProbComp.eval (gameOn (fnpValidClientSets nX) keyGen (fnpWordClientMsg nX) A false n))
        (fun A n =>
          ProbComp.eval (gameOn (fnpValidClientSets nX) keyGen (fnpWordClientMsg nX) A true n))
        (WithinStageControl (encList encNat))
        fun n B => (Probability.dyadicSize (nX n + 1) : ℝ≥0) *
          εCPA n (fnpStageControlProfile ovC ovG B) := by
  obtain ⟨ovC, ovG, hlift⟩ := exists_withinStageControl_fnpWordHybridAdversary hnX
  refine ⟨ovC, ovG, fun {εCPA} hCPA => ?_⟩
  simpa only [add_zero] using Game.IndistinguishableWithin.of_reduction hCPA
    (fnpWordHybridAdversary nX) (fun _ B => fnpStageControlProfile ovC ovG B)
    (fun n _ => (Probability.dyadicSize (nX n + 1) : ℝ≥0)) (fun _ _ => 0)
    (fun n B A hA => hlift n A B hA)
    (fun n _ A _ => by
      simpa only [Encryption.advantage, add_zero] using
        (advantage_fnpWordClientGame_eq nX keyGen A n).le)

/-- **Finite-control concrete client-privacy transfer from `CloseTo` DCR.** Existentially hoists
reduction overheads `(ovC, ovG, kGlue, sGlue, c, d)` outside `keyGen`, `setup`, `εKey`, `εDCR`,
and all DCR hypotheses via `Paillier.exists_withinControlProfile_dcrDistinguisher` and
`fnpWordClient_indcpaControlWithin_of_paillier`. -/
theorem fnpWordClient_indcpaControlWithin_of_closeTo {nX : ℕ → ℕ}
    (hnX : ComputableInPolyTime nX encUnary encUnary) :
    ∃ (ovC ovG : SampleKeepStageOverhead) (kGlue sGlue c d : ℕ),
      ∀ {keyGen : ℕ → ProbComp (List Bool × List Bool)} {setup : ℕ → PMF Desc}
        {εKey : ℕ → ℝ≥0} {εDCR : ℕ → ControlProfile → ℝ≥0},
        (∀ n, Probability.CloseTo ((ProbComp.eval (keyGen n)).map Prod.fst)
          ((setup n).map fun d => encNat d.modulus) (εKey n)) →
        (∀ n, ∀ d ∈ (setup n).support, n ≤ d.p.size ∧ n ≤ d.q.size) →
        Game.IndistinguishableWithin (dcrRealGame setup)
          (dcrRandomGame setup) Paillier.WithinDCRControl εDCR →
        Game.IndistinguishableWithin
          (fun A n =>
            ProbComp.eval (gameOn (fnpValidClientSets nX) keyGen (fnpWordClientMsg nX) A false n))
          (fun A n =>
            ProbComp.eval (gameOn (fnpValidClientSets nX) keyGen (fnpWordClientMsg nX) A true n))
          (WithinStageControl (encList encNat))
          fun n B => (Probability.dyadicSize (nX n + 1) : ℝ≥0) *
            (2 * εDCR n (twoStageWrapperControlProfile kGlue sGlue c d
              (fnpStageControlProfile ovC ovG B)) + (2 * εKey n + 10 / 2 ^ n)) := by
  obtain ⟨ovC, ovG, hwrap⟩ := exists_withinStageControl_fnpWordHybridAdversary hnX
  obtain ⟨kGlue, sGlue, c, d, -, -, htime⟩ := Paillier.exists_withinControlProfile_dcrDistinguisher
  refine ⟨ovC, ovG, kGlue, sGlue, c, d, fun {keyGen setup εKey εDCR} hclose hsize hDCR => ?_⟩
  have hCPA : Game.IndistinguishableWithin
      (fun D n => ProbComp.eval (gameOn Paillier.validMessages keyGen Paillier.encrypt D false n))
      (fun D n => ProbComp.eval (gameOn Paillier.validMessages keyGen Paillier.encrypt D true n))
      (WithinStageControl encNat)
      fun n B => 2 * εDCR n (twoStageWrapperControlProfile kGlue sGlue c d B) +
        (2 * εKey n + 10 / 2 ^ n) := by
    intro n B adversary hA
    refine (Paillier.advantage_gameOn_le_dcr_of_closeTo (hclose n) (hsize n) adversary).trans ?_
    dsimp only
    rw [two_mul (εDCR n _)]
    exact add_le_add (add_le_add (hDCR n _ _ (htime n adversary B false hA))
      (hDCR n _ _ (htime n adversary B true hA))) le_rfl
  simpa only [add_zero] using Game.IndistinguishableWithin.of_reduction hCPA
    (fnpWordHybridAdversary nX) (fun _ B => fnpStageControlProfile ovC ovG B)
    (fun n _ => (Probability.dyadicSize (nX n + 1) : ℝ≥0)) (fun _ _ => 0)
    (fun n B A hA => hwrap n A B hA)
    (fun n _ A _ => by
      simpa only [Encryption.advantage, add_zero] using
        (advantage_fnpWordClientGame_eq nX keyGen A n).le)

/-- **Finite-control concrete client-privacy transfer for `Paillier.keyGen gen` under DCR.**
Overheads `(ovC, ovG, kGlue, sGlue, c, d)` are hoisted outside `gen`, `εDCR`, and DCR
hypotheses. -/
theorem fnpWordClient_indcpaControlWithin_paillier {nX : ℕ → ℕ}
    (hnX : ComputableInPolyTime nX encUnary encUnary) :
    ∃ (ovC ovG : SampleKeepStageOverhead) (kGlue sGlue c d : ℕ),
      ∀ {gen : ℕ → ProbComp Desc} {εDCR : ℕ → ControlProfile → ℝ≥0},
        (∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size) →
        Game.IndistinguishableWithin (dcrRealGame fun n => ProbComp.eval (gen n))
          (dcrRandomGame fun n => ProbComp.eval (gen n)) Paillier.WithinDCRControl εDCR →
        Game.IndistinguishableWithin
          (fun A n => ProbComp.eval
            (gameOn (fnpValidClientSets nX) (Paillier.keyGen gen) (fnpWordClientMsg nX) A false n))
          (fun A n => ProbComp.eval
            (gameOn (fnpValidClientSets nX) (Paillier.keyGen gen) (fnpWordClientMsg nX) A true n))
          (WithinStageControl (encList encNat))
          fun n B => fnpConcreteClientError (nX n)
            (εDCR n (twoStageWrapperControlProfile kGlue sGlue c d
              (fnpStageControlProfile ovC ovG B))) n := by
  obtain ⟨ovC, ovG, kGlue, sGlue, c, d, hof⟩ := fnpWordClient_indcpaControlWithin_of_closeTo hnX
  refine ⟨ovC, ovG, kGlue, sGlue, c, d, fun {gen εDCR} hsize hDCR => ?_⟩
  have hclose : ∀ n, Probability.CloseTo
      ((ProbComp.eval (Paillier.keyGen gen n)).map Prod.fst)
      ((ProbComp.eval (gen n)).map fun d => encNat d.modulus) 0 := fun n => by
    have hmap : (ProbComp.eval (Paillier.keyGen gen n)).map Prod.fst =
        (ProbComp.eval (gen n)).map fun d => encNat d.modulus := by
      simp only [Paillier.keyGen, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
        PMF.pure_map]
      exact PMF.bind_pure_comp _ _
    exact hmap.symm ▸ Probability.CloseTo.refl _
  simpa only [mul_zero, zero_add, fnpConcreteClientError] using hof hclose hsize hDCR

/-- **Finite-control concrete client-privacy transfer for `Paillier.nativeKeyGen` under DCR.** -/
theorem fnpWordClient_indcpaControlWithin_nativePaillier {nX : ℕ → ℕ}
    (hnX : ComputableInPolyTime nX encUnary encUnary) {εDCR : ℕ → ControlProfile → ℝ≥0}
    (hDCR : Game.IndistinguishableWithin (dcrRealGame Paillier.balancedModulusSetup)
      (dcrRandomGame Paillier.balancedModulusSetup) Paillier.WithinDCRControl εDCR) :
    ∃ (ovC ovG : SampleKeepStageOverhead) (kGlue sGlue c d : ℕ),
      Game.IndistinguishableWithin
        (fun A n => ProbComp.eval
          (gameOn (fnpValidClientSets nX) Paillier.nativeKeyGen (fnpWordClientMsg nX) A false n))
        (fun A n => ProbComp.eval
          (gameOn (fnpValidClientSets nX) Paillier.nativeKeyGen (fnpWordClientMsg nX) A true n))
        (WithinStageControl (encList encNat))
        fun n B => fnpNativeConcreteClientError (nX n)
          (εDCR n (twoStageWrapperControlProfile kGlue sGlue c d
            (fnpStageControlProfile ovC ovG B))) n := by
  obtain ⟨ovC, ovG, hwrap⟩ :=
    fnpWordClient_indcpaControlWithin_of_paillier hnX Paillier.nativeKeyGen
  obtain ⟨kGlue, sGlue, c, d, hpaillier⟩ := Paillier.indcpaControlWithin_nativePaillier hDCR
  exact ⟨ovC, ovG, kGlue, sGlue, c, d, hwrap hpaillier⟩

/-- **Concrete-to-asymptotic recovery from finite-control Paillier IND-CPA:** negligible concrete
Paillier IND-CPA bounds along polynomially bounded `StageControlProfile`s imply asymptotic
`INDCPAOn` client privacy for FNP-PSI. -/
theorem fnpWordClientPrivate_of_paillierControlWithin {nX : ℕ → ℕ}
    (hnX : ComputableInPolyTime nX encUnary encUnary)
    {keyGen : ℕ → ProbComp (List Bool × List Bool)} {εCPA : ℕ → StageControlProfile → ℝ≥0}
    (hCPA : Game.IndistinguishableWithin
      (fun D n => ProbComp.eval (gameOn Paillier.validMessages keyGen Paillier.encrypt D false n))
      (fun D n => ProbComp.eval (gameOn Paillier.validMessages keyGen Paillier.encrypt D true n))
      (WithinStageControl encNat) εCPA)
    (hneg : ∀ B : StageControlProfile,
      PolynomiallyBounded B.choose.profile → PolynomiallyBounded B.guess.profile →
        Negligible fun n => εCPA n B) :
    INDCPAOn (fnpValidClientSets nX) (encList encNat) keyGen (fnpWordClientMsg nX) := by
  obtain ⟨ovC, ovG, hconc⟩ := fnpWordClient_indcpaControlWithin_of_paillier hnX keyGen
  have hconc' := hconc hCPA
  intro adversary hA
  obtain ⟨B, hBc, hBg, hwB⟩ := hA.exists_withinStageControl
  have hpoly : PolynomiallyBounded (fun n => Probability.dyadicSize (nX n + 1)) :=
    ((PolynomiallyBounded.const 2).mul (hnX.polynomiallyBounded.add (.const 2))).mono
      (Filter.Eventually.of_forall fun n => Probability.dyadicSize_le (nX n + 1))
  have hnegMul := (hneg (fnpStageControlProfile ovC ovG B)
    (fnpStageControlProfile_choose_polynomiallyBounded ovC ovG hBc)
    (fnpStageControlProfile_guess_polynomiallyBounded ovC ovG hBg)).polynomiallyBounded_mul hpoly
  negligible using fun n => hconc' n B adversary (hwB n)

/-- **Concrete-to-asymptotic recovery from finite-control `WithinDCRControl` (`Paillier.keyGen`).**
-/
theorem fnpWordClientPrivate_of_dcrControlWithin {nX : ℕ → ℕ}
    (hnX : ComputableInPolyTime nX encUnary encUnary) {gen : ℕ → ProbComp Desc}
    {εDCR : ℕ → ControlProfile → ℝ≥0}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hDCR : Game.IndistinguishableWithin (dcrRealGame fun n => ProbComp.eval (gen n))
      (dcrRandomGame fun n => ProbComp.eval (gen n)) Paillier.WithinDCRControl εDCR)
    (hneg : ∀ b : ControlProfile, PolynomiallyBounded b.profile → Negligible fun n => εDCR n b) :
    INDCPAOn (fnpValidClientSets nX) (encList encNat) (Paillier.keyGen gen) (fnpWordClientMsg nX) :=
  DCR.fnpWordClientPrivate hnX hsize (Paillier.dcr_of_controlWithin hDCR hneg)

/-- **Concrete-to-asymptotic recovery from finite-control `WithinDCRControl` (`nativeKeyGen`).** -/
theorem fnpWordClientPrivate_native_of_dcrControlWithin {nX : ℕ → ℕ}
    (hnX : ComputableInPolyTime nX encUnary encUnary) {εDCR : ℕ → ControlProfile → ℝ≥0}
    (hDCR : Game.IndistinguishableWithin (dcrRealGame Paillier.balancedModulusSetup)
      (dcrRandomGame Paillier.balancedModulusSetup) Paillier.WithinDCRControl εDCR)
    (hneg : ∀ b : ControlProfile, PolynomiallyBounded b.profile → Negligible fun n => εDCR n b) :
    INDCPAOn (fnpValidClientSets nX) (encList encNat) Paillier.nativeKeyGen
      (fnpWordClientMsg nX) :=
  INDCPAOn.fnpWordClientPrivate hnX
    (Paillier.DCR.indcpaOn_nativePaillier (Paillier.dcr_of_controlWithin hDCR hneg))

/-! ### Section 4: Client-privacy boundaries, sharpness, and concrete breaks -/

/-- **Zero-capacity boundary (`nX n = 0`).** When `nX n = 0`, `fnpValidClientSets` admits only
`(∅, ∅)` (`([], [])`), so every key generator and adversary achieves exact advantage `0` at `n`. -/
theorem advantage_fnpWordClientGame_eq_zero_of_nX_zero {nX : ℕ → ℕ}
    (keyGen : ℕ → ProbComp (List Bool × List Bool)) (adv : AdversaryOf (List ℕ)) {n : ℕ}
    (h0 : nX n = 0) :
    Encryption.advantage
      (gameOn (fnpValidClientSets nX) keyGen (fnpWordClientMsg nX) adv) n = 0 := by
  have heq : ProbComp.eval
      (gameOn (fnpValidClientSets nX) keyGen (fnpWordClientMsg nX) adv false n) =
      ProbComp.eval (gameOn (fnpValidClientSets nX) keyGen (fnpWordClientMsg nX) adv true n) := by
    simp only [Encryption.eval_gameOn]
    refine congrArg (PMF.bind _) (funext fun pk =>
      congrArg (PMF.bind _) (funext fun choice => ?_))
    by_cases hv : fnpValidClientSets nX n pk choice.msg₀ choice.msg₁ = true
    · have hm0 : choice.msg₀ = [] := by
        have h := (decide_eq_true_iff.mp hv).1
        rw [h0, Nat.le_zero, List.length_eq_zero_iff] at h
        exact h
      have hm1 : choice.msg₁ = [] := by
        have h := (decide_eq_true_iff.mp hv).2.1
        rw [h0, Nat.le_zero, List.length_eq_zero_iff] at h
        exact h
      simp [hm0, hm1]
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
  unfold Encryption.advantage
  rw [heq, Game.advantage_self]

/-- Explicit computable two-stage word-level FNP-PSI IND-CPA distinguisher using candidate factors
`(p, q)` via `factorToDCR` (`dcrTotientTest`) on the decoded head ciphertext of `fnpWordClientMsg`
to distinguish `[]` (`fnpRootCoeffs` head `1`) from `[0]` (`fnpRootCoeffs` head `0`). -/
@[expose] def fnpTotientCPAAdv (p q : ℕ) : AdversaryOf (List ℕ) where
  choose _ pk := pure { msg₀ := [], msg₁ := [0], state := pk }
  guess _ pk ct := factorToDCR (fun _ _ => pure (p, q)) 0
    (ofBits pk, ofBits ((Decoder.bits.list.decode ct).headD []))

/-- Uniform strict-PPT certificate for `fnpTotientCPAAdv p q`. -/
theorem isPPT_fnpTotientCPAAdv (p q : ℕ) : (fnpTotientCPAAdv p q).IsPPT (encList encNat) := by
  have hfac := isPPTOn_factorToDCR (F := fun _ _ => pure (p, q))
    (ComputableInPolyTime.const (encIn := encProd encUnary encNat)
      (encOut := encProd encNat encNat) (p, q)).isPPTOn
  exact ⟨by realize_ppt [fnpTotientCPAAdv], by realize_ppt [fnpTotientCPAAdv]⟩

private theorem fnpTotientCPAAdv_branch {nX : ℕ → ℕ} {n : ℕ} (d : Desc)
    (xs : List ℕ) (m : ℕ) (tail : List ℕ)
    (hroot : fnpRootCoeffs d.modulus (nX n) xs = m :: tail) (b : Bool)
    (htest : decide (1 < d.p ∧ 1 < d.q ∧
      (1 + m * d.modulus.totient % d.modulus * d.modulus) % d.modulus ^ 2 = 1) = b) :
    ((List.mapM (Paillier.encrypt n (encNat d.modulus))
      (fnpRootCoeffs d.modulus (nX n) xs)).eval.map ⇑(encList encBits)).bind
        (fun ct => PMF.pure (dcrTotientTest d.modulus
          (ofBits ((Decoder.bits.list.decode ct).headD [])) d.p d.q)) =
      PMF.pure b := by
  have hpow (r : ℕ) (hr : r.Coprime d.modulus) :
      Paillier.ciphertext d.modulus m r ^ ((d.p - 1) * (d.q - 1)) % d.modulus ^ 2 =
        (1 + m * d.modulus.totient % d.modulus * d.modulus) % d.modulus ^ 2 := by
    have hlt : 1 + m * d.modulus.totient % d.modulus * d.modulus < d.modulus ^ 2 := by
      have hm : m * d.modulus.totient % d.modulus < d.modulus :=
        Nat.mod_lt _ (Nat.zero_lt_of_lt d.one_lt_modulus)
      nlinarith [d.one_lt_modulus]
    have htot : (d.p - 1) * (d.q - 1) = d.modulus.totient := d.totient_eq
    have hmod : Paillier.ciphertext d.modulus m r ^ ((d.p - 1) * (d.q - 1)) % d.modulus ^ 2 =
        1 + m * d.modulus.totient % d.modulus * d.modulus := by
      rw [htot, ← ZMod.val_natCast (n := d.modulus ^ 2), Nat.cast_pow,
        Paillier.natCast_ciphertext (NeZero.ne d.modulus),
        Paillier.one_add_pow_mul_pow_pow_totient m hr,
        ZMod.val_one_add_natCast_mul d.one_lt_modulus]
    rw [hmod, Nat.mod_eq_of_lt hlt]
  rw [hroot, List.mapM_cons, ProbComp.eval_bind, PMF.map_bind, PMF.bind_bind]
  refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure b)
    fun c₀ hc₀ => ?_).trans (PMF.bind_const _ _)
  obtain ⟨r, hr, rfl⟩ := Paillier.exists_of_mem_support_encrypt hc₀
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, PMF.map_bind,
    PMF.pure_map, PMF.bind_bind]
  refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure b)
    fun cs _ => ?_).trans (PMF.bind_const _ _)
  rw [Decoder.bits.list.decode_enc, List.headD_cons, ofBits_encNat]
  simp only [dcrTotientTest, NeZero.ne d.modulus, ↓reduceIte, hpow r hr, true_and]
  exact congrArg PMF.pure htest

/-- Whenever `keyGen n` produces public key `encNat d.modulus` almost surely and `1 ≤ nX n`,
`fnpTotientCPAAdv d.p d.q` distinguishes `[]` from `[0]` with exact IND-CPA advantage `1` at `n`. -/
theorem advantage_fnpWordClientGame_totientCPAAdv_eq_one {nX : ℕ → ℕ}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)} {n : ℕ} (d : Desc)
    (hpk : (ProbComp.eval (keyGen n)).map Prod.fst = PMF.pure (encNat d.modulus))
    (hnX : 1 ≤ nX n) :
    Encryption.advantage
      (gameOn (fnpValidClientSets nX) keyGen (fnpWordClientMsg nX)
        (fnpTotientCPAAdv d.p d.q)) n = 1 := by
  have hvalid : fnpValidClientSets nX n (encNat d.modulus) [] [0] = true := by
    simp only [fnpValidClientSets, ofBits_encNat, List.length_nil, List.length_cons,
      Nat.zero_add, decide_eq_true_eq]
    exact ⟨Nat.zero_le _, hnX, Nat.zero_lt_of_lt d.one_lt_modulus⟩
  have hcoeffs0 : fnpRootCoeffs d.modulus (nX n) [] = 1 :: List.replicate (nX n) 0 := by
    simp [fnpRootCoeffs, NeZero.ne d.modulus, Nat.mod_eq_of_lt d.one_lt_modulus]
  have hcoeffs1 : ∃ tail, fnpRootCoeffs d.modulus (nX n) [0] = 0 :: tail := by
    simp [fnpRootCoeffs, NeZero.ne d.modulus, Nat.mod_eq_of_lt d.one_lt_modulus]
  have heval (bit : Bool) :
      ProbComp.eval (gameOn (fnpValidClientSets nX) keyGen (fnpWordClientMsg nX)
        (fnpTotientCPAAdv d.p d.q) bit n) = PMF.pure (decide (bit = true)) := by
    rw [Encryption.eval_gameOn, hpk]
    simp only [fnpTotientCPAAdv, factorToDCR, fnpWordClientMsg, ProbComp.eval_bind,
      ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_bind, hvalid, ↓reduceIte, ofBits_encNat,
      Probability.PMF.monad_bind_eq_bind, Probability.PMF.monad_pure_eq_pure]
    cases bit
    · simp only [Bool.false_eq_true, ↓reduceIte, decide_false]
      refine fnpTotientCPAAdv_branch d [] 1 (List.replicate (nX n) 0) hcoeffs0 false ?_
      have hpos : 0 < d.modulus := Nat.zero_lt_of_lt d.one_lt_modulus
      have hlt : 1 + d.modulus.totient * d.modulus < d.modulus ^ 2 := by
        have htot : d.modulus.totient + 1 ≤ d.modulus := Nat.totient_lt d.modulus d.one_lt_modulus
        nlinarith [d.one_lt_modulus]
      have htpos : 0 < d.modulus.totient := Nat.totient_pos.mpr hpos
      simp only [one_mul, Nat.mod_eq_of_lt (Nat.totient_lt d.modulus d.one_lt_modulus),
        Nat.mod_eq_of_lt hlt, decide_eq_false_iff_not, not_and]
      intro _ _
      nlinarith
    · rcases hcoeffs1 with ⟨tail, htail⟩
      simp only [↓reduceIte, decide_true]
      refine fnpTotientCPAAdv_branch d [0] 0 tail htail true ?_
      have hlt : 1 < d.modulus ^ 2 := by nlinarith [d.one_lt_modulus]
      simp only [zero_mul, Nat.zero_mod, add_zero, Nat.mod_eq_of_lt hlt, decide_eq_true_eq]
      exact ⟨Nat.one_lt_two.trans d.property.two_lt_fst,
        Nat.one_lt_two.trans d.property.two_lt_snd, trivial⟩
  rw [Encryption.advantage, heval false, heval true]
  simp [Game.advantage, Game.succProbability]

/-- For `n < 3` and `1 ≤ nX n`, `Paillier.nativeKeyGen n` falls back deterministically to `(5, 7)`
(`N = 35`), so `fnpTotientCPAAdv 5 7` achieves exact word-level FNP-PSI IND-CPA advantage `1`. -/
theorem advantage_nativeFNPWordClientGame_totientCPAAdv_lt_three {nX : ℕ → ℕ} {n : ℕ}
    (hn : n < 3) (hnX : 1 ≤ nX n) :
    Encryption.advantage
      (gameOn (fnpValidClientSets nX) Paillier.nativeKeyGen (fnpWordClientMsg nX)
        (fnpTotientCPAAdv 5 7)) n = 1 := by
  let d : Desc := ⟨Paillier.balancedFallback, Paillier.valid_balancedFallback⟩
  have hpk : (ProbComp.eval (Paillier.nativeKeyGen n)).map Prod.fst =
      PMF.pure (encNat d.modulus) := by
    simp only [Paillier.nativeKeyGen, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_map,
      Paillier.eval_genBalancedModulus_lt_three hn, PMF.pure_bind]
    rfl
  exact advantage_fnpWordClientGame_totientCPAAdv_eq_one d hpk hnX

/-- **Concrete fixed-modulus refutation:** whenever `keyGen n` yields `encNat d.modulus` almost
surely and `1 ≤ nX n`, `fnpTotientCPAAdv d.p d.q` witnesses a `StageControlProfile` refuting
`Game.IndistinguishableWithin` for any error surface satisfying `ε n B < 1`. -/
theorem not_fnpWordClient_indistinguishableWithin_const {nX : ℕ → ℕ}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)} {n : ℕ} (d : Desc)
    (hpk : (ProbComp.eval (keyGen n)).map Prod.fst = PMF.pure (encNat d.modulus))
    (hnX : 1 ≤ nX n) {ε : ℕ → StageControlProfile → ℝ≥0}
    (hε : ∀ B : StageControlProfile,
      WithinStageControl (encList encNat) n B (fnpTotientCPAAdv d.p d.q) → ε n B < 1) :
    ¬ Game.IndistinguishableWithin
      (fun A m =>
        ProbComp.eval (gameOn (fnpValidClientSets nX) keyGen (fnpWordClientMsg nX) A false m))
      (fun A m =>
        ProbComp.eval (gameOn (fnpValidClientSets nX) keyGen (fnpWordClientMsg nX) A true m))
      (WithinStageControl (encList encNat)) ε := by
  obtain ⟨B, _, _, hw⟩ := (isPPT_fnpTotientCPAAdv d.p d.q).exists_withinStageControl
  refine Game.IndistinguishableWithin.not_of_lt n B (fnpTotientCPAAdv d.p d.q) (hw n) ?_
  simpa only [Encryption.advantage, advantage_fnpWordClientGame_totientCPAAdv_eq_one d hpk hnX]
    using hε B (hw n)

end Cslib.Crypto.Protocols.FNPPSI
