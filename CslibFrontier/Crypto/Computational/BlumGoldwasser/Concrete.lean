/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BlumGoldwasser.Security
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PPT

/-!
# Concrete Security Recovery and Breaks for Blum–Goldwasser Encryption

This module complements the non-asymptotic bounds `bgIdealPadGame`,
`advantage_gameOn_bgIdealPadGame_le`, and `advantage_blumGoldwasser_le` in
`CslibFrontier/Crypto/Computational/BlumGoldwasser/Security.lean` with:

* asymptotic `INDCPAOn (validMessages k)` recovery from any concrete Rabin parity-prediction
  schedule (`indcpaOn_blumGoldwasser_of_rabinParityWithin`);
* an explicit `advantage = 1` fixed-modulus key-recovery break refuting constant/fixed-modulus key
  generation (`fixedModulusAdv`); and
* an exact `finalState = 1` partial-leakage distinguisher on the unablated `encrypt` scheme
  (`partialStateOneAdv`).

## Main definitions

* `Cslib.Crypto.BlumGoldwasser.fixedModulusAdv`: uniform strict-PPT key-recovery distinguisher
  against any fixed Blum modulus `d : BlumDesc`.
* `Cslib.Crypto.BlumGoldwasser.partialStateOneAdv`: uniform strict-PPT partial-leakage adversary
  for `1`-bit messages that exploits `finalState = 1` on the unablated `encrypt` scheme.

## Main results

* `Cslib.Crypto.BlumGoldwasser.indcpaOn_blumGoldwasser_of_rabinParityWithin`: asymptotic
  `INDCPAOn` recovery from concrete parity indistinguishability along a polynomial schedule.
* `Cslib.Crypto.BlumGoldwasser.advantage_gameOn_fixedModulusAdv` and
  `Cslib.Crypto.BlumGoldwasser.not_indcpaOn_blumGoldwasser_fixedModulus`: `advantage = 1` break
  for any fixed Blum modulus `d : BlumDesc` (`1 ≤ k`), refuting `INDCPAOn` for constant-modulus
  key generation `keyGen fun _ => pure d`.
* `Cslib.Crypto.BlumGoldwasser.advantage_gameOn_partialStateOneAdv`: exact `finalState = 1`
  leakage formula for `partialStateOneAdv` on the unablated scheme.

## References

* [O. Goldreich, L. Levin, *A Hard-Core Predicate for All One-Way Functions*][GoldreichLevin1989]
* M. Blum and S. Goldwasser, *An Efficient Probabilistic Public-Key Encryption Scheme Which Hides
  All Partial Information*, CRYPTO 1984 (Goldreich–Levin inner-product mask variant at fixed
  constant message length `k : ℕ`).
-/

public section

namespace Cslib.Crypto.BlumGoldwasser

open Probability BitString Turing.MultiTapeTM Encryption
open scoped ENNReal NNReal

/-! ### 1. Asymptotic recovery from concrete parity indistinguishability -/

/-- **Asymptotic recovery from concrete parity indistinguishability:** derives uniform
`INDCPAOn (validMessages k) encBits (keyGen gen) encrypt` whenever every uniform strict-PPT Rabin
parity predictor satisfies `ParityWithin` along a polynomial resource schedule in `PolyParRes` with
negligible error bound `εPar`. -/
theorem indcpaOn_blumGoldwasser_of_rabinParityWithin
    {ParityRes : Type*} (k : ℕ) {gen : ℕ → ProbComp BlumDesc}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    {ParityWithin : ℕ → ParityRes → (ℕ → (ℕ × ℕ) × List Bool → ProbComp Bool) → Prop}
    {εPar : ℕ → ParityRes → ℝ≥0} (PolyParRes : (ℕ → ParityRes) → Prop)
    (hParity : Game.IndistinguishableWithin
      (fun P n => rabinParityGame (fun m => ProbComp.eval (gen m)) P n)
      (fun _ _ => PMF.uniformOfFintype Bool) ParityWithin εPar)
    (hsched : ∀ P, IsPPTOn encRabinPredictorInput encBool (fun x => P x.1 x.2) →
      ∃ r : ℕ → ParityRes, PolyParRes r ∧ ∀ᶠ n in Filter.atTop, ParityWithin n (r n) P)
    (hneg : ∀ r : ℕ → ParityRes, PolyParRes r → Negligible (fun n => εPar n (r n))) :
    INDCPAOn (validMessages k) encBits (keyGen gen) encrypt := by
  intro adversary hA
  have hstep : ∀ (b : Bool) (i : Fin k), ∃ r : ℕ → ParityRes, PolyParRes r ∧
      ∀ᶠ n in Filter.atTop, ParityWithin n (r n) (bgStepPredictor k i.val adversary b) :=
    fun b i => hsched _ (isPPTOn_bgStepPredictor k i.val hA b)
  choose rf hrf hwf using fun i : Fin k => hstep false i
  choose rt hrt hwt using fun i : Fin k => hstep true i
  let bound : ℕ → ℝ≥0 := fun n => 10 / 2 ^ n +
    ((∑ i : Fin k, εPar n (rt i n)) + ∑ i : Fin k, εPar n (rf i n))
  have hsumT : Negligible fun n => ∑ i : Fin k, εPar n (rt i n) :=
    (Negligible.sum Finset.univ fun i _ => hneg _ (hrt i)).congr' <|
      Filter.Eventually.of_forall fun n => Finset.sum_apply n Finset.univ _
  have hsumF : Negligible fun n => ∑ i : Fin k, εPar n (rf i n) :=
    (Negligible.sum Finset.univ fun i _ => hneg _ (hrf i)).congr' <|
      Filter.Eventually.of_forall fun n => Finset.sum_apply n Finset.univ _
  have hnegB : Negligible bound := (negligible_const_div_two_pow 10).add (hsumT.add hsumF)
  refine negligible_of_eventually_le hnegB ?_
  have hev : ∀ᶠ n in Filter.atTop,
      (∀ i : Fin k, ParityWithin n (rf i n) (bgStepPredictor k i.val adversary false)) ∧
      (∀ i : Fin k, ParityWithin n (rt i n) (bgStepPredictor k i.val adversary true)) :=
    (Filter.eventually_all.mpr hwf).and (Filter.eventually_all.mpr hwt)
  filter_upwards [hev] with n ⟨hf, ht⟩
  refine (advantage_blumGoldwasser_le k gen hsize adversary n).trans ?_
  rw [Fintype.sum_bool]
  exact add_le_add le_rfl (add_le_add
    (Finset.sum_le_sum fun i _ => hParity n (rt i n) _ (ht i))
    (Finset.sum_le_sum fun i _ => hParity n (rf i n) _ (hf i)))

/-! ### 2. Fixed-modulus key-recovery break -/

private theorem eval_gameOn_deterministic {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    {adversary : WordAdversary} {bit : Bool} {n : ℕ}
    (hsupp : ∀ keys ∈ (ProbComp.eval (keyGen n)).support, ∀ choice ∈
      (ProbComp.eval (adversary.choose n keys.1)).support,
      valid n keys.1 (ChoiceOut.msg₀ choice) (ChoiceOut.msg₁ choice) = true ∧
      ∀ ct ∈ (ProbComp.eval (encrypt n keys.1
        (if bit then ChoiceOut.msg₁ choice else ChoiceOut.msg₀ choice))).support,
        ProbComp.eval (adversary.guess n (ChoiceOut.state choice) ct) = PMF.pure bit) :
    ProbComp.eval (gameOn valid keyGen encrypt adversary bit n) = PMF.pure bit := by
  simp only [gameOn, ProbComp.eval_bind, apply_ite ProbComp.eval, ProbComp.eval_pure]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun keys hk => ?_
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun choice hc => ?_
  obtain ⟨hval, hct⟩ := hsupp keys hk choice hc
  simp only [hval, ↓reduceIte]
  exact Probability.PMF.bind_eq_pure_of_forall_mem_support fun ct hctm => hct ct hctm

/-- Uniform strict-PPT distinguisher embedding secret prime factors `(d.p, d.q)` for a fixed Blum
modulus `d : BlumDesc` and recovering bit `0` of any `k`-bit challenge plaintext (`1 ≤ k`). -/
@[expose] def fixedModulusAdv (d : BlumDesc) (k : ℕ) : WordAdversary where
  choose := fun _ _ =>
    pure ((List.replicate k false, List.replicate k true), encProd encNat encNat (d.p, d.q))
  guess := fun _ sk ct => pure ((decrypt sk ct).headD false)

attribute [local fun_prop] computableInPolyTime_decrypt

/-- `fixedModulusAdv d k` is uniform strict PPT. -/
theorem isPPT_fixedModulusAdv (d : BlumDesc) (k : ℕ) : (fixedModulusAdv d k).IsPPT where
  choose := (ComputableInPolyTime.const _).isPPTOn
  guess := by ppt [fixedModulusAdv]

/-- Exact evaluation of `gameOn` for `fixedModulusAdv d k` under constant key generator `pure d`:
when `1 ≤ k`, the experiment always outputs `bit`. -/
theorem eval_gameOn_fixedModulusAdv {d : BlumDesc} {k : ℕ} (hk : 1 ≤ k) (bit : Bool) (n : ℕ) :
    ProbComp.eval (gameOn (validMessages k) (keyGen fun _ => pure d) encrypt
      (fixedModulusAdv d k) bit n) = PMF.pure bit := by
  refine eval_gameOn_deterministic fun keys hk' choice hc => ?_
  have hk'' : keys = (encNat d.modulus, encProd encNat encNat (d.p, d.q)) := by
    simpa only [keyGen, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
      PMF.support_pure, Set.mem_singleton_iff] using hk'
  have hc'' :
      choice = ((List.replicate k false, List.replicate k true),
        encProd encNat encNat (d.p, d.q)) := by
    simpa only [fixedModulusAdv, ProbComp.eval_pure, PMF.support_pure,
      Set.mem_singleton_iff] using hc
  subst hc''
  refine ⟨by simp [validMessages], fun ct hct => ?_⟩
  subst hk''
  have hdec := decrypt_encrypt (gen := fun _ => pure d) hk'
    (if bit then List.replicate k true else List.replicate k false) hct
  simp only [fixedModulusAdv, ProbComp.eval_pure] at hdec ⊢
  rw [hdec]
  cases k with
  | zero => omega
  | succ k => cases bit <;> simp [List.replicate_succ]

/-- Exact `advantage = 1` for `fixedModulusAdv d k` against constant key generation `pure d`
(`1 ≤ k`). Callers obtain `Game.IndistinguishableWithin` refutations directly via
`Game.IndistinguishableWithin.not_of_lt`. -/
theorem advantage_gameOn_fixedModulusAdv {d : BlumDesc} {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    Encryption.advantage (gameOn (validMessages k) (keyGen fun _ => pure d) encrypt
      (fixedModulusAdv d k)) n = 1 := by
  rw [Encryption.advantage, eval_gameOn_fixedModulusAdv hk false n,
    eval_gameOn_fixedModulusAdv hk true n, Game.advantage_comm, Game.advantage_pure_false]
  simp [Game.succProbability]

/-- **Failure of constant / fixed-modulus key generation:** for any fixed `d : BlumDesc` and
`1 ≤ k`, `INDCPAOn (validMessages k) encBits (keyGen fun _ => pure d) encrypt` is false. -/
theorem not_indcpaOn_blumGoldwasser_fixedModulus {d : BlumDesc} {k : ℕ} (hk : 1 ≤ k) :
    ¬ INDCPAOn (validMessages k) encBits (keyGen fun _ => pure d) encrypt :=
  fun hind => not_negligible_const one_ne_zero
    (by simpa only [advantage_gameOn_fixedModulusAdv hk] using
      hind (fixedModulusAdv d k) (isPPT_fixedModulusAdv d k))

/-! ### 3. Partial-leakage witness on the unablated scheme -/

/-- Uniform strict-PPT partial-leakage adversary for `1`-bit challenges against the unablated
`encrypt` scheme: checks whether `finalState = 1` and recovers `m[0] = ctBits[0] ^^ mask[0]`
whenever that event occurs, outputting `false` otherwise. -/
@[expose] def partialStateOneAdv : WordAdversary where
  choose := fun _ _ => pure (([false], [true]), [])
  guess := fun _ _ ct =>
    let rest := dropDelimited ct
    let finalState := ofBits (undelimit rest)
    pure (if finalState == 1 then
      (dropDelimited rest).headD false ^^ (undelimit ct).headD false
    else false)

/-- `partialStateOneAdv` is uniform strict PPT. -/
theorem isPPT_partialStateOneAdv : partialStateOneAdv.IsPPT where
  choose := (ComputableInPolyTime.const _).isPPTOn
  guess := by
    have := ComputableInPolyTime.bitsToNat
    ppt [partialStateOneAdv]

private theorem undelimit_bgCiphertext (mask : List Bool) (finalState : ℕ) (ctBits : List Bool) :
    undelimit (encProd encBits (encProd encNat encBits) (mask, finalState, ctBits)) = mask := by
  simp only [encProd_apply, encBits_apply]
  exact undelimit_delimit_append mask _

private theorem dropDelimited_bgCiphertext (mask : List Bool) (finalState : ℕ)
    (ctBits : List Bool) :
    dropDelimited (dropDelimited (encProd encBits (encProd encNat encBits)
      (mask, finalState, ctBits))) = ctBits := by
  simp only [encProd_apply, encBits_apply]
  rw [dropDelimited_delimit_append, dropDelimited_delimit_append]

private theorem undelimit_dropDelimited_bgCiphertext (mask : List Bool) (finalState : ℕ)
    (ctBits : List Bool) :
    undelimit (dropDelimited (encProd encBits (encProd encNat encBits)
      (mask, finalState, ctBits))) = encNat finalState := by
  simp only [encProd_apply, encBits_apply]
  rw [dropDelimited_delimit_append]
  exact undelimit_delimit_append (encNat finalState) ctBits

private theorem eval_partialStateOne_ct (d : BlumDesc) (s₀ : ℕ) (hcop : s₀.Coprime d.modulus)
    (mask : List Bool) (hmask : mask ∈ (BitString.uniformList (encNat d.modulus).length).support)
    (bit : Bool) :
    let res := bgStream d.modulus mask (powMod d.modulus s₀ 2) [bit]
    (if res.1 == 1 then res.2.headD false ^^ mask.headD false else false) =
      (bit && decide (powMod d.modulus s₀ 2 = 1)) := by
  have h1lt : 1 < d.modulus := by
    have hp := d.hp.two_le
    have hq := d.hq.two_le
    change 1 < d.p * d.q
    nlinarith
  have hsq_eq_one : powMod d.modulus (powMod d.modulus s₀ 2) 2 = 1 →
      powMod d.modulus s₀ 2 = 1 := by
    intro h4
    have : NeZero d.modulus := ⟨d.modulus_pos.ne'⟩
    have : Fact (1 < d.modulus) := ⟨h1lt⟩
    let u₀ : (ZMod d.modulus)ˣ := ZMod.unitOfCoprime s₀ hcop
    have hu2 : (bgState d.modulus u₀ 2 : (ZMod d.modulus)ˣ) = 1 := by
      apply Units.ext
      apply ZMod.val_injective
      have hval : ((bgState d.modulus u₀ 2 : (ZMod d.modulus)ˣ) : ZMod d.modulus).val =
          powMod d.modulus (powMod d.modulus s₀ 2) 2 := by
        simp only [bgState, powMod_of_ne_zero d.modulus_pos.ne', Units.val_pow_eq_pow_val,
          ← ZMod.val_natCast, Nat.cast_pow, ZMod.natCast_zmod_val, u₀, ZMod.coe_unitOfCoprime]
      rw [hval, h4]
      exact (ZMod.val_one d.modulus).symm
    have hrec := bgState_recover_s1 (k := 1) ⟨⟨d.hp, d.hp3⟩, ⟨d.hq, d.hq3⟩, d.hpq⟩ u₀
    rw [hu2, one_pow] at hrec
    have hval1 : ((bgState d.modulus u₀ 1 : (ZMod d.modulus)ˣ) : ZMod d.modulus).val =
        powMod d.modulus s₀ 2 := by
      simp only [bgState, powMod_of_ne_zero d.modulus_pos.ne', Units.val_pow_eq_pow_val,
        ← ZMod.val_natCast, Nat.cast_pow, u₀, ZMod.coe_unitOfCoprime]
    rw [← hval1, ← hrec, Units.val_one, ZMod.val_one]
  have hmask_ne : mask ≠ [] := by
    intro hnil
    have hlen := BitString.length_of_mem_support_uniformList hmask
    have hpos : 0 < d.modulus.size := Nat.size_pos.mpr d.modulus_pos
    rw [hnil, List.length_nil, encNat_apply, Nat.size_eq_bits_len] at hlen
    omega
  have hdot : listDot mask [true] = mask.headD false := by
    cases mask with
    | nil => exact absurd rfl hmask_ne
    | cons m0 ms =>
      simp only [listDot, List.zipWith_cons_cons, List.zipWith_nil_right, List.foldl_cons,
        List.foldl_nil, List.headD_cons]
      cases m0 <;> rfl
  have hbits1 : (1 : ℕ).bits = [true] := rfl
  simp only [bgStream_cons, bgStream_nil]
  by_cases hs : powMod d.modulus s₀ 2 = 1
  · have hpow1 : powMod d.modulus 1 2 = 1 := by
      rw [powMod_of_ne_zero d.modulus_pos.ne', one_pow, Nat.mod_eq_of_lt h1lt]
    rw [hs, hpow1]
    simp only [beq_self_eq_true, ↓reduceIte, List.headD_cons, hbits1, hdot, decide_true,
      Bool.and_true]
    cases bit <;> cases mask.headD false <;> rfl
  · have hne : powMod d.modulus (powMod d.modulus s₀ 2) 2 ≠ 1 := fun h4 => hs (hsq_eq_one h4)
    have hbeq : (powMod d.modulus (powMod d.modulus s₀ 2) 2 == 1) = false := by simp [hne]
    have hdec : decide (powMod d.modulus s₀ 2 = 1) = false := by simp [hs]
    rw [hbeq, hdec]
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false]

/-- On the `bit = false` challenge (`m = [false]`), `partialStateOneAdv` never outputs `true` for
any `gen` and `n`, so `eval` is `PMF.pure false`. -/
theorem eval_gameOn_partialStateOneAdv_false (gen : ℕ → ProbComp BlumDesc) (n : ℕ) :
    ProbComp.eval (gameOn (validMessages 1) (keyGen gen) encrypt partialStateOneAdv false n) =
      PMF.pure false := by
  refine eval_gameOn_deterministic fun keys hk' choice hc => ?_
  obtain ⟨d, rfl⟩ := exists_of_mem_support_keyGen hk'
  have hc' : choice = (([false], [true]), []) := by
    simpa only [partialStateOneAdv, ProbComp.eval_pure, PMF.support_pure,
      Set.mem_singleton_iff] using hc
  subst hc'
  refine ⟨by simp [validMessages], fun ct hct => ?_⟩
  simp only [encrypt, ofBits_encNat, ProbComp.eval_bind, ProbComp.eval_pure,
    BitString.eval_sampleList, PMF.mem_support_bind_iff, PMF.support_pure,
    Set.mem_singleton_iff] at hct
  obtain ⟨r, _, mask, hmask, rfl⟩ := hct
  have hev := eval_partialStateOne_ct d (unitOrOne d.modulus r) (coprime_unitOrOne d.modulus r)
    mask hmask false
  simp only [partialStateOneAdv, ProbComp.eval_pure, ChoiceOut.msg₀_mk, ↓reduceIte,
    Bool.false_eq_true, undelimit_bgCiphertext, dropDelimited_bgCiphertext,
    undelimit_dropDelimited_bgCiphertext, ofBits_encNat]
  simpa only [Bool.false_and] using congrArg PMF.pure hev

/-- Exact evaluation of `partialStateOneAdv` on `bit = true`: outputs `true` iff the initial
squared unit `powMod d.modulus (unitOrOne d.modulus r) 2` equals `1`. -/
theorem eval_gameOn_partialStateOneAdv_true (gen : ℕ → ProbComp BlumDesc) (n : ℕ) :
    ProbComp.eval (gameOn (validMessages 1) (keyGen gen) encrypt partialStateOneAdv true n) =
      (ProbComp.eval (gen n)).bind fun d =>
        (ProbComp.eval (ProbComp.sampleModNat (n + (encNat d.modulus).length) d.modulus)).map
          fun r => decide (powMod d.modulus (unitOrOne d.modulus r) 2 = 1) := by
  rw [eval_gameOn_blumGoldwasser]
  peel_binds d
  simp only [partialStateOneAdv, ProbComp.eval_pure, PMF.pure_bind, ChoiceOut.msg₀_mk,
    ChoiceOut.msg₁_mk]
  have hvm : validMessages 1 n (encNat d.modulus) [false] [true] = true := by simp [validMessages]
  simp only [hvm, ↓reduceIte, PMF.map, Function.comp_def]
  peel_binds r
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun mask hmask => ?_
  have hev := eval_partialStateOne_ct d (unitOrOne d.modulus r) (coprime_unitOrOne d.modulus r)
    mask (by simpa [encNat_apply] using hmask) true
  simp only [undelimit_bgCiphertext, dropDelimited_bgCiphertext,
    undelimit_dropDelimited_bgCiphertext, ofBits_encNat]
  simpa only [Bool.true_and] using congrArg PMF.pure hev

/-- **Partial-leakage advantage on the unablated scheme:** `partialStateOneAdv` achieves exact
IND-CPA advantage equal to the probability that `powMod d.modulus (unitOrOne d.modulus r) 2 = 1`
in `sampleModNat (n + |N|) N`. -/
theorem advantage_gameOn_partialStateOneAdv (gen : ℕ → ProbComp BlumDesc) (n : ℕ) :
    Encryption.advantage (gameOn (validMessages 1) (keyGen gen) encrypt partialStateOneAdv) n =
      Game.succProbability ((ProbComp.eval (gen n)).bind fun d =>
        (ProbComp.eval (ProbComp.sampleModNat (n + (encNat d.modulus).length) d.modulus)).map
          fun r => decide (powMod d.modulus (unitOrOne d.modulus r) 2 = 1)) := by
  rw [Encryption.advantage, eval_gameOn_partialStateOneAdv_false,
    eval_gameOn_partialStateOneAdv_true, Game.advantage_comm, Game.advantage_pure_false]

end Cslib.Crypto.BlumGoldwasser
