/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BlumGoldwasser.Security
public import CslibFrontier.Crypto.Game.Concrete
-- `import all`: reads private `hybridGame`, `eval_gameOn_blumGoldwasser`,
-- `advantage_gameOn_hybridZero_le`, and `advantage_hybrid_step_eq` from `BlumGoldwasser.Security`.
import all CslibFrontier.Crypto.Computational.BlumGoldwasser.Security
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PPT

/-!
# Concrete Security for Blum–Goldwasser Encryption

This module extracts explicit non-asymptotic concrete security bounds for the word-level
Goldreich–Levin variant of Blum–Goldwasser public-key encryption
(`CslibFrontier/Crypto/Computational/BlumGoldwasser/Scheme.lean`) together with strict-PPT breaks
witnessing the necessity of the prime-size assumption and of both fresh seed sampling and the
Goldreich–Levin mask.

## Main definitions

* `Cslib.Crypto.BlumGoldwasser.bgIdealPadGame`: ideal one-time-pad ciphertext game for `k`-bit
  plaintexts where ciphertext bits are independent uniform coins independent of the challenge bit.
* `Cslib.Crypto.BlumGoldwasser.fixedModulusAdv`: uniform strict-PPT key-recovery distinguisher
  against any fixed Blum modulus `d : BlumDesc`.
* `Cslib.Crypto.BlumGoldwasser.bgFixedSeedEncrypt` and `Cslib.Crypto.BlumGoldwasser.fixedSeedAdv`:
  ablation fixing the Rabin seed `s₀ = 1` while retaining a fresh Goldreich–Levin mask, and its
  uniform strict-PPT distinguisher.
* `Cslib.Crypto.BlumGoldwasser.bgZeroMaskEncrypt` and `Cslib.Crypto.BlumGoldwasser.zeroMaskAdv`:
  ablation zeroing the Goldreich–Levin mask while retaining fresh Rabin seed sampling, and its
  uniform strict-PPT distinguisher.
* `Cslib.Crypto.BlumGoldwasser.partialStateOneAdv`: uniform strict-PPT partial-leakage adversary
  for `1`-bit messages that exploits `finalState = 1` on the unablated `encrypt` scheme.

## Main results

* `Cslib.Crypto.BlumGoldwasser.advantage_gameOn_bgIdealPadGame_le`: concrete single-side bound
  `5 / 2 ^ n + ∑ i : Fin k, Game.guessingAdvantage (rabinParityGame ...)` against
  `bgIdealPadGame`.
* `Cslib.Crypto.BlumGoldwasser.advantage_blumGoldwasser_le`: concrete IND-CPA advantage bound
  `10 / 2 ^ n + ∑ b : Bool, ∑ i : Fin k, Game.guessingAdvantage (rabinParityGame ...)` for any
  `WordAdversary`.
* `Cslib.Crypto.BlumGoldwasser.indistinguishableWithin_bgIdealPad_of_rabinParity` and
  `Cslib.Crypto.BlumGoldwasser.indistinguishableWithin_blumGoldwasser_of_rabinParity`: conditional
  concrete `Game.IndistinguishableWithin` transfers from bounded Rabin-parity prediction.
* `Cslib.Crypto.BlumGoldwasser.indcpaOn_blumGoldwasser_of_rabinParityWithin`: asymptotic
  `INDCPAOn` recovery from concrete parity indistinguishability along a polynomial schedule.
* `Cslib.Crypto.BlumGoldwasser.advantage_gameOn_fixedModulusAdv` and
  `Cslib.Crypto.BlumGoldwasser.not_indcpaOn_blumGoldwasser_fixedModulus`: `advantage = 1` break
  refuting fixed-modulus `INDCPAOn` and any `< 1` `Game.IndistinguishableWithin` claim.
* `Cslib.Crypto.BlumGoldwasser.advantage_bgFixedSeedEncrypt` and
  `Cslib.Crypto.BlumGoldwasser.advantage_bgZeroMaskEncrypt`: `advantage = 1` breaks for the two
  ablation schemes (`s₀ = 1` and `mask = 0`), independent of key generation.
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

/-! ### 1. Concrete hybrid bounds and Rabin-parity reduction -/

/-- **Ideal one-time-pad game** for `k`-bit Blum–Goldwasser encryption: draws `d ← gen n`, lets
`adversary.choose` pick a pair `(m₀, m₁)`, and if `validMessages k` holds, feeds `adversary.guess`
a fresh mask `mask`, fresh uniform quadratic residue `s`, and `k` uniform pad bits independent of
the challenge bit. -/
@[expose] noncomputable def bgIdealPadGame (k : ℕ) (gen : ℕ → ProbComp BlumDesc)
    (adversary : WordAdversary) (n : ℕ) : Game :=
  (ProbComp.eval (gen n)).bind fun d =>
    (ProbComp.eval (adversary.choose n (encNat d.modulus))).bind fun choice =>
      if validMessages k n (encNat d.modulus) (ChoiceOut.msg₀ choice) (ChoiceOut.msg₁ choice) then
        (uniformQR d).bind fun s =>
          (BitString.uniformList d.modulus.bits.length).bind fun mask =>
            (BitString.uniformList k).bind fun padBits =>
              ProbComp.eval (adversary.guess n (ChoiceOut.state choice)
                (encProd encBits (encProd encNat encBits)
                  (mask, (s : ZMod d.modulus).val, padBits)))
      else
        PMF.pure false

private theorem hybridGame_top_eq_bgIdealPadGame (k : ℕ) (gen : ℕ → ProbComp BlumDesc)
    (adversary : WordAdversary) (bit : Bool) (n : ℕ) :
    hybridGame k k gen adversary bit n = bgIdealPadGame k gen adversary n := by
  unfold hybridGame bgIdealPadGame
  peel_binds d choice
  by_cases hval : validMessages k n (encNat d.modulus) (ChoiceOut.msg₀ choice)
      (ChoiceOut.msg₁ choice) = true
  · simp only [hval, ↓reduceIte]
    have hmlen : (if bit then ChoiceOut.msg₁ choice else ChoiceOut.msg₀ choice).length = k := by
      simp only [validMessages, decide_eq_true_eq] at hval
      cases bit <;> simp [hval]
    simp only [List.drop_eq_nil_iff.mpr hmlen.le, bgStream_nil, List.append_nil]
  · simp only [hval, Bool.false_eq_true, ↓reduceIte]

/-- **Concrete single-side ideal-pad bound:** for any key generator `gen` with `n`-bit primes and
any `WordAdversary`, the distance from `gameOn (validMessages k) (keyGen gen) encrypt` (at bit
`bit`) to `bgIdealPadGame` at parameter `n` is at most `5 / 2 ^ n` plus the sum of the `k` Rabin
parity-prediction guessing advantages of `bgStepPredictor k i adversary bit`. -/
theorem advantage_gameOn_bgIdealPadGame_le (k : ℕ) (gen : ℕ → ProbComp BlumDesc)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (adversary : WordAdversary) (bit : Bool) (n : ℕ) :
    Game.advantage
      (ProbComp.eval (gameOn (validMessages k) (keyGen gen) encrypt adversary bit n))
      (bgIdealPadGame k gen adversary n) ≤
      5 / 2 ^ n + ∑ i : Fin k, Game.guessingAdvantage
        (rabinParityGame (fun m => ProbComp.eval (gen m))
          (bgStepPredictor k i.val adversary bit) n) := by
  have hsum : Game.advantage (hybridGame k 0 gen adversary bit n)
      (bgIdealPadGame k gen adversary n) ≤
      ∑ i : Fin k, Game.guessingAdvantage (rabinParityGame
        (fun m => ProbComp.eval (gen m)) (bgStepPredictor k i.val adversary bit) n) := by
    rw [← hybridGame_top_eq_bgIdealPadGame k gen adversary bit n,
      Fin.sum_univ_eq_sum_range (fun i => Game.guessingAdvantage (rabinParityGame
        (fun m => ProbComp.eval (gen m)) (bgStepPredictor k i adversary bit) n))]
    refine (Game.advantage_hybrid_le_sum (fun i => hybridGame k i gen adversary bit n) k).trans
      (Finset.sum_le_sum fun i hi => ?_)
    exact (advantage_hybrid_step_eq (Finset.mem_range.mp hi) gen adversary bit n).le
  exact (Game.advantage_triangle _ (hybridGame k 0 gen adversary bit n) _).trans
    (add_le_add (advantage_gameOn_hybridZero_le k gen hsize adversary bit n) hsum)

/-- **Concrete IND-CPA advantage bound:** for any key generator `gen` with `n`-bit primes and any
`WordAdversary`, the IND-CPA distinguishing advantage of `adversary` against `k`-bit Blum–Goldwasser
encryption at security parameter `n` is at most `10 / 2 ^ n` plus the sum over
`(b, i) : Bool × Fin k` of the Rabin parity-prediction advantages of
`bgStepPredictor k i adversary b`. -/
theorem advantage_blumGoldwasser_le (k : ℕ) (gen : ℕ → ProbComp BlumDesc)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (adversary : WordAdversary) (n : ℕ) :
    Encryption.advantage (gameOn (validMessages k) (keyGen gen) encrypt adversary) n ≤
      10 / 2 ^ n + ∑ b : Bool, ∑ i : Fin k, Game.guessingAdvantage
        (rabinParityGame (fun m => ProbComp.eval (gen m))
          (bgStepPredictor k i.val adversary b) n) := by
  have h0 := advantage_gameOn_bgIdealPadGame_le k gen hsize adversary false n
  have h1 := advantage_gameOn_bgIdealPadGame_le k gen hsize adversary true n
  have htri : Encryption.advantage (gameOn (validMessages k) (keyGen gen) encrypt adversary) n ≤
      Game.advantage
        (ProbComp.eval (gameOn (validMessages k) (keyGen gen) encrypt adversary false n))
        (bgIdealPadGame k gen adversary n) +
      Game.advantage
        (ProbComp.eval (gameOn (validMessages k) (keyGen gen) encrypt adversary true n))
        (bgIdealPadGame k gen adversary n) := by
    rw [Encryption.advantage]
    game_trans [bgIdealPadGame k gen adversary n] using [le_rfl, le_rfl]
  refine htri.trans ((add_le_add h0 h1).trans_eq ?_)
  rw [Fintype.sum_bool]
  ring

/-- **Conditional concrete ideal-pad transfer:** turns a bounded Rabin-parity prediction bound
`(ParityWithin, εPar)` into a concrete `Game.IndistinguishableWithin` bound between `gameOn ... bit`
and `bgIdealPadGame` via caller-supplied predictor resource projections `projP`. -/
theorem indistinguishableWithin_bgIdealPad_of_rabinParity
    {Resource ParityRes : Type*} {k : ℕ} {gen : ℕ → ProbComp BlumDesc}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    {Within : ℕ → Resource → WordAdversary → Prop}
    {ParityWithin : ℕ → ParityRes → (ℕ → (ℕ × ℕ) × List Bool → ProbComp Bool) → Prop}
    {εPar : ℕ → ParityRes → ℝ≥0}
    (hParity : Game.IndistinguishableWithin
      (fun P n => rabinParityGame (fun m => ProbComp.eval (gen m)) P n)
      (fun _ _ => PMF.uniformOfFintype Bool) ParityWithin εPar)
    (bit : Bool) (projP : ℕ → ℕ → Resource → ParityRes)
    (hproj : ∀ n r A, Within n r A →
      ∀ i : Fin k, ParityWithin n (projP n i.val r) (bgStepPredictor k i.val A bit)) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (gameOn (validMessages k) (keyGen gen) encrypt A bit n))
      (fun A n => bgIdealPadGame k gen A n)
      Within (fun n r => 5 / 2 ^ n + ∑ i : Fin k, εPar n (projP n i.val r)) := by
  intro n r A hA
  refine (advantage_gameOn_bgIdealPadGame_le k gen hsize A bit n).trans ?_
  refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
  exact hParity n (projP n i.val r) (bgStepPredictor k i.val A bit) (hproj n r A hA i)

/-- **Conditional concrete IND-CPA transfer:** turns a bounded Rabin-parity prediction bound
`(ParityWithin, εPar)` into a concrete `Game.IndistinguishableWithin` IND-CPA bound for
`k`-bit Blum–Goldwasser encryption via caller-supplied predictor projections `projP`. -/
theorem indistinguishableWithin_blumGoldwasser_of_rabinParity
    {Resource ParityRes : Type*} {k : ℕ} {gen : ℕ → ProbComp BlumDesc}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    {Within : ℕ → Resource → WordAdversary → Prop}
    {ParityWithin : ℕ → ParityRes → (ℕ → (ℕ × ℕ) × List Bool → ProbComp Bool) → Prop}
    {εPar : ℕ → ParityRes → ℝ≥0}
    (hParity : Game.IndistinguishableWithin
      (fun P n => rabinParityGame (fun m => ProbComp.eval (gen m)) P n)
      (fun _ _ => PMF.uniformOfFintype Bool) ParityWithin εPar)
    (projP : Bool → ℕ → ℕ → Resource → ParityRes)
    (hproj : ∀ n r A, Within n r A →
      ∀ (b : Bool) (i : Fin k),
        ParityWithin n (projP b n i.val r) (bgStepPredictor k i.val A b)) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (gameOn (validMessages k) (keyGen gen) encrypt A false n))
      (fun A n => ProbComp.eval (gameOn (validMessages k) (keyGen gen) encrypt A true n))
      Within (fun n r => 10 / 2 ^ n + ∑ b : Bool, ∑ i : Fin k, εPar n (projP b n i.val r)) := by
  intro n r A hA
  refine (advantage_blumGoldwasser_le k gen hsize A n).trans ?_
  refine add_le_add le_rfl (Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun i _ => ?_)
  exact hParity n (projP b n i.val r) (bgStepPredictor k i.val A b) (hproj n r A hA b i)

private theorem negligible_fin_sum : ∀ {k : ℕ} {f : Fin k → ℕ → ℝ≥0},
    (∀ i : Fin k, Negligible (f i)) → Negligible fun n => ∑ i : Fin k, f i n
  | 0, _, _ => by simp [negligible_zero]
  | k + 1, f, hf => by
    have hrest : Negligible fun n => ∑ i : Fin k, f i.succ n :=
      negligible_fin_sum fun i => hf i.succ
    have hsum : Negligible (fun n => f 0 n + ∑ i : Fin k, f i.succ n) := (hf 0).add hrest
    simpa only [Fin.sum_univ_succ] using hsum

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
  have hnegB : Negligible bound :=
    (negligible_const_div_two_pow 10).add
      ((negligible_fin_sum fun i => hneg _ (hrt i)).add
        (negligible_fin_sum fun i => hneg _ (hrf i)))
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

/-! ### 2. Shared break helpers and fixed-modulus necessity -/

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

private theorem not_indistinguishableWithin_of_adv_eq_one {Resource : Type*}
    {game0 game1 : WordAdversary → ℕ → Game}
    {Within : ℕ → Resource → WordAdversary → Prop} {ε : ℕ → Resource → ℝ≥0}
    (A : WordAdversary) (hA : A.IsPPT) (hsub : ∀ {m s B}, B.IsPPT → Within m s B)
    {n : ℕ} {r : Resource}
    (hadv : Game.advantage (game0 A n) (game1 A n) = 1) (hlt : ε n r < 1) :
    ¬ Game.IndistinguishableWithin game0 game1 Within ε :=
  Game.IndistinguishableWithin.not_of_lt n r A (hsub hA) (hlt.trans_eq hadv.symm)

private theorem not_indcpaOn_of_isPPT_adv_eq_one
    {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    (A : WordAdversary) (hA : A.IsPPT)
    (hadv : ∀ n, Encryption.advantage (gameOn valid keyGen encrypt A) n = 1) :
    ¬ INDCPAOn valid encBits keyGen encrypt :=
  fun hind => not_negligible_const one_ne_zero (by simpa only [hadv] using hind A hA)

private theorem advantage_pure_false_true :
    Game.advantage (PMF.pure false) (PMF.pure true) = 1 := by
  rw [Game.advantage_comm, Game.advantage_pure_false]
  simp [Game.succProbability]

/-- Uniform strict-PPT distinguisher embedding secret prime factors `(d.p, d.q)` for a fixed Blum
modulus `d : BlumDesc` and recovering bit `0` of any `k`-bit challenge plaintext (`1 ≤ k`). -/
noncomputable def fixedModulusAdv (d : BlumDesc) (k : ℕ) : WordAdversary where
  choose := fun _ _ =>
    pure ((List.replicate k false, List.replicate k true), encProd encNat encNat (d.p, d.q))
  guess := fun _ sk ct => pure ((decrypt sk ct).headD false)

attribute [local fun_prop] computableInPolyTime_decrypt

/-- `fixedModulusAdv d k` is uniform strict PPT. -/
theorem isPPT_fixedModulusAdv (d : BlumDesc) (k : ℕ) : (fixedModulusAdv d k).IsPPT where
  choose := (ComputableInPolyTime.const _).isPPTOn
  guess := by ppt [fixedModulusAdv]

private theorem replicate_bit_headD {k : ℕ} (hk : 1 ≤ k) (b : Bool) :
    (List.replicate k b).headD false = b := by
  cases k with
  | zero => omega
  | succ k => simp [List.replicate_succ]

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
  cases bit
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [replicate_bit_headD hk]
  · simp only [↓reduceIte]
    rw [replicate_bit_headD hk]

/-- Exact `advantage = 1` for `fixedModulusAdv d k` against any fixed Blum modulus `d` (`1 ≤ k`). -/
theorem advantage_gameOn_fixedModulusAdv {d : BlumDesc} {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    Encryption.advantage (gameOn (validMessages k) (keyGen fun _ => pure d) encrypt
      (fixedModulusAdv d k)) n = 1 := by
  rw [Encryption.advantage, eval_gameOn_fixedModulusAdv hk false n,
    eval_gameOn_fixedModulusAdv hk true n, advantage_pure_false_true]

/-- Fixed-modulus key generation cannot satisfy `Game.IndistinguishableWithin` at any bound
`< 1` admitting uniform strict-PPT word adversaries (`1 ≤ k`). -/
theorem not_indistinguishableWithin_fixedModulus {Resource : Type*}
    {Within : ℕ → Resource → WordAdversary → Prop} {ε : ℕ → Resource → ℝ≥0}
    {d : BlumDesc} {k : ℕ} (hk : 1 ≤ k) (hsub : ∀ {m s B}, B.IsPPT → Within m s B)
    {n : ℕ} {r : Resource} (hlt : ε n r < 1) :
    ¬ Game.IndistinguishableWithin
      (fun A m => ProbComp.eval
        (gameOn (validMessages k) (keyGen fun _ => pure d) encrypt A false m))
      (fun A m => ProbComp.eval
        (gameOn (validMessages k) (keyGen fun _ => pure d) encrypt A true m))
      Within ε :=
  not_indistinguishableWithin_of_adv_eq_one (fixedModulusAdv d k)
    (isPPT_fixedModulusAdv d k) hsub (advantage_gameOn_fixedModulusAdv hk n) hlt

/-- **Necessity of growing modulus (`hsize`):** for any fixed `d : BlumDesc` and `1 ≤ k`,
`INDCPAOn (validMessages k) encBits (keyGen fun _ => pure d) encrypt` is false. -/
theorem not_indcpaOn_blumGoldwasser_fixedModulus {d : BlumDesc} {k : ℕ} (hk : 1 ≤ k) :
    ¬ INDCPAOn (validMessages k) encBits (keyGen fun _ => pure d) encrypt :=
  not_indcpaOn_of_isPPT_adv_eq_one (fixedModulusAdv d k) (isPPT_fixedModulusAdv d k)
    (advantage_gameOn_fixedModulusAdv hk)

/-! ### 3. Structural ablations: fixed seed and zero Goldreich–Levin mask -/

/-- **Fixed-seed ablation** of Blum–Goldwasser encryption: keeps the fresh uniform Goldreich–Levin
mask `mask ← BitString.sampleList |N|`, but fixes the Rabin seed to `s₀ = 1` instead of sampling a
random residue. -/
@[expose] noncomputable def bgFixedSeedEncrypt (_n : ℕ) (pk m : List Bool) :
    ProbComp (List Bool) := do
  let N := ofBits pk
  let mask ← BitString.sampleList (encNat N).length
  let res := bgStream N mask (powMod N 1 2) m
  return encProd encBits (encProd encNat encBits) (mask, res.1, res.2)

/-- Uniform strict-PPT distinguisher against `bgFixedSeedEncrypt` (`1 ≤ k`): extracts `mask` and
`ctBits` from the ciphertext and XORs `ctBits[0]` with `mask[0]`. -/
noncomputable def fixedSeedAdv (k : ℕ) : WordAdversary where
  choose := fun _ _ => pure ((List.replicate k false, List.replicate k true), [])
  guess := fun _ _ ct => pure ((dropDelimited (dropDelimited ct)).headD false ^^
    (undelimit ct).headD false)

/-- `fixedSeedAdv k` is uniform strict PPT. -/
theorem isPPT_fixedSeedAdv (k : ℕ) : (fixedSeedAdv k).IsPPT where
  choose := (ComputableInPolyTime.const _).isPPTOn
  guess := by ppt [fixedSeedAdv]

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

private theorem blum_one_lt_modulus (d : BlumDesc) : 1 < d.modulus := by
  have hp := d.hp.two_le
  have hq := d.hq.two_le
  change 1 < d.p * d.q
  nlinarith

private theorem listDot_one_of_ne_nil {mask : List Bool} (hne : mask ≠ []) :
    listDot mask [true] = mask.headD false := by
  cases mask with
  | nil => exact absurd rfl hne
  | cons m0 ms =>
    simp only [listDot, List.zipWith_cons_cons, List.zipWith_nil_right, List.foldl_cons,
      List.foldl_nil, List.headD_cons]
    cases m0 <;> rfl

/-- Exact evaluation of `gameOn` on `bgFixedSeedEncrypt` with `fixedSeedAdv k`: returns `PMF.pure
bit` for every `gen`, `n`, and `1 ≤ k`. -/
theorem eval_gameOn_bgFixedSeed {k : ℕ} (hk : 1 ≤ k) (gen : ℕ → ProbComp BlumDesc)
    (bit : Bool) (n : ℕ) :
    ProbComp.eval (gameOn (validMessages k) (keyGen gen) bgFixedSeedEncrypt
      (fixedSeedAdv k) bit n) = PMF.pure bit := by
  refine eval_gameOn_deterministic fun keys hk' choice hc => ?_
  obtain ⟨d, rfl⟩ := exists_of_mem_support_keyGen hk'
  have hc' : choice = ((List.replicate k false, List.replicate k true), []) := by
    simpa only [fixedSeedAdv, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] using hc
  subst hc'
  refine ⟨by simp [validMessages], fun ct hct => ?_⟩
  simp only [bgFixedSeedEncrypt, ofBits_encNat, ProbComp.eval_bind, ProbComp.eval_pure,
    BitString.eval_sampleList, PMF.mem_support_bind_iff, PMF.support_pure,
    Set.mem_singleton_iff] at hct
  obtain ⟨mask, hmask, rfl⟩ := hct
  have hpow : powMod d.modulus 1 2 = 1 := by
    rw [powMod_of_ne_zero d.modulus_pos.ne', one_pow, Nat.mod_eq_of_lt (blum_one_lt_modulus d)]
  have hmask_ne : mask ≠ [] := by
    intro hnil
    have hlen := BitString.length_of_mem_support_uniformList hmask
    have hpos : 0 < d.modulus.size := Nat.size_pos.mpr d.modulus_pos
    rw [hnil, List.length_nil, encNat_apply, Nat.size_eq_bits_len] at hlen
    omega
  have hbits1 : (1 : ℕ).bits = [true] := rfl
  have hstream : ((bgStream d.modulus mask 1
      (if bit then List.replicate k true else List.replicate k false)).2).headD false =
      (bit ^^ mask.headD false) := by
    cases k with
    | zero => omega
    | succ k =>
      cases bit <;>
        simp [List.replicate_succ, bgStream_cons, hbits1, listDot_one_of_ne_nil hmask_ne]
  simp only [fixedSeedAdv, ProbComp.eval_pure, ChoiceOut.msg₀_mk, ChoiceOut.msg₁_mk,
    undelimit_bgCiphertext, dropDelimited_bgCiphertext, hpow]
  rw [hstream]
  cases bit <;> cases mask.headD false <;> rfl

/-- Exact `advantage = 1` against `bgFixedSeedEncrypt` for any generator `gen` (`1 ≤ k`). -/
theorem advantage_bgFixedSeedEncrypt {k : ℕ} (hk : 1 ≤ k) (gen : ℕ → ProbComp BlumDesc)
    (n : ℕ) :
    Encryption.advantage (gameOn (validMessages k) (keyGen gen) bgFixedSeedEncrypt
      (fixedSeedAdv k)) n = 1 := by
  rw [Encryption.advantage, eval_gameOn_bgFixedSeed hk gen false n,
    eval_gameOn_bgFixedSeed hk gen true n, advantage_pure_false_true]

/-- `bgFixedSeedEncrypt` cannot satisfy `Game.IndistinguishableWithin` at any bound `< 1`
admitting uniform strict-PPT word adversaries (`1 ≤ k`). -/
theorem not_indistinguishableWithin_bgFixedSeedEncrypt {Resource : Type*}
    {Within : ℕ → Resource → WordAdversary → Prop} {ε : ℕ → Resource → ℝ≥0}
    {k : ℕ} (hk : 1 ≤ k) (gen : ℕ → ProbComp BlumDesc)
    (hsub : ∀ {m s B}, B.IsPPT → Within m s B) {n : ℕ} {r : Resource} (hlt : ε n r < 1) :
    ¬ Game.IndistinguishableWithin
      (fun A m => ProbComp.eval
        (gameOn (validMessages k) (keyGen gen) bgFixedSeedEncrypt A false m))
      (fun A m => ProbComp.eval
        (gameOn (validMessages k) (keyGen gen) bgFixedSeedEncrypt A true m))
      Within ε :=
  not_indistinguishableWithin_of_adv_eq_one (fixedSeedAdv k)
    (isPPT_fixedSeedAdv k) hsub (advantage_bgFixedSeedEncrypt hk gen n) hlt

/-- **Necessity of fresh seed sampling:** omitting seed randomness (`s₀ = 1`) breaks `INDCPAOn`
for every key generator `gen` (`1 ≤ k`). -/
theorem not_indcpaOn_bgFixedSeedEncrypt {k : ℕ} (hk : 1 ≤ k) (gen : ℕ → ProbComp BlumDesc) :
    ¬ INDCPAOn (validMessages k) encBits (keyGen gen) bgFixedSeedEncrypt :=
  not_indcpaOn_of_isPPT_adv_eq_one (fixedSeedAdv k) (isPPT_fixedSeedAdv k)
    (advantage_bgFixedSeedEncrypt hk gen)

/-- **Zero-mask ablation** of Blum–Goldwasser encryption: keeps full fresh Rabin seed sampling, but
sets the Goldreich–Levin inner-product mask to all `false`. -/
@[expose] noncomputable def bgZeroMaskEncrypt (n : ℕ) (pk m : List Bool) :
    ProbComp (List Bool) := do
  let N := ofBits pk
  let r ← ProbComp.sampleModNat (n + (encNat N).length) N
  let mask := List.replicate (encNat N).length false
  let s₀ := unitOrOne N r
  let res := bgStream N mask (powMod N s₀ 2) m
  return encProd encBits (encProd encNat encBits) (mask, res.1, res.2)

/-- Uniform strict-PPT distinguisher against `bgZeroMaskEncrypt` (`1 ≤ k`): outputs `ctBits[0]`. -/
noncomputable def zeroMaskAdv (k : ℕ) : WordAdversary where
  choose := fun _ _ => pure ((List.replicate k false, List.replicate k true), [])
  guess := fun _ _ ct => pure ((dropDelimited (dropDelimited ct)).headD false)

/-- `zeroMaskAdv k` is uniform strict PPT. -/
theorem isPPT_zeroMaskAdv (k : ℕ) : (zeroMaskAdv k).IsPPT where
  choose := (ComputableInPolyTime.const _).isPPTOn
  guess := by ppt [zeroMaskAdv]

private theorem listDot_replicate_false : ∀ (len : ℕ) (bs : List Bool),
    listDot (List.replicate len false) bs = false
  | 0, _ => by simp [listDot]
  | len + 1, [] => by simp [listDot]
  | len + 1, b :: bs => by
    simp only [List.replicate_succ, listDot_cons, listDot_replicate_false len bs]
    cases b <;> rfl

private theorem bgStream_replicate_false (N s len : ℕ) (m : List Bool) :
    (bgStream N (List.replicate len false) s m).2 = m := by
  induction m generalizing s with
  | nil => simp [bgStream]
  | cons b m ih => simp [bgStream_cons, listDot_replicate_false, ih]

/-- Exact evaluation of `gameOn` on `bgZeroMaskEncrypt` with `zeroMaskAdv k`: returns `PMF.pure bit`
for every `gen`, `n`, and `1 ≤ k`. -/
theorem eval_gameOn_bgZeroMask {k : ℕ} (hk : 1 ≤ k) (gen : ℕ → ProbComp BlumDesc)
    (bit : Bool) (n : ℕ) :
    ProbComp.eval (gameOn (validMessages k) (keyGen gen) bgZeroMaskEncrypt
      (zeroMaskAdv k) bit n) = PMF.pure bit := by
  refine eval_gameOn_deterministic fun keys hk' choice hc => ?_
  obtain ⟨d, rfl⟩ := exists_of_mem_support_keyGen hk'
  have hc' : choice = ((List.replicate k false, List.replicate k true), []) := by
    simpa only [zeroMaskAdv, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] using hc
  subst hc'
  refine ⟨by simp [validMessages], fun ct hct => ?_⟩
  simp only [bgZeroMaskEncrypt, ofBits_encNat, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hct
  obtain ⟨r, _, rfl⟩ := hct
  simp only [zeroMaskAdv, ProbComp.eval_pure, ChoiceOut.msg₀_mk, ChoiceOut.msg₁_mk,
    dropDelimited_bgCiphertext, bgStream_replicate_false]
  cases bit
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [replicate_bit_headD hk]
  · simp only [↓reduceIte]
    rw [replicate_bit_headD hk]

/-- Exact `advantage = 1` against `bgZeroMaskEncrypt` for any generator `gen` (`1 ≤ k`). -/
theorem advantage_bgZeroMaskEncrypt {k : ℕ} (hk : 1 ≤ k) (gen : ℕ → ProbComp BlumDesc) (n : ℕ) :
    Encryption.advantage (gameOn (validMessages k) (keyGen gen) bgZeroMaskEncrypt
      (zeroMaskAdv k)) n = 1 := by
  rw [Encryption.advantage, eval_gameOn_bgZeroMask hk gen false n,
    eval_gameOn_bgZeroMask hk gen true n, advantage_pure_false_true]

/-- `bgZeroMaskEncrypt` cannot satisfy `Game.IndistinguishableWithin` at any bound `< 1`
admitting uniform strict-PPT word adversaries (`1 ≤ k`). -/
theorem not_indistinguishableWithin_bgZeroMaskEncrypt {Resource : Type*}
    {Within : ℕ → Resource → WordAdversary → Prop} {ε : ℕ → Resource → ℝ≥0}
    {k : ℕ} (hk : 1 ≤ k) (gen : ℕ → ProbComp BlumDesc)
    (hsub : ∀ {m s B}, B.IsPPT → Within m s B) {n : ℕ} {r : Resource} (hlt : ε n r < 1) :
    ¬ Game.IndistinguishableWithin
      (fun A m => ProbComp.eval
        (gameOn (validMessages k) (keyGen gen) bgZeroMaskEncrypt A false m))
      (fun A m => ProbComp.eval
        (gameOn (validMessages k) (keyGen gen) bgZeroMaskEncrypt A true m))
      Within ε :=
  not_indistinguishableWithin_of_adv_eq_one (zeroMaskAdv k)
    (isPPT_zeroMaskAdv k) hsub (advantage_bgZeroMaskEncrypt hk gen n) hlt

/-- **Necessity of the Goldreich–Levin mask:** zeroing `mask` breaks `INDCPAOn` for every key
generator `gen` (`1 ≤ k`), even under `RabinOneWay` / `FactoringHard`. -/
theorem not_indcpaOn_bgZeroMaskEncrypt {k : ℕ} (hk : 1 ≤ k) (gen : ℕ → ProbComp BlumDesc) :
    ¬ INDCPAOn (validMessages k) encBits (keyGen gen) bgZeroMaskEncrypt :=
  not_indcpaOn_of_isPPT_adv_eq_one (zeroMaskAdv k) (isPPT_zeroMaskAdv k)
    (advantage_bgZeroMaskEncrypt hk gen)

/-! ### 4. Partial-leakage witness on the unablated scheme -/

/-- Uniform strict-PPT partial-leakage adversary for `1`-bit challenges against the unablated
`encrypt` scheme: checks whether `finalState = 1` and recovers `m[0] = ctBits[0] ^^ mask[0]`
whenever that event occurs, outputting `false` otherwise. -/
noncomputable def partialStateOneAdv : WordAdversary where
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

private theorem undelimit_dropDelimited_bgCiphertext (mask : List Bool) (finalState : ℕ)
    (ctBits : List Bool) :
    undelimit (dropDelimited (encProd encBits (encProd encNat encBits)
      (mask, finalState, ctBits))) = encNat finalState := by
  simp only [encProd_apply, encBits_apply]
  rw [dropDelimited_delimit_append]
  exact undelimit_delimit_append (encNat finalState) ctBits

private theorem powMod_sq_eq_one_of_powMod_four_eq_one (d : BlumDesc) {s₀ : ℕ}
    (hcop : s₀.Coprime d.modulus) (h4 : powMod d.modulus (powMod d.modulus s₀ 2) 2 = 1) :
    powMod d.modulus s₀ 2 = 1 := by
  have : NeZero d.modulus := ⟨d.modulus_pos.ne'⟩
  have : Fact (1 < d.modulus) := ⟨blum_one_lt_modulus d⟩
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

private theorem eval_partialStateOne_ct (d : BlumDesc) (s₀ : ℕ) (hcop : s₀.Coprime d.modulus)
    (mask : List Bool) (hmask : mask ∈ (BitString.uniformList (encNat d.modulus).length).support)
    (bit : Bool) :
    let res := bgStream d.modulus mask (powMod d.modulus s₀ 2) [bit]
    (if res.1 == 1 then res.2.headD false ^^ mask.headD false else false) =
      (bit && decide (powMod d.modulus s₀ 2 = 1)) := by
  have hmask_ne : mask ≠ [] := by
    intro hnil
    have hlen := BitString.length_of_mem_support_uniformList hmask
    have hpos : 0 < d.modulus.size := Nat.size_pos.mpr d.modulus_pos
    rw [hnil, List.length_nil, encNat_apply] at hlen
    rw [Nat.size_eq_bits_len] at hlen
    omega
  have hbits1 : (1 : ℕ).bits = [true] := rfl
  have hdot := listDot_one_of_ne_nil hmask_ne
  simp only [bgStream_cons, bgStream_nil]
  by_cases hs : powMod d.modulus s₀ 2 = 1
  · have hpow1 : powMod d.modulus 1 2 = 1 := by
      rw [powMod_of_ne_zero d.modulus_pos.ne', one_pow, Nat.mod_eq_of_lt (blum_one_lt_modulus d)]
    rw [hs, hpow1]
    simp only [beq_self_eq_true, ↓reduceIte, List.headD_cons, hbits1, hdot, decide_true,
      Bool.and_true]
    cases bit <;> cases mask.headD false <;> rfl
  · have hne : powMod d.modulus (powMod d.modulus s₀ 2) 2 ≠ 1 := fun h4 =>
      hs (powMod_sq_eq_one_of_powMod_four_eq_one d hcop h4)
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
