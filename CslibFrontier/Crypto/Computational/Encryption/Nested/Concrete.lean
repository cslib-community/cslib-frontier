/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.Nested
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.PPT

/-!
# Concrete security of `n`-way nested encryption

Concrete `Game.IndistinguishableWithin` transfers, concrete-to-asymptotic bridges, and certified
exact-advantage breaks for `Cslib.Crypto.Cipher.nested` and `Cslib.Crypto.Cipher.nestedExperiment`
([BonehShoup2023], §2.4, Theorem 2.12, p. 37):

* **Zero-loss concrete `1`-layer ⇒ `n`-layer transfer:**
  `nestedExperiment_indistinguishableWithin_of_oneTime` transfers any concrete
  `(SourceWithin, ε)` security of `(E sec).oneTimeExperiment (sampleKey sec) (valid sec)` to
  `(E sec).nestedExperiment (sampleKey sec) (valid sec) n` with zero loss under
  `(E sec).PreservesValid`, via `advantage_nestedExperiment_eq`.
* **Concrete-to-asymptotic bridge:** `indistinguishable_nestedExperiment_of_indistinguishableWithin`
  lifts concrete one-time security along polynomial resource schedules to the asymptotic `n`-way
  nested `Game.Indistinguishable` conclusion of
  `indistinguishable_nestedExperiment_of_oneTimeExperiment`.
* **Plaintext-revealing break (`nestedEchoCipher`):** `echoNestedDistinguisher` achieves exact
  advantage `1` at any `n ≥ 1` on `nestedEchoCipher`, refuting `Game.IndistinguishableWithin` below
  `1` over arbitrary `{Within}`.
* **Concrete `PreservesValid` separation (`tagSwitchCipher`):** `tagSwitchCipher` satisfies exact
  `0`-error one-time security for *every* adversary (`eval_oneTimeExperiment_tagSwitchCipher_eq`,
  `tagSwitchCipher_oneTime_indistinguishableWithin`), yet breaks `2`-way nested security with
  exact advantage `1` via the certified uniform strict-PPT adversary `tagSwitchBreakAdversary`
  (`isPPT_tagSwitchBreakAdversary`, `not_tagSwitch_nested_indistinguishableWithin_lt`).
-/

@[expose] public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Zero-loss concrete transfer and asymptotic bridge -/

/-- Concrete zero-loss transfer for Theorem 2.12 ([BonehShoup2023], §2.4, p. 37): under
`PreservesValid`, concrete `(SourceWithin, ε)` security of `oneTimeExperiment` transfers via
`nestedToSingleAdversary` to `nestedExperiment n` with error `fun sec r => ε sec (mapRes sec r)`.
-/
theorem nestedExperiment_indistinguishableWithin_of_oneTime
    {K M σ σ' Resource : Type}
    (E : ℕ → Cipher K M M) (sampleKey : ℕ → ProbComp K) (valid : ℕ → M → M → Bool)
    (n : ℕ)
    (reduceState :
      (ℕ → TwoStage Unit (NestedRequest M n) (NestedChallenge K M n) Bool σ) →
      (ℕ → TwoStage Unit (MessagePair M) M Bool σ'))
    (hred : ∀ A sec,
      Experiment.advantage
          ((E sec).oneTimeExperiment (sampleKey sec) (valid sec)
            (nestedToSingleAdversary (E sec) (sampleKey sec) (valid sec) n (A sec)) false)
          ((E sec).oneTimeExperiment (sampleKey sec) (valid sec)
            (nestedToSingleAdversary (E sec) (sampleKey sec) (valid sec) n (A sec)) true) =
        Experiment.advantage
          ((E sec).oneTimeExperiment (sampleKey sec) (valid sec) (reduceState A sec) false)
          ((E sec).oneTimeExperiment (sampleKey sec) (valid sec) (reduceState A sec) true))
    (hpres : ∀ sec, (E sec).PreservesValid (sampleKey sec) (valid sec))
    {SourceWithin :
      ℕ → Resource → (ℕ → TwoStage Unit (MessagePair M) M Bool σ') → Prop}
    {TargetWithin :
      ℕ → Resource → (ℕ → TwoStage Unit (NestedRequest M n) (NestedChallenge K M n) Bool σ) →
      Prop}
    {ε : ℕ → Resource → ℝ≥0} (mapRes : ℕ → Resource → Resource)
    (hone : Game.IndistinguishableWithin
      (fun (B : ℕ → TwoStage Unit (MessagePair M) M Bool σ') sec =>
        ProbComp.eval ((E sec).oneTimeExperiment (sampleKey sec) (valid sec) (B sec) false))
      (fun B sec =>
        ProbComp.eval ((E sec).oneTimeExperiment (sampleKey sec) (valid sec) (B sec) true))
      SourceWithin ε)
    (hwithin : ∀ sec r A, TargetWithin sec r A →
      SourceWithin sec (mapRes sec r) (reduceState A)) :
    Game.IndistinguishableWithin
      (fun (A : ℕ → TwoStage Unit (NestedRequest M n) (NestedChallenge K M n) Bool σ) sec =>
        ProbComp.eval ((E sec).nestedExperiment (sampleKey sec) (valid sec) n (A sec) false))
      (fun A sec =>
        ProbComp.eval ((E sec).nestedExperiment (sampleKey sec) (valid sec) n (A sec) true))
      TargetWithin (fun sec r => ε sec (mapRes sec r)) := by
  intro sec r A hw
  have heq := advantage_nestedExperiment_eq (E sec) (sampleKey sec) (valid sec) (hpres sec) n
    (A sec)
  have hred' := hred A sec
  dsimp only [Experiment.advantage] at heq hred' ⊢
  rw [heq, hred']
  exact hone sec (mapRes sec r) (reduceState A) (hwithin sec r A hw)

/-- Direct concrete zero-loss `Nested` transfer instantiated with `reduceState := fun A sec =>
nestedToSingleAdversary (E sec) (sampleKey sec) (valid sec) n (A sec)`. -/
theorem nestedExperiment_indistinguishableWithin_of_oneTime_direct
    {K M σ Resource : Type}
    (E : ℕ → Cipher K M M) (sampleKey : ℕ → ProbComp K) (valid : ℕ → M → M → Bool)
    (n : ℕ) (hpres : ∀ sec, (E sec).PreservesValid (sampleKey sec) (valid sec))
    {SourceWithin :
      ℕ → Resource → (ℕ → TwoStage Unit (MessagePair M) M Bool (NestedReductionState K σ n)) →
      Prop}
    {TargetWithin :
      ℕ → Resource → (ℕ → TwoStage Unit (NestedRequest M n) (NestedChallenge K M n) Bool σ) →
      Prop}
    {ε : ℕ → Resource → ℝ≥0} (mapRes : ℕ → Resource → Resource)
    (hone : Game.IndistinguishableWithin
      (fun (B : ℕ → TwoStage Unit (MessagePair M) M Bool (NestedReductionState K σ n)) sec =>
        ProbComp.eval ((E sec).oneTimeExperiment (sampleKey sec) (valid sec) (B sec) false))
      (fun B sec =>
        ProbComp.eval ((E sec).oneTimeExperiment (sampleKey sec) (valid sec) (B sec) true))
      SourceWithin ε)
    (hwithin : ∀ sec r A, TargetWithin sec r A →
      SourceWithin sec (mapRes sec r)
        (fun s => nestedToSingleAdversary (E s) (sampleKey s) (valid s) n (A s))) :
    Game.IndistinguishableWithin
      (fun (A : ℕ → TwoStage Unit (NestedRequest M n) (NestedChallenge K M n) Bool σ) sec =>
        ProbComp.eval ((E sec).nestedExperiment (sampleKey sec) (valid sec) n (A sec) false))
      (fun A sec =>
        ProbComp.eval ((E sec).nestedExperiment (sampleKey sec) (valid sec) n (A sec) true))
      TargetWithin (fun sec r => ε sec (mapRes sec r)) :=
  nestedExperiment_indistinguishableWithin_of_oneTime E sampleKey valid n
    (fun A s => nestedToSingleAdversary (E s) (sampleKey s) (valid s) n (A s))
    (fun _ _ => rfl) hpres mapRes hone hwithin

/-- Concrete-to-asymptotic bridge: concrete one-time indistinguishability along polynomial resource
schedules yields asymptotic `Game.Indistinguishable` for `n`-way nesting via
`indistinguishable_nestedExperiment_of_oneTimeExperiment`. -/
theorem indistinguishable_nestedExperiment_of_indistinguishableWithin
    {K M Resource : Type} {encK : K ↪ List Bool} {encM : M ↪ List Bool}
    (E : ℕ → Cipher K M M) (sampleKey : ℕ → ProbComp K) (valid : ℕ → M → M → Bool)
    (hsampleKey : IsPPTOn encUnary encK sampleKey)
    (hencrypt : IsPPTOn (encProd encUnary (encProd encK encM)) encM
      fun ⟨sec, k, m⟩ => (E sec).encrypt k m)
    (hvalid : ComputableInPolyTime (fun ⟨sec, m₀, m₁⟩ => valid sec m₀ m₁)
      (encProd encUnary (encProd encM encM)) encBool)
    (hpres : ∀ sec, (E sec).PreservesValid (sampleKey sec) (valid sec))
    (n : ℕ)
    {Within : ∀ {σ' : Type},
      ℕ → Resource → (ℕ → TwoStage Unit (MessagePair M) M Bool σ') → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (PolyResource : (ℕ → Resource) → Prop)
    (hone : ∀ {σ' : Type} (_encσ' : σ' ↪ List Bool),
      Game.IndistinguishableWithin
        (fun (B : ℕ → TwoStage Unit (MessagePair M) M Bool σ') sec =>
          ProbComp.eval ((E sec).oneTimeExperiment (sampleKey sec) (valid sec) (B sec) false))
        (fun B sec =>
          ProbComp.eval ((E sec).oneTimeExperiment (sampleKey sec) (valid sec) (B sec) true))
        Within ε)
    (hsched : ∀ {σ' : Type} (encσ' : σ' ↪ List Bool)
      (B : ℕ → TwoStage Unit (MessagePair M) M Bool σ'),
      TwoStage.IsPPT encUnit (encMessagePair encM) encM encBool encσ' B →
      ∃ r : ℕ → Resource, PolyResource r ∧ ∀ sec, Within sec (r sec) B)
    (hneg : ∀ r : ℕ → Resource, PolyResource r → Negligible (fun sec => ε sec (r sec))) :
    ∀ {σ : Type} (encσ : σ ↪ List Bool),
      Game.Indistinguishable
        (fun (A : ℕ → TwoStage Unit (NestedRequest M n) (NestedChallenge K M n) Bool σ) sec =>
          ProbComp.eval ((E sec).nestedExperiment (sampleKey sec) (valid sec) n (A sec) false))
        (fun A sec =>
          ProbComp.eval ((E sec).nestedExperiment (sampleKey sec) (valid sec) n (A sec) true))
        (TwoStage.IsPPT encUnit (encNestedRequest encM n) (encNestedChallenge encK encM n)
          encBool encσ) := by
  refine indistinguishable_nestedExperiment_of_oneTimeExperiment E sampleKey valid
    hsampleKey hencrypt hvalid hpres n fun {σ'} encσ' => ?_
  exact Game.IndistinguishableWithin.indistinguishable PolyResource (hone encσ')
    (fun B hB => hsched encσ' B hB) hneg

/-! ### Plaintext-revealing nested cipher attack -/

/-- Plaintext-revealing cipher (`encrypt _ m := pure m`) over keys `K` and messages `M`. -/
def nestedEchoCipher (K M : Type) : Cipher K M M where
  encrypt _ m := pure m
  decrypt _ c := some c

private theorem eval_nestedEncrypt_echo {K M : Type} (n : ℕ) (k : Fin n → K) (m : M) :
    ProbComp.eval ((nestedEchoCipher K M).nested n |>.encrypt k m) = PMF.pure m := by
  induction n with
  | zero => simp [Cipher.nested, Cipher.nestedEncrypt, ProbComp.eval_pure]
  | succ n ih =>
    simp only [Cipher.nested, Cipher.nestedEncrypt, nestedEchoCipher, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.pure_bind] at ih ⊢
    exact ih (Fin.tail k)

/-- Distinguisher submitting distinct `(m₀, m₁)` with withheld index `⟨0, hn⟩` and checking whether
the returned ciphertext equals `m₁`. -/
def echoNestedDistinguisher {K M : Type} [DecidableEq M] {n : ℕ} (hn : 0 < n)
    (m₀ m₁ : M) : TwoStage Unit (NestedRequest M n) (NestedChallenge K M n) Bool Unit where
  choose _ := pure (⟨⟨m₀, m₁⟩, ⟨0, hn⟩⟩, ())
  guess _ ch := pure (decide (ch.ciphertext = m₁))

private theorem advantage_pure_false_pure_true :
    Game.advantage (PMF.pure false) (PMF.pure true) = 1 := by
  apply NNReal.eq
  rw [Game.coe_advantage]
  have h0 : Game.succProbability (PMF.pure false) = 0 := by
    simp only [Game.succProbability, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
      ENNReal.toNNReal_zero]
  have h1 : Game.succProbability (PMF.pure true) = 1 := by
    simp only [Game.succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one]
  rw [h0, h1]
  norm_num

/-- On `nestedEchoCipher`, `echoNestedDistinguisher` attains exact advantage `1` whenever `m₀ ≠ m₁`,
`valid m₀ m₁ = true`, and `(ProbComp.eval sampleKey).support.Nonempty` (guaranteed for any nonempty
`sampleKey`), refuting `Game.IndistinguishableWithin` below `1` over arbitrary `{Within}`. -/
theorem not_nestedEcho_indistinguishableWithin_lt
    {K M Resource : Type} [DecidableEq M]
    (sampleKey : ℕ → ProbComp K) (valid : ℕ → M → M → Bool) (n : ℕ) (hn : 0 < n)
    {Within : ℕ → Resource →
      (ℕ → TwoStage Unit (NestedRequest M n) (NestedChallenge K M n) Bool Unit) → Prop}
    {ε : ℕ → Resource → ℝ≥0} (sec : ℕ) (r : Resource) (m₀ m₁ : M)
    (hm : m₀ ≠ m₁) (hvalid : valid sec m₀ m₁ = true)
    (hw : Within sec r (fun _ => echoNestedDistinguisher hn m₀ m₁))
    (hε : ε sec r < 1) :
    ¬ Game.IndistinguishableWithin
      (fun (A : ℕ → TwoStage Unit (NestedRequest M n) (NestedChallenge K M n) Bool Unit) s =>
        ProbComp.eval ((nestedEchoCipher K M).nestedExperiment (sampleKey s) (valid s) n (A s)
          false))
      (fun A s =>
        ProbComp.eval ((nestedEchoCipher K M).nestedExperiment (sampleKey s) (valid s) n (A s)
          true))
      Within ε := by
  intro hsec
  have hside (b : Bool) :
      ProbComp.eval ((nestedEchoCipher K M).nestedExperiment (sampleKey sec) (valid sec) n
          (echoNestedDistinguisher hn m₀ m₁) b) =
        PMF.pure b := by
    simp only [Cipher.nestedExperiment, echoNestedDistinguisher, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.pure_bind, hvalid, ↓reduceIte, MessagePair.select]
    rw [← PMF.bind_const (ProbComp.eval (OracleComp.replicateFin n (sampleKey sec))) (PMF.pure b)]
    refine PMF.bind_congr_on_support _ _ _ fun ks _ => ?_
    rw [eval_nestedEncrypt_echo n ks (bif b then m₁ else m₀), PMF.pure_bind]
    cases b <;> simp only [Bool.cond_false, Bool.cond_true, decide_eq_false hm, decide_true]
  have hadv : Game.advantage
      (ProbComp.eval ((nestedEchoCipher K M).nestedExperiment (sampleKey sec) (valid sec) n
        (echoNestedDistinguisher hn m₀ m₁) false))
      (ProbComp.eval ((nestedEchoCipher K M).nestedExperiment (sampleKey sec) (valid sec) n
        (echoNestedDistinguisher hn m₀ m₁) true)) = 1 := by
    rw [hside false, hside true]
    exact advantage_pure_false_pure_true
  have hle := hsec sec r _ hw
  dsimp only at hle
  rw [hadv] at hle
  exact absurd hle (not_le_of_gt hε)

/-! ### Concrete `PreservesValid` separation (`tagSwitchCipher`) -/

/-- One-time admissibility predicate requiring both challenge messages to carry tag `false`. -/
def tagSwitchValid (p₀ p₁ : Bool × Bool) : Bool :=
  !p₀.1 && !p₁.1

/-- Counterexample cipher `Bool × Bool`: masks `p.2` with key `k` when `p.1 = false` and always sets
output tag `true`, whereas on tagged inputs `p.1 = true` it outputs `(true, p.2)` unchanged without
using `k`. Thus `oneTimeExperiment` under `tagSwitchValid` has exact `0` error for every adversary,
while `2`-layer nesting breaks `PreservesValid` and leaks the plaintext via `k 0`. -/
def tagSwitchCipher : Cipher Bool (Bool × Bool) (Bool × Bool) where
  encrypt k p := pure (true, if p.1 then p.2 else xor p.2 k)
  decrypt k c := if c.1 then some (false, xor c.2 k) else none

private def bool_xor_equiv (b : Bool) : Equiv.Perm Bool where
  toFun k := xor b k
  invFun k := xor b k
  left_inv k := by cases b <;> cases k <;> rfl
  right_inv k := by cases b <;> cases k <;> rfl

/-- In `oneTimeExperiment` under `tagSwitchValid`, `tagSwitchCipher` produces the exact same
output distribution for `false` and `true` against **every** two-stage adversary. -/
theorem eval_oneTimeExperiment_tagSwitchCipher_eq {σ : Type}
    (A : TwoStage Unit (MessagePair (Bool × Bool)) (Bool × Bool) Bool σ) (b : Bool) :
    ProbComp.eval (tagSwitchCipher.oneTimeExperiment (ProbComp.uniform Bool) tagSwitchValid A b) =
      (ProbComp.eval (A.choose ())).bind fun (pair, st) =>
        if tagSwitchValid pair.msg₀ pair.msg₁ then
          (PMF.uniformOfFintype Bool).bind fun u => A.guess st (true, u) |>.eval
        else
          PMF.pure false := by
  simp only [Cipher.oneTimeExperiment, eval_lrExperiment, ProbComp.eval_bind,
    ProbComp.eval_uniform]
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun ⟨pair, st⟩ => ?_)
  by_cases hv : tagSwitchValid pair.msg₀ pair.msg₁ = true
  · have htag : (pair.select b).1 = false := by
      simp only [tagSwitchValid, Bool.and_eq_true, Bool.not_eq_true'] at hv
      cases b
      · exact hv.1
      · exact hv.2
    simp only [hv, ↓reduceIte, tagSwitchCipher, ProbComp.eval_pure, PMF.pure_bind, htag,
      Bool.false_eq_true]
    conv_rhs => rw [← PMF.uniformOfFintype_map_equiv (bool_xor_equiv (pair.select b).2),
      PMF.bind_map]
    rfl
  · simp [hv, PMF.bind_const]

/-- `tagSwitchCipher` satisfies exact `0`-error one-time concrete indistinguishability over
arbitrary `{Within}`. -/
theorem tagSwitchCipher_oneTime_indistinguishableWithin {σ Resource : Type}
    {Within : ℕ → Resource →
      (ℕ → TwoStage Unit (MessagePair (Bool × Bool)) (Bool × Bool) Bool σ) → Prop} :
    Game.IndistinguishableWithin
      (fun A sec => ProbComp.eval
        (tagSwitchCipher.oneTimeExperiment (ProbComp.uniform Bool) tagSwitchValid (A sec) false))
      (fun A sec => ProbComp.eval
        (tagSwitchCipher.oneTimeExperiment (ProbComp.uniform Bool) tagSwitchValid (A sec) true))
      Within (fun _ _ => 0) := by
  intro sec r A _
  dsimp only
  rw [eval_oneTimeExperiment_tagSwitchCipher_eq (A sec) false,
    eval_oneTimeExperiment_tagSwitchCipher_eq (A sec) true, Game.advantage_self]

/-- Certified `2`-layer break against `tagSwitchCipher`: submits `((false, false), (false, true))`
withheld at index `1`, recovers `k 0` from `revealedKeys ⟨0, _⟩`, and unmasks the unencrypted
second layer's payload. -/
def tagSwitchBreakAdversary :
    TwoStage Unit (NestedRequest (Bool × Bool) 2) (NestedChallenge Bool (Bool × Bool) 2) Bool
      Unit where
  choose _ := pure (⟨⟨(false, false), (false, true)⟩, ⟨1, by decide⟩⟩, ())
  guess _ ch := pure (xor ch.ciphertext.2 ((ch.revealedKeys ⟨0, by decide⟩).getD false))

/-- `tagSwitchBreakAdversary` is uniform strict PPT (`TwoStage.IsPPT`). -/
theorem isPPT_tagSwitchBreakAdversary :
    TwoStage.IsPPT encUnit
      (encNestedRequest (encProd encBool encBool) 2)
      (encNestedChallenge encBool (encProd encBool encBool) 2)
      encBool encUnit (fun _ => tagSwitchBreakAdversary) where
  choose := by
    have hcomp : ComputableInPolyTime
        (fun _ : ℕ × Unit =>
          ((⟨⟨(false, false), (false, true)⟩, ⟨1, by decide⟩⟩ : NestedRequest (Bool × Bool) 2),
           ()))
        (encProd encUnary encUnit)
        (encProd (encNestedRequest (encProd encBool encBool) 2) encUnit) := by
      polytime
    exact hcomp.isPPTOn.congr fun ⟨_, _⟩ => rfl
  guess := by
    let EIn := encProd encUnary
      (encProd encUnit (encNestedChallenge encBool (encProd encBool encBool) 2))
    have hcomp : ComputableInPolyTime
        (fun x : ℕ × Unit × NestedChallenge Bool (Bool × Bool) 2 =>
          xor x.2.2.ciphertext.2 ((x.2.2.revealedKeys ⟨0, by decide⟩).getD false))
        EIn encBool := by
      dsimp only [EIn]
      have hct : ComputableInPolyTime
          (fun x : ℕ × Unit × NestedChallenge Bool (Bool × Bool) 2 => x.2.2.ciphertext.2)
          (encProd encUnary
            (encProd encUnit (encNestedChallenge encBool (encProd encBool encBool) 2)))
          encBool := by
        polytime
      have hk0 : ComputableInPolyTime
          (fun x : ℕ × Unit × NestedChallenge Bool (Bool × Bool) 2 =>
            x.2.2.revealedKeys ⟨0, by decide⟩)
          (encProd encUnary
            (encProd encUnit (encNestedChallenge encBool (encProd encBool encBool) 2)))
          (encSilentOption encBool) := by
        exact (ComputableInPolyTime.finFn_apply (encSilentOption encBool) ⟨0, by decide⟩).comp
          (by polytime)
      exact ComputableInPolyTime.bool_xor.comp
        (hct.prod ((ComputableInPolyTime.optionGetD encBool).comp
          (hk0.prod (ComputableInPolyTime.const false))))
    exact hcomp.isPPTOn.congr fun ⟨_, _, _⟩ => rfl

private theorem eval_nestedEncrypt_tagSwitch (ks : Fin 2 → Bool) (b : Bool) :
    ProbComp.eval ((tagSwitchCipher.nested 2).encrypt ks (false, b)) =
      PMF.pure (true, xor b (ks 0)) := by
  simp [Cipher.nested, Cipher.nestedEncrypt, tagSwitchCipher, ProbComp.eval_pure]

/-- In `tagSwitchCipher.nestedExperiment ... 2`, `tagSwitchBreakAdversary` achieves exact
advantage `1`. -/
theorem advantage_nestedExperiment_tagSwitchCipher_eq_one :
    Experiment.advantage
        (tagSwitchCipher.nestedExperiment (ProbComp.uniform Bool) tagSwitchValid 2
          tagSwitchBreakAdversary false)
        (tagSwitchCipher.nestedExperiment (ProbComp.uniform Bool) tagSwitchValid 2
          tagSwitchBreakAdversary true) =
      1 := by
  have hne : (⟨0, by decide⟩ : Fin 2) ≠ ⟨1, by decide⟩ := by decide
  have hside (b : Bool) :
      ProbComp.eval (tagSwitchCipher.nestedExperiment (ProbComp.uniform Bool) tagSwitchValid 2
          tagSwitchBreakAdversary b) =
        PMF.pure b := by
    simp only [Cipher.nestedExperiment, tagSwitchBreakAdversary, tagSwitchValid,
      MessagePair.select, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
      Bool.not_false, Bool.and_self, ↓reduceIte, revealKeys_of_ne hne, Option.getD_some]
    rw [← PMF.bind_const (ProbComp.eval (OracleComp.replicateFin 2 (ProbComp.uniform Bool)))
      (PMF.pure b)]
    refine PMF.bind_congr_on_support _ _ _ fun ks _ => ?_
    have hsel : (bif b then (false, true) else (false, false)) = (false, b) := by
      cases b <;> rfl
    rw [hsel, eval_nestedEncrypt_tagSwitch, PMF.pure_bind,
      show (⟨0, by decide⟩ : Fin 2) = 0 from rfl]
    cases b <;> cases ks 0 <;> rfl
  rw [Experiment.advantage, hside false, hside true]
  exact advantage_pure_false_pure_true

/-- `tagSwitchBreakAdversary` refutes every `2`-way nested `Game.IndistinguishableWithin` bound
`< 1` for `tagSwitchCipher` over arbitrary `{Within}` admitting it. -/
theorem not_tagSwitch_nested_indistinguishableWithin_lt {Resource : Type*}
    {Within : ℕ → Resource →
      (ℕ → TwoStage Unit (NestedRequest (Bool × Bool) 2)
        (NestedChallenge Bool (Bool × Bool) 2) Bool Unit) → Prop}
    {ε : ℕ → Resource → ℝ≥0} (sec : ℕ) (r : Resource)
    (hw : Within sec r (fun _ => tagSwitchBreakAdversary))
    (hε : ε sec r < 1) :
    ¬ Game.IndistinguishableWithin
      (fun (A : ℕ → TwoStage Unit (NestedRequest (Bool × Bool) 2)
          (NestedChallenge Bool (Bool × Bool) 2) Bool Unit) s =>
        ProbComp.eval (tagSwitchCipher.nestedExperiment (ProbComp.uniform Bool) tagSwitchValid 2
          (A s) false))
      (fun A s =>
        ProbComp.eval (tagSwitchCipher.nestedExperiment (ProbComp.uniform Bool) tagSwitchValid 2
          (A s) true))
      Within ε := by
  intro hsec
  have hadv := advantage_nestedExperiment_tagSwitchCipher_eq_one
  dsimp only [Experiment.advantage] at hadv
  have hle := hsec sec r _ hw
  dsimp only at hle
  rw [hadv] at hle
  exact absurd hle (not_le_of_gt hε)

end Cslib.Crypto
