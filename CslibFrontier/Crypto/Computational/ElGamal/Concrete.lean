/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ElGamal
public import CslibFrontier.Crypto.Computational.ElGamal.ProbComp
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Computability.Probabilistic.Time
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.OutputPrefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.ExtendTapes
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.TidyNormalForm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelFacts

/-!
# Concrete security for ElGamal encryption

This module instantiates the concrete `Game.IndistinguishableWithin` framework for ElGamal
public-key encryption (`CslibFrontier/Crypto/Computational/ElGamal.lean` and
`CslibFrontier/Crypto/Computational/ElGamal/ProbComp.lean`), giving explicit step-bounded concrete
`(t, ε)` reductions to concrete Decisional Diffie–Hellman (`PrimeOrderGroupFamily.DDHWithin`) and
recovering the asymptotic `Encryption.INDCPAOn` and `Encryption.INDCPA` theorems directly from the
concrete bounds.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.WithinDDHTime`: concrete multi-tape TM step bound for a
  `DDHDistinguisher` indexed by encoded `DDHInput` length.
* `Cslib.Crypto.PrimeOrderGroupFamily.WithinDDHTimeUpTo`: scalar concrete step budget up to an
  encoded input length threshold `maxLen n`.
* `Cslib.Crypto.PrimeOrderGroupFamily.DDHWithin`: concrete DDH assumption expressed via
  `Game.IndistinguishableWithin`.
* `Cslib.Crypto.Encryption.WithinElGamalTime` and
  `Cslib.Crypto.Encryption.WithinElGamalTimeUpTo`: concrete two-stage TM step bounds for an
  `Encryption.AdversaryOf`.
* `Cslib.Crypto.PrimeOrderGroupFamily.elGamalDDHTimeBound`,
  `Cslib.Crypto.PrimeOrderGroupFamily.elGamalDDHScalarBound`, and
  `Cslib.Crypto.PrimeOrderGroupFamily.elGamalGuessLenBound`: explicit polynomial TM overhead maps
  from ElGamal adversary step budgets to DDH distinguisher step budgets.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.DDHWithin.ddh`: concrete-to-asymptotic recovery of
  `PrimeOrderGroupFamily.DDH` when `ε` is negligible along every polynomial runtime profile.
* `Cslib.Crypto.PrimeOrderGroupFamily.withinDDHTime_elGamalMsgToDDHDistinguisherWith`: explicit TM
  step-count simulation for the ElGamal-to-DDH reduction `elGamalMsgToDDHDistinguisherWith`.
* `Cslib.Crypto.PrimeOrderGroupFamily.DDHWithin.indcpaWithin_elGamalMsgCPAGameWith` and
  `Cslib.Crypto.PrimeOrderGroupFamily.DDHWithin.indcpaWithin_elGamalMsgCPAGameOn`: ideal-sampling
  concrete `(t, ε)` security with advantage loss `2 * ε_ddh`.
* `Cslib.Crypto.PrimeOrderGroupFamily.DDHWithin.indcpaWithin_elGamalEncryptProb` and
  `Cslib.Crypto.PrimeOrderGroupFamily.DDHWithin.indcpaWithin_upTo_elGamalEncryptProb`: concrete
  `(t, ε)` security for the strict-PPT scheme `elGamalEncryptProb` with loss
  `2 * ε_ddh + 4 / 2 ^ n`.
* `Cslib.Crypto.PrimeOrderGroupFamily.DDHWithin.indcpaOn_elGamalEncryptProb` and
  `Cslib.Crypto.PrimeOrderGroupFamily.DDHWithin.indcpa_elGamalBitEncryptProb`:
  concrete-to-asymptotic recovery of `Encryption.INDCPAOn` and `Encryption.INDCPA` directly from
  the concrete theorems.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Attack Game 10.6 and Definition 10.8 (pp. 410–411), Section 11.5.2
  (pp. 448–451, Attack Game 11.3, Definition 11.5, Theorem 11.5), and Exercise 11.5(a) (p. 459).
-/

@[expose] public section

namespace Cslib.Crypto

open Cslib.Encoding Cslib.Probability Turing Turing.MultiTapeTM Turing.MultiTapePTM

namespace Encryption

/-- A concrete two-stage TM step bound on `adversary : Encryption.AdversaryOf Msg`: `T.1 m` bounds
`adversary.choose` on encoded `(n, pk)` inputs of length `m`, and `T.2 m` bounds `adversary.guess`
on `encGuessInput (n, st, ct)` inputs of length `m`. -/
def WithinElGamalTime {Msg : Type} (encMsg : Msg ↪ List Bool) (_n : ℕ)
    (T : (ℕ → ℕ) × (ℕ → ℕ)) (adversary : AdversaryOf Msg) : Prop :=
  ComputesInTimeOn (encProd encUnary Encoding.encBits) (encChoiceOut encMsg)
    (fun p => T.1 (encProd encUnary Encoding.encBits p).length)
    (fun p => adversary.choose p.1 p.2) ∧
  ComputesInTimeOn encGuessInput Encoding.encBool
    (fun x => T.2 (encGuessInput x).length)
    (fun (n, state, ciphertext) => adversary.guess n state ciphertext)

/-- Scalar `(n, t)` restriction of `WithinElGamalTime` bounding `adversary.choose` by `t` on
encoded `(n, pk)` inputs of length at most `pkLen n` and `adversary.guess` by `t` on
`encGuessInput` inputs of length at most `guessLen n t`. -/
def WithinElGamalTimeUpTo {Msg : Type} (encMsg : Msg ↪ List Bool)
    (pkLen : ℕ → ℕ) (guessLen : ℕ → ℕ → ℕ) (n t : ℕ) (adversary : AdversaryOf Msg) : Prop :=
  ∃ T : (ℕ → ℕ) × (ℕ → ℕ),
    (∀ m ≤ pkLen n, T.1 m ≤ t) ∧
    (∀ m ≤ guessLen n t, T.2 m ≤ t) ∧
    WithinElGamalTime encMsg n T adversary

end Encryption

namespace PrimeOrderGroupFamily

variable (F : PrimeOrderGroupFamily)

/-! ### Concrete DDH resource predicates -/

/-- A `F.DDHDistinguisher` runs within step budget `T : ℕ → ℕ` (a function of the encoded
`DDHInput` word length) when it is realized by a multi-tape probabilistic TM halting within
`T (F.encDDHInput x).length` steps on every `x : F.DDHInput`. -/
def WithinDDHTime (_n : ℕ) (T : ℕ → ℕ) (distinguisher : F.DDHDistinguisher) : Prop :=
  ComputesInTimeOn F.encDDHInput Encoding.encBool
    (fun x => T (F.encDDHInput x).length)
    (fun x => distinguisher x.secParam x.groupParameters
      x.leftPublic x.rightPublic x.candidateShared)

/-- Scalar concrete step budget for a `F.DDHDistinguisher`: on all encoded `DDHInput` words of
length at most `maxLen n`, its runtime profile `T` is bounded by `t`. -/
def WithinDDHTimeUpTo (maxLen : ℕ → ℕ) (n t : ℕ) (distinguisher : F.DDHDistinguisher) : Prop :=
  ∃ T : ℕ → ℕ, (∀ m ≤ maxLen n, T m ≤ t) ∧ F.WithinDDHTime n T distinguisher

/-- **Concrete DDH assumption** ([BonehShoup2023], Attack Game 10.6 and Definition 10.8,
pp. 410–411): every DDH distinguisher obeying `Within n r` has distinguishing advantage between
`ddhRealGame setup` and `ddhRandomGame setup` at most `ε n r`. -/
def DDHWithin {Resource : Type*} (setup : ℕ → PMF F.Desc)
    (Within : ℕ → Resource → F.DDHDistinguisher → Prop) (ε : ℕ → Resource → NNReal) : Prop :=
  Game.IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup) Within ε

/-- Concrete-to-asymptotic recovery: `DDHWithin` against `WithinDDHTime`, paired with negligibility
of `ε` along every polynomially bounded runtime profile `T`, implies asymptotic
`PrimeOrderGroupFamily.DDH` ([BonehShoup2023], Attack Game 10.6 and Definition 10.8,
pp. 410–411). -/
theorem DDHWithin.ddh {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    {ε : ℕ → (ℕ → ℕ) → NNReal} (hDDH : F.DDHWithin setup F.WithinDDHTime ε)
    (hneg : ∀ T : ℕ → ℕ, PolynomiallyBounded T → Negligible fun n => ε n T) :
    F.DDH setup := by
  intro distinguisher hD
  exact (hDDH.indistinguishable
    (fun T_fn => ∃ f : ℕ → ℕ, (∀ n, T_fn n = f) ∧ PolynomiallyBounded f)
    (fun dist hdist => by
      rw [DDHDistinguisher.IsPPT, isPPTOn_iff_exists_polyBounded_computesInTimeOn] at hdist
      obtain ⟨_, ⟨T, hTpoly, hTle⟩, hcomp⟩ := hdist
      exact ⟨fun _ => T, ⟨T, fun _ => rfl, hTpoly⟩, fun _ => hcomp.mono fun x => hTle x⟩)
    (fun _ ⟨f, hf, hfp⟩ => by simpa [hf] using hneg f hfp)) distinguisher hD

/-- Explicit polynomial TM overhead function mapping stage-1/stage-2 adversary step bounds
`(T.1, T.2)` to the resulting DDH distinguisher runtime bound in the encoded `DDHInput` length `m`,
parameterized by the fixed deterministic glue constants `(c, d)`. -/
def elGamalDDHTimeBound (c d : ℕ) (T : (ℕ → ℕ) × (ℕ → ℕ)) (m : ℕ) : ℕ :=
  let s1 := c * (m + 1) ^ d + Finset.sup (Finset.range (m + 1)) T.1
  s1 + c * (s1 + 1) ^ d + 2 * Finset.sup (Finset.range (c * (s1 + 1) ^ d + 1)) T.2

/-- Explicit scalar step budget mapping an ElGamal scalar budget `t` (up to `DDHInput` word length
`m`) to the resulting DDH scalar step budget with fixed deterministic glue constants `(c, d)`. -/
def elGamalDDHScalarBound (c d m t : ℕ) : ℕ :=
  let s1 := c * (m + 1) ^ d + t
  s1 + c * (s1 + 1) ^ d + 2 * t

/-- Stage-2 guess-input length bound in the scalar ElGamal predicate
`WithinElGamalTimeUpTo` at `DDHInput` word length bound `m` and step budget `t`. -/
def elGamalGuessLenBound (c d : ℕ) (maxLen : ℕ → ℕ) (n t : ℕ) : ℕ :=
  c * (c * (maxLen n + 1) ^ d + t + 1) ^ d

/-! ### Private multi-tape TM pair and timing helpers -/

section Helpers

private structure ElGamalDDHState (F : PrimeOrderGroupFamily) where
  secParam : ℕ
  groupParameters : F.Desc
  encodedPk : List Bool
  rightEncoded : List Bool
  sharedEncoded : List Bool

private enc_structure encElGamalDDHState (F : PrimeOrderGroupFamily) : ElGamalDDHState F where
  secParam : encUnary,
  groupParameters : F.encDesc,
  encodedPk : Encoding.encBits,
  rightEncoded : Encoding.encBits,
  sharedEncoded : Encoding.encBits

private lemma polynomiallyBounded_sup_range {f : ℕ → ℕ} (hf : PolynomiallyBounded f) :
    PolynomiallyBounded fun m => Finset.sup (Finset.range (m + 1)) f := by
  obtain ⟨d, hd⟩ := hf
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hd
  let C := Finset.sup (Finset.range (M + 1)) f
  refine ⟨d + 2, Filter.eventually_atTop.mpr ⟨C + 2, fun m hm => ?_⟩⟩
  have hsup : Finset.sup (Finset.range (m + 1)) f ≤ C + m ^ d := by
    refine Finset.sup_le fun k hk => ?_
    rw [Finset.mem_range, Nat.lt_succ_iff] at hk
    by_cases hkM : k ≤ M
    · exact le_trans (Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le hkM)))
        (Nat.le_add_right _ _)
    · have hkM' : M ≤ k := Nat.le_of_not_ge hkM
      exact le_trans (hM k hkM') (le_trans (Nat.pow_le_pow_left hk d) (Nat.le_add_left _ _))
  have hm2 : 2 ≤ m := le_trans (by omega) hm
  have hmd1 : 1 ≤ m ^ d := Nat.one_le_pow d m (by omega)
  have hC_le : C ≤ m ^ (d + 1) := by
    calc
      C ≤ m := by omega
      _ = m * 1 := by omega
      _ ≤ m * m ^ d := Nat.mul_le_mul_left m hmd1
      _ = m ^ (d + 1) := by ring
  have hpow_le : m ^ d ≤ m ^ (d + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ d)
  calc
    Finset.sup (Finset.range (m + 1)) f ≤ C + m ^ d := hsup
    _ ≤ m ^ (d + 1) + m ^ (d + 1) := Nat.add_le_add hC_le hpow_le
    _ = 2 * m ^ (d + 1) := by ring
    _ ≤ m * m ^ (d + 1) := Nat.mul_le_mul_right _ hm2
    _ = m ^ (d + 2) := by ring

private lemma polynomiallyBounded_elGamalDDHTimeBound {c d : ℕ} {T₁ T₂ : ℕ → ℕ}
    (hT₁ : PolynomiallyBounded T₁) (hT₂ : PolynomiallyBounded T₂) :
    PolynomiallyBounded (elGamalDDHTimeBound c d (T₁, T₂)) := by
  have hs1 : PolynomiallyBounded fun m =>
      c * (m + 1) ^ d + Finset.sup (Finset.range (m + 1)) T₁ :=
    ((PolynomiallyBounded.const c).mul
      ((PolynomiallyBounded.id.add (PolynomiallyBounded.const 1)).pow d)).add
      (polynomiallyBounded_sup_range hT₁)
  have hprep2 : PolynomiallyBounded fun m =>
      c * ((c * (m + 1) ^ d + Finset.sup (Finset.range (m + 1)) T₁) + 1) ^ d :=
    (PolynomiallyBounded.const c).mul ((hs1.add (PolynomiallyBounded.const 1)).pow d)
  have hs2 : PolynomiallyBounded fun m =>
      Finset.sup (Finset.range (c * ((c * (m + 1) ^ d +
        Finset.sup (Finset.range (m + 1)) T₁) + 1) ^ d + 1)) T₂ :=
    (polynomiallyBounded_sup_range hT₂).comp hprep2
  exact (hs1.add hprep2).add ((PolynomiallyBounded.const 2).mul hs2)

private lemma exists_poly_dom {f : ℕ → ℕ} (hf : PolynomiallyBounded f) :
    ∃ c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ ∀ m, f m ≤ c * (m + 1) ^ d := by
  obtain ⟨d, hd⟩ := hf
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hd
  let C := Finset.sup (Finset.range M) f + 1
  refine ⟨C, max d 1, Nat.le_add_left 1 _, le_max_right d 1, fun m => ?_⟩
  by_cases hm : m < M
  · have hmem : m ∈ Finset.range M := Finset.mem_range.mpr hm
    calc
      f m ≤ C := le_trans (Finset.le_sup hmem) (Nat.le_succ _)
      _ = C * 1 ^ max d 1 := by simp
      _ ≤ C * (m + 1) ^ max d 1 :=
        Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.le_add_left 1 m) _)
  · have hmM : M ≤ m := Nat.le_of_not_lt hm
    have hpow : m ^ d ≤ (m + 1) ^ max d 1 := by
      calc
        m ^ d ≤ (m + 1) ^ d := Nat.pow_le_pow_left (Nat.le_succ m) d
        _ ≤ (m + 1) ^ max d 1 := Nat.pow_le_pow_right (Nat.succ_pos m) (le_max_left d 1)
    exact le_trans (hM m hmM) (le_trans (le_mul_of_one_le_left (Nat.zero_le _)
      (Nat.le_add_left 1 _)) (Nat.mul_le_mul_left C hpow))

private lemma runClosedConfigFrom_extendTapes_halted {k k' : ℕ} {Symbol State : Type}
    (machine : MultiTapePTM k Symbol State) (e : Fin k ↪ Fin k') (fuel : ℕ) (inp : List Symbol)
    (hhalt : ∀ final ∈ (machine.runClosedConfigFrom fuel
      (MultiTapeMachine.initialConfig machine inp)).eval.support, final.tapes.state = none) :
    ∀ final ∈ ((machine.extendTapes e).runClosedConfigFrom fuel
      (MultiTapeMachine.initialConfig (machine.extendTapes e) inp)).eval.support,
      final.tapes.state = none := by
  intro final hmem
  have hcfg : MultiTapeMachine.initialConfig (machine.extendTapes e) inp =
      (MultiTapeMachine.initialConfig machine inp).embed e (fun _ _ => none) (fun _ => 0) :=
    MultiTapeMachine.initialConfig_extendTapes machine e inp
  have hrun := MultiTapeMachine.runConfigFrom_embed machine e
    (fun choices => choices <$> ProbComp.uniform Bool)
    (fun _ _ => rfl) Empty.elim
    (MultiTapeMachine.initialConfig machine inp) (fun _ _ => none) (fun _ => 0) fuel
  change final ∈ (ProbComp.eval (MultiTapeMachine.runConfigFrom
    (MultiTapeMachine.extendTapes machine e) (fun choices => choices <$> ProbComp.uniform Bool)
    Empty.elim fuel (MultiTapeMachine.initialConfig (machine.extendTapes e) inp))).support at hmem
  rw [hcfg, hrun] at hmem
  simp only [ProbComp.eval_map, PMF.mem_support_map_iff] at hmem
  obtain ⟨final₀, hfinal₀, rfl⟩ := hmem
  exact hhalt final₀ hfinal₀

private lemma computesInTimeOn_prepend_tidy {α κ β : Type} {input : α ↪ List Bool}
    {keepEnc : κ ↪ List Bool} {right : β ↪ List Bool} {keep : α → κ}
    {program : α → ProbComp β} {tk tp : α → ℕ}
    {k₁ : ℕ} {State₁ : Type} [Finite State₁] (tm : MultiTapeTM k₁ Bool State₁) {sk : α → ℕ}
    (htm : ∀ a,
      tm.ComputesTidilyInTimeAndSpace (input a) (delimit (keepEnc (keep a))) (tk a) (sk a))
    (hprog : ComputesInTimeOn input right tp program) :
    ComputesInTimeOn input (encProd keepEnc right) (fun a => tk a + tp a)
      (fun a => (fun b => (keep a, b)) <$> program a) := by
  obtain ⟨k₂, State₂, _, m₂, hm₂⟩ := hprog
  let e₁ : Fin k₁ ↪ Fin (max k₁ k₂) := Fin.castLEEmb (le_max_left k₁ k₂)
  let e₂ : Fin k₂ ↪ Fin (max k₁ k₂) := Fin.castLEEmb (le_max_right k₁ k₂)
  refine ⟨max k₁ k₂, State₁ ⊕ State₂, inferInstance,
    (MultiTapePTM.ofDeterministic (tm.extendTapes e₁)).seq (m₂.extendTapes e₂), fun a => ?_⟩
  obtain ⟨p, hhead, hlast, hpt, _⟩ := computesTidily_iff.mp ((htm a).extendTapes e₁)
  have hprep : MultiTapeTM.runFrom (tm := tm.extendTapes e₁) ((tm.extendTapes e₁).initCfg (input a))
      (tk a) = wordsCfg (input a) none (fun _ => []) (delimit (keepEnc (keep a))) := by
    have h1 : p.head = (tm.extendTapes e₁).initCfg (input a) :=
      hhead.trans (Cfg.init_eq_wordsCfg _ _).symm
    have h2 : MultiTapeTM.runFrom (tm := tm.extendTapes e₁) ((tm.extendTapes e₁).initCfg (input a))
        p.time = wordsCfg (input a) none (fun _ => []) (delimit (keepEnc (keep a))) :=
      h1 ▸ (runPath_apply_eq_runFrom p (.last _)).symm.trans hlast
    have hhalt : (MultiTapeTM.runFrom (tm := tm.extendTapes e₁)
        ((tm.extendTapes e₁).initCfg (input a)) p.time).state = none := by rw [h2]; rfl
    exact (MultiTapeTM.runFrom_eq_of_halt (tm.extendTapes e₁) _ hpt hhalt).trans h2
  have hsrc := runClosedConfigFrom_extendTapes_halted m₂ e₂ (tp a) (input a) (hm₂ a).2
  refine ⟨?_, seq_prependOutput_halted (tm.extendTapes e₁) (m₂.extendTapes e₂) (input a) _ (tk a)
    (tp a) hprep hsrc⟩
  rw [eval_seq_prependOutput (tm.extendTapes e₁) (m₂.extendTapes e₂) (input a) _ (tk a) (tp a)
    hprep hsrc, runClosed_extendTapes, ← (hm₂ a).1, ProbComp.eval_map, PMF.map_comp, PMF.map_comp]
  simp only [Function.comp_def, Encoding.encProd_apply]

private lemma computesInTimeOn_pair_poly {α κ β : Type} {input : α ↪ List Bool}
    {keepEnc : κ ↪ List Bool} {right : β ↪ List Bool} {keep : α → κ}
    (hkeep : ComputableInPolyTime keep input keepEnc) :
    ∃ tk : ℕ → ℕ, PolynomiallyBounded tk ∧
      ∀ {program : α → ProbComp β} {tp : α → ℕ},
        ComputesInTimeOn input right tp program →
        ComputesInTimeOn input (encProd keepEnc right) (fun a => tk (input a).length + tp a)
          (fun a => (fun b => (keep a, b)) <$> program a) := by
  have hdel : ComputableInPolyTime (fun a => delimit (keepEnc (keep a))) input Encoding.encBits :=
    ComputableInPolyTime.delimit.comp (ComputableInPolyTime.of_enc_eq hkeep fun _ => rfl)
  obtain ⟨t, s, ht, hs, hcomp⟩ := hdel.exists_bounds
  obtain ⟨c, k₁, State₁, hfin, tm, htidy⟩ :=
    ComputableInTimeAndSpace.exists_computableTidilyInTimeAndSpace hcomp
  refine ⟨fun m => 2 * t m + 3 * s m + c, ?_, fun hprog =>
    computesInTimeOn_prepend_tidy tm (fun a => htidy a) hprog⟩
  exact (((PolynomiallyBounded.const 2).mul ht).add ((PolynomiallyBounded.const 3).mul hs)).add
    (PolynomiallyBounded.const c)

private lemma computableInPolyTime_output_bound {α β : Type} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {f : α → β} (hf : ComputableInPolyTime f encIn encOut) :
    ∃ t s : ℕ → ℕ, PolynomiallyBounded t ∧ PolynomiallyBounded s ∧
      ComputableInTimeAndSpaceOfLength f encIn encOut t s ∧
      ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧ ∀ a, (encOut (f a)).length ≤ p (encIn a).length := by
  obtain ⟨t, s, ht, hs, hcomp⟩ := hf.exists_bounds
  obtain ⟨c, k, State, _, tm, htidy⟩ :=
    ComputableInTimeAndSpace.exists_computableTidilyInTimeAndSpace hcomp
  refine ⟨t, s, ht, hs, hcomp, fun m => 2 * t m + 3 * s m + c, ?_, fun a => ?_⟩
  · exact (((PolynomiallyBounded.const 2).mul ht).add ((PolynomiallyBounded.const 3).mul hs)).add
      (PolynomiallyBounded.const c)
  · exact (htidy a).length_output_le

private def ddhPkInput (x : F.DDHInput) : ℕ × List Bool :=
  (x.secParam, encProd F.encDesc Encoding.encBits
    (x.groupParameters, F.encode x.groupParameters x.leftPublic))

private lemma length_ddhPkInput_le (x : F.DDHInput) :
    (encProd encUnary Encoding.encBits (F.ddhPkInput x)).length ≤ (F.encDDHInput x).length := by
  have henc : ∀ w : List Bool, (Encoding.encBits w).length = w.length := fun _ => rfl
  rw [F.encDDHInput_apply]
  change (encProd encUnary Encoding.encBits (F.ddhPkInput x)).length ≤
    (encProd encUnary (encProd F.encDesc (encProd Encoding.encBits
      (encProd Encoding.encBits Encoding.encBits))) _).length
  simp only [ddhPkInput, length_encProd, henc]
  omega

private lemma computableInPolyTime_ddhPkInput :
    ComputableInPolyTime F.ddhPkInput F.encDDHInput (encProd encUnary Encoding.encBits) := by
  refine (by fun_prop : ComputableInPolyTime (fun x : F.DDHInput => x.secParam)
    F.encDDHInput encUnary).prod ?_
  refine .encoding_comp ((by fun_prop : ComputableInPolyTime
      (fun x : F.DDHInput => x.groupParameters) F.encDDHInput F.encDesc).prod ?_)
  fun_prop

private def ddhKeepState (x : F.DDHInput) : ElGamalDDHState F :=
  ⟨x.secParam, x.groupParameters,
    encProd F.encDesc Encoding.encBits (x.groupParameters, F.encode x.groupParameters x.leftPublic),
    F.encode x.groupParameters x.rightPublic,
    F.encode x.groupParameters x.candidateShared⟩

private lemma computableInPolyTime_ddhKeepState :
    ComputableInPolyTime F.ddhKeepState F.encDDHInput (F.encElGamalDDHState) := by
  refine (by fun_prop : ComputableInPolyTime
    (fun s : ElGamalDDHState F => s) F.encElGamalDDHState F.encElGamalDDHState).comp ?_
  have h1 : ComputableInPolyTime (fun x : F.DDHInput => x.secParam) F.encDDHInput encUnary := by
    fun_prop
  have h2 : ComputableInPolyTime (fun x : F.DDHInput => x.groupParameters)
      F.encDDHInput F.encDesc := by fun_prop
  have hpk : ComputableInPolyTime (fun x : F.DDHInput => (F.ddhPkInput x).2) F.encDDHInput
      Encoding.encBits :=
    .encoding_comp (h2.prod (by fun_prop))
  have h4 : ComputableInPolyTime (fun x : F.DDHInput => F.encode x.groupParameters x.rightPublic)
      F.encDDHInput Encoding.encBits := by fun_prop
  have h5 : ComputableInPolyTime
      (fun x : F.DDHInput => F.encode x.groupParameters x.candidateShared)
      F.encDDHInput Encoding.encBits := by fun_prop
  exact ComputableInPolyTime.of_enc_eq (h1.prod (h2.prod (hpk.prod (h4.prod h5)))) fun x => by
    rw [encElGamalDDHState_apply]
    rfl

private def stage2Guard {Msg : Type} (guard : ℕ → F.Desc → List Bool → Msg → Msg → Bool)
    (p : F.ElGamalDDHState × (Msg × Msg) × List Bool) : Bool :=
  guard p.1.secParam p.1.groupParameters p.1.encodedPk
    (Encryption.ChoiceOut.msg₀ p.2) (Encryption.ChoiceOut.msg₁ p.2)

private def stage2GuessInput {Msg : Type} (encodeMsg : F.Desc → Msg → List Bool) (bit : Bool)
    (p : F.ElGamalDDHState × (Msg × Msg) × List Bool) : ℕ × List Bool × List Bool :=
  let m := if bit then Encryption.ChoiceOut.msg₁ p.2 else Encryption.ChoiceOut.msg₀ p.2
  let ct := encProd Encoding.encBits Encoding.encBits
    (p.1.rightEncoded, F.add (p.1.groupParameters, p.1.sharedEncoded,
      encodeMsg p.1.groupParameters m))
  (p.1.secParam, Encryption.ChoiceOut.state p.2, ct)

private lemma computableInPolyTime_ddhField {Msg β : Type} (encMsg : Msg ↪ List Bool)
    (encβ : β ↪ List Bool) (f : ElGamalDDHState F → β)
    (hf : ComputableInPolyTime f F.encElGamalDDHState encβ) :
    ComputableInPolyTime (fun p : F.ElGamalDDHState × (Msg × Msg) × List Bool => f p.1)
      (encProd F.encElGamalDDHState (Encryption.encChoiceOut encMsg)) encβ :=
  hf.comp (ComputableInPolyTime.fst _ _)

private lemma computableInPolyTime_stage2Guard {Msg : Type} {encMsg : Msg ↪ List Bool}
    {guard : ℕ → F.Desc → List Bool → Msg → Msg → Bool}
    (hguard : ComputableInPolyTime (fun (n, d, pk, m₀, m₁) => guard n d pk m₀ m₁)
      (F.encElGamalMsgGuardInput encMsg) Encoding.encBool) :
    ComputableInPolyTime (F.stage2Guard guard)
      (encProd F.encElGamalDDHState (Encryption.encChoiceOut encMsg)) Encoding.encBool := by
  let inp := encProd F.encElGamalDDHState (Encryption.encChoiceOut encMsg)
  have hch : ComputableInPolyTime (fun p : F.ElGamalDDHState × (Msg × Msg) × List Bool => p.2)
      inp (Encryption.encChoiceOut encMsg) := ComputableInPolyTime.snd _ _
  have hm01 : ComputableInPolyTime
      (fun p : F.ElGamalDDHState × (Msg × Msg) × List Bool => p.2.1) inp (encProd encMsg encMsg) :=
    (ComputableInPolyTime.fst (encProd encMsg encMsg) Encoding.encBits).comp hch
  have hn := computableInPolyTime_ddhField F encMsg encUnary (fun s => s.secParam) (by fun_prop)
  have hd :=
    computableInPolyTime_ddhField F encMsg F.encDesc (fun s => s.groupParameters) (by fun_prop)
  have hpk :=
    computableInPolyTime_ddhField F encMsg Encoding.encBits (fun s => s.encodedPk) (by fun_prop)
  have hm0 : ComputableInPolyTime (fun p => Encryption.ChoiceOut.msg₀ p.2) inp encMsg :=
    (ComputableInPolyTime.fst encMsg encMsg).comp hm01
  have hm1 : ComputableInPolyTime (fun p => Encryption.ChoiceOut.msg₁ p.2) inp encMsg :=
    (ComputableInPolyTime.snd encMsg encMsg).comp hm01
  exact hguard.comp (hn.prod (hd.prod (hpk.prod (hm0.prod hm1))))

private lemma computableInPolyTime_stage2GuessInput {Msg : Type} {encMsg : Msg ↪ List Bool}
    {encodeMsg : F.Desc → Msg → List Bool}
    (hencMsg : ComputableInPolyTime (fun p => encodeMsg p.1 p.2)
      (encProd F.encDesc encMsg) Encoding.encBits) (bit : Bool) :
    ComputableInPolyTime (F.stage2GuessInput encodeMsg bit)
      (encProd F.encElGamalDDHState (Encryption.encChoiceOut encMsg)) Encryption.encGuessInput := by
  let inp := encProd F.encElGamalDDHState (Encryption.encChoiceOut encMsg)
  have hch : ComputableInPolyTime (fun p : F.ElGamalDDHState × (Msg × Msg) × List Bool => p.2)
      inp (Encryption.encChoiceOut encMsg) := ComputableInPolyTime.snd _ _
  have hm01 : ComputableInPolyTime
      (fun p : F.ElGamalDDHState × (Msg × Msg) × List Bool => p.2.1) inp (encProd encMsg encMsg) :=
    (ComputableInPolyTime.fst (encProd encMsg encMsg) Encoding.encBits).comp hch
  have hm : ComputableInPolyTime
      (fun p => if bit then Encryption.ChoiceOut.msg₁ p.2 else Encryption.ChoiceOut.msg₀ p.2)
      inp encMsg := by
    cases bit
    · exact (ComputableInPolyTime.fst encMsg encMsg).comp hm01
    · exact (ComputableInPolyTime.snd encMsg encMsg).comp hm01
  have hd :=
    computableInPolyTime_ddhField F encMsg F.encDesc (fun s => s.groupParameters) (by fun_prop)
  have hshared := computableInPolyTime_ddhField F encMsg Encoding.encBits
    (fun s => s.sharedEncoded) (by fun_prop)
  have hright :=
    computableInPolyTime_ddhField F encMsg Encoding.encBits (fun s => s.rightEncoded) (by fun_prop)
  have hn := computableInPolyTime_ddhField F encMsg encUnary (fun s => s.secParam) (by fun_prop)
  have hadd : ComputableInPolyTime
      (fun p => F.add (p.1.groupParameters, p.1.sharedEncoded,
        encodeMsg p.1.groupParameters
          (if bit then Encryption.ChoiceOut.msg₁ p.2 else Encryption.ChoiceOut.msg₀ p.2)))
      inp Encoding.encBits :=
    F.computableInPolyTime_add.comp (hd.prod (hshared.prod (hencMsg.comp (hd.prod hm))))
  have hct : ComputableInPolyTime
      (fun p => encProd Encoding.encBits Encoding.encBits
        (p.1.rightEncoded, F.add (p.1.groupParameters, p.1.sharedEncoded,
          encodeMsg p.1.groupParameters
            (if bit then Encryption.ChoiceOut.msg₁ p.2 else Encryption.ChoiceOut.msg₀ p.2))))
      inp Encoding.encBits :=
    .encoding_comp (hright.prod hadd)
  exact hn.prod (((ComputableInPolyTime.snd (encProd encMsg encMsg) Encoding.encBits).comp hch).prod
    hct)

private lemma eval_and_cond_eq (ok : Bool) (prog : ProbComp Bool) :
    PMF.map (fun b => ok && b) prog.eval = (if ok then prog else pure false).eval := by
  cases ok
  · exact PMF.map_const prog.eval false
  · exact PMF.map_id prog.eval

private lemma elGamal_reduction_stage1_bounds {Msg : Type} {encMsg : Msg ↪ List Bool} :
    ∃ t₁ : ℕ → ℕ, PolynomiallyBounded t₁ ∧
      ∀ {adversary : Encryption.AdversaryOf Msg} {T₁ : ℕ → ℕ},
        ComputesInTimeOn (encProd encUnary Encoding.encBits) (Encryption.encChoiceOut encMsg)
          (fun p => T₁ (encProd encUnary Encoding.encBits p).length)
          (fun p => adversary.choose p.1 p.2) →
        ComputesInTimeOn F.encDDHInput
          (encProd F.encElGamalDDHState (Encryption.encChoiceOut encMsg))
          (fun x => t₁ (F.encDDHInput x).length + Finset.sup
            (Finset.range ((F.encDDHInput x).length + 1)) T₁)
          (fun x => (fun choice => (F.ddhKeepState x, choice)) <$>
            adversary.choose x.secParam (F.ddhPkInput x).2) := by
  obtain ⟨t_pk, _, ht_pk, _, hpk⟩ := F.computableInPolyTime_ddhPkInput.exists_bounds
  obtain ⟨t_k, ht_k, hpair⟩ := computesInTimeOn_pair_poly F.computableInPolyTime_ddhKeepState
  refine ⟨fun m => t_k m + (2 * t_pk m + 4), ?_, ?_⟩
  · exact ht_k.add (((PolynomiallyBounded.const 2).mul ht_pk).add (PolynomiallyBounded.const 4))
  · intro adversary T₁ hchoose
    have hpre := (hchoose.preprocess hpk).mono fun x => by
      have hlen : (encProd encUnary Encoding.encBits (F.ddhPkInput x)).length <
          (F.encDDHInput x).length + 1 := Nat.lt_succ_of_le (F.length_ddhPkInput_le x)
      exact Nat.add_le_add_right
        (Nat.add_le_add_left (Finset.le_sup (Finset.mem_range.mpr hlen)) _) 4
    exact (hpair hpre).mono fun x => by
      dsimp only
      omega

private lemma elGamal_reduction_stage2_bounds {Msg : Type} {encMsg : Msg ↪ List Bool}
    {guard : ℕ → F.Desc → List Bool → Msg → Msg → Bool}
    (hguard : ComputableInPolyTime (fun (n, d, pk, m₀, m₁) => guard n d pk m₀ m₁)
      (F.encElGamalMsgGuardInput encMsg) Encoding.encBool)
    {encodeMsg : F.Desc → Msg → List Bool}
    (hencMsg : ComputableInPolyTime (fun p => encodeMsg p.1 p.2)
      (encProd F.encDesc encMsg) Encoding.encBits)
    (bit : Bool) :
    ∃ t₂ len₂ : ℕ → ℕ, PolynomiallyBounded t₂ ∧ PolynomiallyBounded len₂ ∧
      ∀ {adversary : Encryption.AdversaryOf Msg} {T₂ : ℕ → ℕ},
        ComputesInTimeOn Encryption.encGuessInput Encoding.encBool
          (fun x => T₂ (Encryption.encGuessInput x).length)
          (fun (n, st, ct) => adversary.guess n st ct) →
        ComputesInTimeOn (encProd F.encElGamalDDHState (Encryption.encChoiceOut encMsg))
          Encoding.encBool
          (fun p => t₂ (encProd F.encElGamalDDHState (Encryption.encChoiceOut encMsg) p).length +
            2 * Finset.sup (Finset.range (len₂ (encProd F.encElGamalDDHState
              (Encryption.encChoiceOut encMsg) p).length + 1)) T₂)
          (fun p =>
            if F.stage2Guard guard p then
              let gi := F.stage2GuessInput encodeMsg bit p
              adversary.guess gi.1 gi.2.1 gi.2.2
            else pure false) := by
  let inp := encProd F.encElGamalDDHState (Encryption.encChoiceOut encMsg)
  obtain ⟨t_gi, _, ht_gi, _, hcomp_gi, len_gi, hlen_gi_poly, hlen_gi⟩ :=
    computableInPolyTime_output_bound (F.computableInPolyTime_stage2GuessInput hencMsg bit)
  obtain ⟨t_k, ht_k, hpair⟩ :=
    computesInTimeOn_pair_poly (F.computableInPolyTime_stage2Guard hguard)
  obtain ⟨t_and, _, _, _, hand⟩ := ComputableInPolyTime.bool_and.exists_bounds
  let B := Finset.sup Finset.univ fun p : Bool × Bool =>
    t_and (encProd Encoding.encBool Encoding.encBool p).length
  refine ⟨fun m => 2 * (t_k m + (2 * t_gi m + 4)) + B + 4, len_gi, ?_, hlen_gi_poly, ?_⟩
  · exact (((PolynomiallyBounded.const 2).mul (ht_k.add (((PolynomiallyBounded.const 2).mul
      ht_gi).add (PolynomiallyBounded.const 4)))).add (PolynomiallyBounded.const B)).add
      (PolynomiallyBounded.const 4)
  · intro adversary T₂ hguess
    have hpre := (hguess.preprocess hcomp_gi).mono fun p => by
      have hlen : (Encryption.encGuessInput (F.stage2GuessInput encodeMsg bit p)).length <
          len_gi (inp p).length + 1 := Nat.lt_succ_of_le (hlen_gi p)
      exact Nat.add_le_add_right
        (Nat.add_le_add_left (Finset.le_sup (Finset.mem_range.mpr hlen)) _) 4
    have hmapped := (hpair hpre).map (f := fun b : Bool × Bool => b.1 && b.2) hand
      (tf' := fun _ => B) fun _ b _ =>
        Finset.le_sup (f := fun p : Bool × Bool =>
          t_and (encProd Encoding.encBool Encoding.encBool p).length) (Finset.mem_univ b)
    have hcongr : ComputesInTimeOn inp Encoding.encBool
        (fun p => 2 * (t_k (inp p).length + (2 * t_gi (inp p).length +
          Finset.sup (Finset.range (len_gi (inp p).length + 1)) T₂ + 4)) + B + 4)
        (fun p => if F.stage2Guard guard p then
          let gi := F.stage2GuessInput encodeMsg bit p
          adversary.guess gi.1 gi.2.1 gi.2.2
        else pure false) :=
      hmapped.congr fun p => by
        simp only [ProbComp.eval_map, PMF.map_comp, Function.comp_def]
        exact eval_and_cond_eq (F.stage2Guard guard p)
          (adversary.guess (F.stage2GuessInput encodeMsg bit p).1
            (F.stage2GuessInput encodeMsg bit p).2.1
            (F.stage2GuessInput encodeMsg bit p).2.2)
    exact hcongr.mono fun p => by
      dsimp only [inp, B]
      omega

private lemma stage2_bind_bound_le {t₁ t₂ len₂ T₁ T₂ : ℕ → ℕ}
    {c₁ d₁ c₂ d₂ c_l d_l c d m lenp : ℕ}
    (hdom₁ : ∀ k, t₁ k ≤ c₁ * (k + 1) ^ d₁)
    (hdom₂ : ∀ k, t₂ k ≤ c₂ * (k + 1) ^ d₂)
    (hdom_l : ∀ k, len₂ k ≤ c_l * (k + 1) ^ d_l)
    (hc1 : c₁ ≤ c) (hc2 : c_l ≤ c) (hd1 : d₁ ≤ d) (hd2 : d_l ≤ d)
    (hlenp : lenp ≤ t₁ m + Finset.sup (Finset.range (m + 1)) T₁) :
    let s1 := c * (m + 1) ^ d + Finset.sup (Finset.range (m + 1)) T₁
    t₂ lenp + 2 * Finset.sup (Finset.range (len₂ lenp + 1)) T₂ ≤
      c₂ * (s1 + 1) ^ d₂ + 2 * Finset.sup (Finset.range (c * (s1 + 1) ^ d + 1)) T₂ := by
  intro s1
  have hmul₁ : c₁ * (m + 1) ^ d₁ ≤ c * (m + 1) ^ d :=
    Nat.mul_le_mul hc1 (Nat.pow_le_pow_right (Nat.succ_pos m) hd1)
  have hlen : lenp ≤ s1 := le_trans hlenp (Nat.add_le_add_right (le_trans (hdom₁ m) hmul₁) _)
  have ht2 : t₂ lenp ≤ c₂ * (s1 + 1) ^ d₂ :=
    le_trans (hdom₂ lenp) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hlen) _))
  have hlen2 : len₂ lenp ≤ c * (s1 + 1) ^ d :=
    le_trans (hdom_l lenp) (le_trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.succ_le_succ hlen) _))
      (Nat.mul_le_mul hc2 (Nat.pow_le_pow_right (Nat.succ_pos s1) hd2)))
  exact Nat.add_le_add ht2 (Nat.mul_le_mul_left 2
    (Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ hlen2))))

private lemma elGamal_combine_stages_bit {Msg : Type} {encMsg : Msg ↪ List Bool}
    {guard : ℕ → F.Desc → List Bool → Msg → Msg → Bool}
    (hguard : ComputableInPolyTime (fun (n, d, pk, m₀, m₁) => guard n d pk m₀ m₁)
      (F.encElGamalMsgGuardInput encMsg) Encoding.encBool)
    {encodeMsg : F.Desc → Msg → List Bool}
    (hencMsg : ComputableInPolyTime (fun p => encodeMsg p.1 p.2)
      (encProd F.encDesc encMsg) Encoding.encBits)
    (bit : Bool) :
    ∃ c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ ∀ {adversary : Encryption.AdversaryOf Msg} {T : (ℕ → ℕ) × (ℕ → ℕ)},
      Encryption.WithinElGamalTime encMsg 0 T adversary →
      F.WithinDDHTime 0 (elGamalDDHTimeBound c d T)
        (F.elGamalMsgToDDHDistinguisherWith guard encodeMsg adversary bit) := by
  obtain ⟨t₁, ht₁, hstage1⟩ := F.elGamal_reduction_stage1_bounds (encMsg := encMsg)
  obtain ⟨t₂, len₂, ht₂, hlen₂, hstage2⟩ := F.elGamal_reduction_stage2_bounds hguard hencMsg bit
  obtain ⟨c₁, d₁, _, _, hdom₁⟩ := exists_poly_dom ht₁
  obtain ⟨c₂, d₂, _, _, hdom₂⟩ := exists_poly_dom ht₂
  obtain ⟨c_l, d_l, _, _, hdom_l⟩ := exists_poly_dom hlen₂
  let c := max (c₁ + 1) (c₂ + c_l + 6)
  let d := max d₁ (max d₂ d_l) + 1
  refine ⟨c, d, Nat.le_trans (by omega) (le_max_left _ _), by omega, fun {adversary T} hA => ?_⟩
  have h1 := hstage1 hA.1
  have h2 := hstage2 hA.2
  have hbind := h1.bind h2 (t₂' := fun x =>
    let s1 := c * ((F.encDDHInput x).length + 1) ^ d +
      Finset.sup (Finset.range ((F.encDDHInput x).length + 1)) T.1
    c₂ * (s1 + 1) ^ d₂ + 2 * Finset.sup (Finset.range (c * (s1 + 1) ^ d + 1)) T.2) fun x p hp =>
      stage2_bind_bound_le hdom₁ hdom₂ hdom_l (le_trans (by omega) (le_max_left _ _))
        (le_trans (by omega) (le_max_right _ _)) (le_trans (le_max_left _ _) (Nat.le_succ _))
        (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (Nat.le_succ _))
        (h1.length_le x hp)
  refine (hbind.congr fun x => ?_).mono fun x => ?_
  · simp [elGamalMsgToDDHDistinguisherWith, ddhPkInput, ddhKeepState, stage2Guard,
      stage2GuessInput, Encryption.ChoiceOut.msg₀, Encryption.ChoiceOut.msg₁,
      Encryption.ChoiceOut.state]
  · simp only [elGamalDDHTimeBound]
    set m := (F.encDDHInput x).length
    set s1 := c * (m + 1) ^ d + Finset.sup (Finset.range (m + 1)) T.1
    have hmul1 : t₁ m ≤ c * (m + 1) ^ d :=
      le_trans (hdom₁ m) (Nat.mul_le_mul (le_trans (by omega) (le_max_left _ _))
        (Nat.pow_le_pow_right (Nat.succ_pos m) (le_trans (le_max_left _ _) (Nat.le_succ _))))
    have hpow2 : (s1 + 1) ^ d₂ ≤ (s1 + 1) ^ d :=
      Nat.pow_le_pow_right (Nat.succ_pos s1)
        (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (Nat.le_succ _))
    have hlin : s1 + 1 ≤ (s1 + 1) ^ d :=
      le_trans (by simp) (Nat.pow_le_pow_right (Nat.succ_pos s1) (by omega : 1 ≤ d))
    have hc₂ : c₂ + 6 ≤ c := le_trans (by omega) (le_max_right _ _)
    have h2s : 2 * (t₁ m + Finset.sup (Finset.range (m + 1)) T.1) + 4 ≤
        s1 + 4 * (s1 + 1) ^ d := by
      have hs1_def : s1 = c * (m + 1) ^ d + Finset.sup (Finset.range (m + 1)) T.1 := rfl
      omega
    have hc2_mul : c₂ * (s1 + 1) ^ d₂ ≤ c₂ * (s1 + 1) ^ d := Nat.mul_le_mul_left c₂ hpow2
    have hcomb : (4 + c₂) * (s1 + 1) ^ d ≤ c * (s1 + 1) ^ d :=
      Nat.mul_le_mul_right ((s1 + 1) ^ d) (by omega)
    linarith

private lemma elGamalDDHTimeBound_mono {c₁ d₁ c₂ d₂ : ℕ} (hc : c₁ ≤ c₂) (hd : d₁ ≤ d₂)
    (T : (ℕ → ℕ) × (ℕ → ℕ)) (m : ℕ) :
    elGamalDDHTimeBound c₁ d₁ T m ≤ elGamalDDHTimeBound c₂ d₂ T m := by
  simp only [elGamalDDHTimeBound]
  have hs1 : c₁ * (m + 1) ^ d₁ + Finset.sup (Finset.range (m + 1)) T.1 ≤
      c₂ * (m + 1) ^ d₂ + Finset.sup (Finset.range (m + 1)) T.1 :=
    Nat.add_le_add_right
      (Nat.mul_le_mul hc (Nat.pow_le_pow_right (Nat.succ_pos m) hd)) _
  have hprep : c₁ * (c₁ * (m + 1) ^ d₁ + Finset.sup (Finset.range (m + 1)) T.1 + 1) ^ d₁ ≤
      c₂ * (c₂ * (m + 1) ^ d₂ + Finset.sup (Finset.range (m + 1)) T.1 + 1) ^ d₂ :=
    Nat.mul_le_mul hc (le_trans (Nat.pow_le_pow_left (Nat.succ_le_succ hs1) d₁)
      (Nat.pow_le_pow_right (Nat.succ_pos _) hd))
  exact Nat.add_le_add (Nat.add_le_add hs1 hprep)
    (Nat.mul_le_mul_left 2 (Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ hprep))))

end Helpers

/-! ### Explicit TM step-count simulation and concrete reductions -/

/-- Explicit TM step-count reduction bound: there exist fixed deterministic glue constants
`(c, d)` such that for any two-stage step profile `(T.1, T.2)` witnessing `WithinElGamalTime`, the
ElGamal-to-DDH reduction `elGamalMsgToDDHDistinguisherWith` runs in time
`elGamalDDHTimeBound c d T` for both challenge bits `false` and `true`. -/
theorem withinDDHTime_elGamalMsgToDDHDistinguisherWith {Msg : Type} {encMsg : Msg ↪ List Bool}
    {guard : ℕ → F.Desc → List Bool → Msg → Msg → Bool}
    (hguard : ComputableInPolyTime (fun (n, d, pk, m₀, m₁) => guard n d pk m₀ m₁)
      (F.encElGamalMsgGuardInput encMsg) Encoding.encBool)
    {encodeMsg : F.Desc → Msg → List Bool}
    (hencMsg : ComputableInPolyTime (fun p => encodeMsg p.1 p.2)
      (encProd F.encDesc encMsg) Encoding.encBits) :
    ∃ c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ ∀ (adversary : Encryption.AdversaryOf Msg)
      (T : (ℕ → ℕ) × (ℕ → ℕ)) (bit : Bool),
      Encryption.WithinElGamalTime encMsg 0 T adversary →
      F.WithinDDHTime 0 (elGamalDDHTimeBound c d T)
        (F.elGamalMsgToDDHDistinguisherWith guard encodeMsg adversary bit) := by
  obtain ⟨cf, df, hcf, hdf, hf⟩ := F.elGamal_combine_stages_bit hguard hencMsg false
  obtain ⟨ct, dt, _, _, ht⟩ := F.elGamal_combine_stages_bit hguard hencMsg true
  refine ⟨max cf ct, max df dt, le_trans hcf (le_max_left _ _), le_trans hdf (le_max_left _ _),
    fun adversary T bit hA => ?_⟩
  cases bit
  · exact (hf hA).mono fun x =>
      elGamalDDHTimeBound_mono (le_max_left _ _) (le_max_left _ _) T _
  · exact (ht hA).mono fun x =>
      elGamalDDHTimeBound_mono (le_max_right _ _) (le_max_right _ _) T _

/-- Ideal-sampling step toward `DDHWithin.indcpaWithin_elGamalEncryptProb`: under concrete
`DDHWithin setup F.WithinDDHTime ε`, `elGamalMsgCPAGameWith` satisfies
`Game.IndistinguishableWithin` against `Encryption.WithinElGamalTime` with concrete loss
`2 * ε n (elGamalDDHTimeBound c d T)`. -/
theorem DDHWithin.indcpaWithin_elGamalMsgCPAGameWith {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} {ε : ℕ → (ℕ → ℕ) → NNReal}
    (hDDH : F.DDHWithin setup F.WithinDDHTime ε)
    {Msg : Type} {encMsg : Msg ↪ List Bool}
    {guard : ℕ → F.Desc → List Bool → Msg → Msg → Bool}
    (hguard : ComputableInPolyTime (fun (n, d, pk, m₀, m₁) => guard n d pk m₀ m₁)
      (F.encElGamalMsgGuardInput encMsg) Encoding.encBool)
    {encodeMsg : F.Desc → Msg → List Bool}
    (hencMsg : ComputableInPolyTime (fun p => encodeMsg p.1 p.2)
      (encProd F.encDesc encMsg) Encoding.encBits)
    (hsound : ∀ n, ∀ d ∈ (setup n).support, ∀ (u : List Bool) (m₀ m₁ : Msg),
      guard n d (encProd F.encDesc Encoding.encBits (d, u)) m₀ m₁ = true →
        (∃ x₀, encodeMsg d m₀ = F.encode d x₀) ∧ (∃ x₁, encodeMsg d m₁ = F.encode d x₁)) :
    ∃ c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      Game.IndistinguishableWithin
        (fun adversary n => F.elGamalMsgCPAGameWith guard encodeMsg setup adversary false n)
        (fun adversary n => F.elGamalMsgCPAGameWith guard encodeMsg setup adversary true n)
        (Encryption.WithinElGamalTime encMsg)
        fun n T => 2 * ε n (elGamalDDHTimeBound c d T) := by
  obtain ⟨c, d, hc, hd, htime⟩ := F.withinDDHTime_elGamalMsgToDDHDistinguisherWith hguard hencMsg
  refine ⟨c, d, hc, hd, fun n T adversary hA => ?_⟩
  have hDDH' : ∀ bit : Bool,
      Game.advantage
        (F.ddhRealGame setup (F.elGamalMsgToDDHDistinguisherWith guard encodeMsg adversary bit) n)
        (F.ddhRandomGame setup
          (F.elGamalMsgToDDHDistinguisherWith guard encodeMsg adversary bit) n) ≤
        ε n (elGamalDDHTimeBound c d T) :=
    fun bit => hDDH n (elGamalDDHTimeBound c d T) _ (htime adversary T bit hA)
  have hadv := F.advantage_elGamalMsgCPAGameWith_le_ideal guard encodeMsg setup adversary n
    (hsound n)
  calc
    Game.advantage (F.elGamalMsgCPAGameWith guard encodeMsg setup adversary false n)
        (F.elGamalMsgCPAGameWith guard encodeMsg setup adversary true n)
      ≤ Game.advantage (F.ddhRealGame setup
            (F.elGamalMsgToDDHDistinguisherWith guard encodeMsg adversary false) n)
          (F.ddhRandomGame setup
            (F.elGamalMsgToDDHDistinguisherWith guard encodeMsg adversary false) n) +
        Game.advantage (F.ddhRealGame setup
            (F.elGamalMsgToDDHDistinguisherWith guard encodeMsg adversary true) n)
          (F.ddhRandomGame setup
            (F.elGamalMsgToDDHDistinguisherWith guard encodeMsg adversary true) n) := hadv
    _ ≤ ε n (elGamalDDHTimeBound c d T) + ε n (elGamalDDHTimeBound c d T) :=
        add_le_add (hDDH' false) (hDDH' true)
    _ = 2 * ε n (elGamalDDHTimeBound c d T) := (two_mul _).symm

private lemma computableInPolyTime_guard_of_valid {Msg : Type} {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    (hvalid : ComputableInPolyTime (fun (n, pk, m₀, m₁) => valid n pk m₀ m₁)
      (Encryption.encChallengePairInput encMsg) Encoding.encBool) :
    ComputableInPolyTime (fun (n, _d, pk, m₀, m₁) => valid n pk m₀ m₁)
      (F.encElGamalMsgGuardInput encMsg) Encoding.encBool := by
  let p_in := F.encElGamalMsgGuardInput encMsg
  have h1 : ComputableInPolyTime (fun p : ℕ × F.Desc × List Bool × Msg × Msg => p.1)
      p_in encUnary := ComputableInPolyTime.fst _ _
  have hrest1 := ComputableInPolyTime.snd encUnary
    (encProd F.encDesc (encProd Encoding.encBits (encProd encMsg encMsg)))
  have hrest2 := (ComputableInPolyTime.snd F.encDesc
    (encProd Encoding.encBits (encProd encMsg encMsg))).comp hrest1
  have h2 : ComputableInPolyTime (fun (n, _d, pk, _m₀, _m₁) => pk) p_in Encoding.encBits :=
    .of_enc_eq ((ComputableInPolyTime.fst Encoding.encBits (encProd encMsg encMsg)).comp hrest2)
      fun _ => rfl
  have h34 : ComputableInPolyTime (fun (n, _d, _pk, m₀, m₁) => (m₀, m₁)) p_in
      (encProd encMsg encMsg) :=
    .of_enc_eq ((ComputableInPolyTime.snd Encoding.encBits (encProd encMsg encMsg)).comp hrest2)
      fun _ => rfl
  exact .of_enc_eq (hvalid.comp (h1.prod (h2.prod h34))) fun _ => rfl

/-- Ideal-sampling step toward `DDHWithin.indcpaWithin_elGamalEncryptProb`: under concrete
`DDHWithin setup F.WithinDDHTime ε`, `elGamalMsgCPAGameOn` satisfies `Game.IndistinguishableWithin`
against `Encryption.WithinElGamalTime` with concrete loss `2 * ε n (elGamalDDHTimeBound c d T)`. -/
theorem DDHWithin.indcpaWithin_elGamalMsgCPAGameOn {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} {ε : ℕ → (ℕ → ℕ) → NNReal}
    (hDDH : F.DDHWithin setup F.WithinDDHTime ε)
    {Msg : Type} {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    (hvalid : ComputableInPolyTime (fun (n, pk, m₀, m₁) => valid n pk m₀ m₁)
      (Encryption.encChallengePairInput encMsg) Encoding.encBool)
    {encodeMsg : F.Desc → Msg → List Bool}
    (hencMsg : ComputableInPolyTime (fun p => encodeMsg p.1 p.2)
      (encProd F.encDesc encMsg) Encoding.encBits)
    (hsound : F.AdmitsGroupElements encodeMsg valid) :
    ∃ c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      Game.IndistinguishableWithin
        (fun adversary n => F.elGamalMsgCPAGameOn valid encodeMsg setup adversary false n)
        (fun adversary n => F.elGamalMsgCPAGameOn valid encodeMsg setup adversary true n)
        (Encryption.WithinElGamalTime encMsg)
        fun n T => 2 * ε n (elGamalDDHTimeBound c d T) :=
  DDHWithin.indcpaWithin_elGamalMsgCPAGameWith hDDH
    (F.computableInPolyTime_guard_of_valid hvalid) hencMsg
    (fun n d _ u m₀ m₁ h => hsound n d u m₀ m₁ h)

private lemma gameOn_advantage_bound_of_msgCPAGameOn {F : PrimeOrderGroupFamily}
    {Msg : Type} {valid : ℕ → List Bool → Msg → Msg → Bool} {encodeMsg : F.Desc → Msg → List Bool}
    {d : ℕ → F.Desc} {adversary : Encryption.AdversaryOf Msg} {n : ℕ} :
    Game.advantage
      (Encryption.gameOn valid (F.elGamalKeyGenProb d)
        (F.elGamalEncryptProb encodeMsg d) adversary false n).eval
      (Encryption.gameOn valid (F.elGamalKeyGenProb d)
        (F.elGamalEncryptProb encodeMsg d) adversary true n).eval ≤
      Game.advantage
        (F.elGamalMsgCPAGameOn valid encodeMsg (fun n => PMF.pure (d n)) adversary false n)
        (F.elGamalMsgCPAGameOn valid encodeMsg (fun n => PMF.pure (d n)) adversary true n) +
        4 / 2 ^ n := by
  have h1 := F.advantage_gameOn_elGamalMsgCPAGameOn_le valid encodeMsg d adversary false n
  have h2 := F.advantage_gameOn_elGamalMsgCPAGameOn_le valid encodeMsg d adversary true n
  have hsym : ∀ g₁ g₂ : Game, Game.advantage g₁ g₂ = Game.advantage g₂ g₁ := fun g₁ g₂ => by
    simp only [Game.advantage, nndist_comm]
  let gF := (Encryption.gameOn valid (F.elGamalKeyGenProb d)
    (F.elGamalEncryptProb encodeMsg d) adversary false n).eval
  let gT := (Encryption.gameOn valid (F.elGamalKeyGenProb d)
    (F.elGamalEncryptProb encodeMsg d) adversary true n).eval
  let mF := F.elGamalMsgCPAGameOn valid encodeMsg (fun n => PMF.pure (d n)) adversary false n
  let mT := F.elGamalMsgCPAGameOn valid encodeMsg (fun n => PMF.pure (d n)) adversary true n
  calc
    Game.advantage gF gT
      ≤ Game.advantage gF mF + Game.advantage mF gT := Game.advantage_triangle gF mF gT
    _ ≤ Game.advantage gF mF + (Game.advantage mF mT + Game.advantage mT gT) :=
        add_le_add le_rfl (Game.advantage_triangle mF mT gT)
    _ = (Game.advantage gF mF + Game.advantage gT mT) + Game.advantage mF mT := by
        rw [hsym mT gT]; ring
    _ ≤ (2 / 2 ^ n + 2 / 2 ^ n) + Game.advantage mF mT :=
        add_le_add (add_le_add h1 h2) le_rfl
    _ = Game.advantage mF mT + 4 / 2 ^ n := by ring

/-- **Concrete IND-CPA security for ElGamal encryption** ([BonehShoup2023], Section 11.5.2,
pp. 448–451, Theorem 11.5, and Exercise 11.5(a), p. 459): under concrete
`DDHWithin (fun n => PMF.pure (d n)) F.WithinDDHTime ε`, the strict-PPT encryption scheme
`(F.elGamalKeyGenProb d, F.elGamalEncryptProb encodeMsg d)` achieves concrete distinguishing bound
`2 * ε n (elGamalDDHTimeBound c d_exp T) + 4 / 2 ^ n` against every adversary running in two-stage
TM step profile `T`. -/
theorem DDHWithin.indcpaWithin_elGamalEncryptProb {F : PrimeOrderGroupFamily}
    {d : ℕ → F.Desc} {ε : ℕ → (ℕ → ℕ) → NNReal}
    (hDDH : F.DDHWithin (fun n => PMF.pure (d n)) F.WithinDDHTime ε)
    {Msg : Type} {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    (hvalid : ComputableInPolyTime (fun (n, pk, m₀, m₁) => valid n pk m₀ m₁)
      (Encryption.encChallengePairInput encMsg) Encoding.encBool)
    {encodeMsg : F.Desc → Msg → List Bool}
    (hsound : F.AdmitsGroupElements encodeMsg valid)
    (hencMsg : ComputableInPolyTime (fun p => encodeMsg p.1 p.2)
      (encProd F.encDesc encMsg) Encoding.encBits) :
    ∃ c d_exp : ℕ, 1 ≤ c ∧ 1 ≤ d_exp ∧
      Game.IndistinguishableWithin
        (fun adversary n =>
          (Encryption.gameOn valid (F.elGamalKeyGenProb d)
            (F.elGamalEncryptProb encodeMsg d) adversary false n).eval)
        (fun adversary n =>
          (Encryption.gameOn valid (F.elGamalKeyGenProb d)
            (F.elGamalEncryptProb encodeMsg d) adversary true n).eval)
        (Encryption.WithinElGamalTime encMsg)
        fun n T => 2 * ε n (elGamalDDHTimeBound c d_exp T) + 4 / 2 ^ n := by
  obtain ⟨c, d_exp, hc, hd, hideal⟩ :=
    DDHWithin.indcpaWithin_elGamalMsgCPAGameOn hDDH hvalid hencMsg hsound
  refine ⟨c, d_exp, hc, hd, fun n T adversary hA => ?_⟩
  exact le_trans gameOn_advantage_bound_of_msgCPAGameOn
    (add_le_add (hideal n T adversary hA) le_rfl)

/-- **Scalar `(t, ε)` IND-CPA security for ElGamal encryption** ([BonehShoup2023], Section 11.5.2,
pp. 448–451, Theorem 11.5, and Exercise 11.5(a), p. 459): under scalar concrete
`DDHWithin (fun n => PMF.pure (d n)) (F.WithinDDHTimeUpTo maxLen) ε`, every adversary running in
scalar step budget `t` up to `(maxLen n, elGamalGuessLenBound c d_exp maxLen n t)` has IND-CPA
advantage at most `2 * ε n (elGamalDDHScalarBound c d_exp (maxLen n) t) + 4 / 2 ^ n`. -/
theorem DDHWithin.indcpaWithin_upTo_elGamalEncryptProb {F : PrimeOrderGroupFamily}
    {d : ℕ → F.Desc} {maxLen : ℕ → ℕ} {ε : ℕ → ℕ → NNReal}
    (hDDH : F.DDHWithin (fun n => PMF.pure (d n)) (F.WithinDDHTimeUpTo maxLen) ε)
    {Msg : Type} {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    (hvalid : ComputableInPolyTime (fun (n, pk, m₀, m₁) => valid n pk m₀ m₁)
      (Encryption.encChallengePairInput encMsg) Encoding.encBool)
    {encodeMsg : F.Desc → Msg → List Bool}
    (hsound : F.AdmitsGroupElements encodeMsg valid)
    (hencMsg : ComputableInPolyTime (fun p => encodeMsg p.1 p.2)
      (encProd F.encDesc encMsg) Encoding.encBits) :
    ∃ c d_exp : ℕ, 1 ≤ c ∧ 1 ≤ d_exp ∧
      Game.IndistinguishableWithin
        (fun adversary n =>
          (Encryption.gameOn valid (F.elGamalKeyGenProb d)
            (F.elGamalEncryptProb encodeMsg d) adversary false n).eval)
        (fun adversary n =>
          (Encryption.gameOn valid (F.elGamalKeyGenProb d)
            (F.elGamalEncryptProb encodeMsg d) adversary true n).eval)
        (Encryption.WithinElGamalTimeUpTo encMsg maxLen (elGamalGuessLenBound c d_exp maxLen))
        fun n t => 2 * ε n (elGamalDDHScalarBound c d_exp (maxLen n) t) + 4 / 2 ^ n := by
  obtain ⟨c, d_exp, hc, hd, htime⟩ := F.withinDDHTime_elGamalMsgToDDHDistinguisherWith
    (guard := fun n _ pk m₀ m₁ => valid n pk m₀ m₁)
    (F.computableInPolyTime_guard_of_valid hvalid) hencMsg
  refine ⟨c, d_exp, hc, hd, fun n t adversary ⟨T, hT1, hT2, hA⟩ => ?_⟩
  have hbound : ∀ m ≤ maxLen n,
      elGamalDDHTimeBound c d_exp T m ≤ elGamalDDHScalarBound c d_exp (maxLen n) t := fun m hm => by
    have hsup1 : Finset.sup (Finset.range (m + 1)) T.1 ≤ t :=
      Finset.sup_le fun k hk => hT1 k (le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hm)
    have hpre1 : c * (m + 1) ^ d_exp + Finset.sup (Finset.range (m + 1)) T.1 ≤
        c * (maxLen n + 1) ^ d_exp + t :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hm) _)) hsup1
    have hpre2 : c * (c * (m + 1) ^ d_exp + Finset.sup (Finset.range (m + 1)) T.1 + 1) ^ d_exp ≤
        elGamalGuessLenBound c d_exp maxLen n t :=
      Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.succ_le_succ hpre1) _)
    have hsup2 : 2 * Finset.sup (Finset.range (c * (c * (m + 1) ^ d_exp +
        Finset.sup (Finset.range (m + 1)) T.1 + 1) ^ d_exp + 1)) T.2 ≤ 2 * t :=
      Nat.mul_le_mul_left 2 (Finset.sup_le fun k hk =>
        hT2 k (le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hpre2))
    exact Nat.add_le_add (Nat.add_le_add hpre1 hpre2) hsup2
  have hddh_adv : ∀ bit : Bool,
      Game.advantage
        (F.ddhRealGame (fun n => PMF.pure (d n))
          (F.elGamalMsgToDDHDistinguisher valid encodeMsg adversary bit) n)
        (F.ddhRandomGame (fun n => PMF.pure (d n))
          (F.elGamalMsgToDDHDistinguisher valid encodeMsg adversary bit) n) ≤
        ε n (elGamalDDHScalarBound c d_exp (maxLen n) t) := fun bit =>
    hDDH n (elGamalDDHScalarBound c d_exp (maxLen n) t) _
      ⟨elGamalDDHTimeBound c d_exp T, hbound, htime adversary T bit hA⟩
  have hid := F.advantage_elGamalMsgCPAGameOn_le_ideal valid encodeMsg
    (fun n => PMF.pure (d n)) adversary n hsound
  have hddh_sum : Game.advantage
      (F.elGamalMsgCPAGameOn valid encodeMsg (fun n => PMF.pure (d n)) adversary false n)
      (F.elGamalMsgCPAGameOn valid encodeMsg (fun n => PMF.pure (d n)) adversary true n) ≤
      2 * ε n (elGamalDDHScalarBound c d_exp (maxLen n) t) := by
    calc
      Game.advantage
          (F.elGamalMsgCPAGameOn valid encodeMsg (fun n => PMF.pure (d n)) adversary false n)
          (F.elGamalMsgCPAGameOn valid encodeMsg (fun n => PMF.pure (d n)) adversary true n)
        ≤ Game.advantage (F.ddhRealGame (fun n => PMF.pure (d n))
              (F.elGamalMsgToDDHDistinguisher valid encodeMsg adversary false) n)
            (F.ddhRandomGame (fun n => PMF.pure (d n))
              (F.elGamalMsgToDDHDistinguisher valid encodeMsg adversary false) n) +
          Game.advantage (F.ddhRealGame (fun n => PMF.pure (d n))
              (F.elGamalMsgToDDHDistinguisher valid encodeMsg adversary true) n)
            (F.ddhRandomGame (fun n => PMF.pure (d n))
              (F.elGamalMsgToDDHDistinguisher valid encodeMsg adversary true) n) := hid
      _ ≤ ε n (elGamalDDHScalarBound c d_exp (maxLen n) t) +
          ε n (elGamalDDHScalarBound c d_exp (maxLen n) t) :=
          add_le_add (hddh_adv false) (hddh_adv true)
      _ = 2 * ε n (elGamalDDHScalarBound c d_exp (maxLen n) t) := (two_mul _).symm
  exact le_trans gameOn_advantage_bound_of_msgCPAGameOn (add_le_add hddh_sum le_rfl)

/-- Concrete-to-asymptotic recovery for typed-message ElGamal encryption
([BonehShoup2023], Section 11.5.2, pp. 448–451, Theorem 11.5, and Exercise 11.5(a), p. 459):
`DDHWithin` against `WithinDDHTime` with negligibility along polynomial runtime profiles implies
asymptotic `Encryption.INDCPAOn` for `(F.elGamalKeyGenProb d, F.elGamalEncryptProb encodeMsg d)`. -/
theorem DDHWithin.indcpaOn_elGamalEncryptProb {F : PrimeOrderGroupFamily}
    {d : ℕ → F.Desc} {ε : ℕ → (ℕ → ℕ) → NNReal}
    (hDDH : F.DDHWithin (fun n => PMF.pure (d n)) F.WithinDDHTime ε)
    (hneg : ∀ T : ℕ → ℕ, PolynomiallyBounded T → Negligible fun n => ε n T)
    {Msg : Type} {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    (hvalid : ComputableInPolyTime (fun (n, pk, m₀, m₁) => valid n pk m₀ m₁)
      (Encryption.encChallengePairInput encMsg) Encoding.encBool)
    {encodeMsg : F.Desc → Msg → List Bool}
    (hsound : F.AdmitsGroupElements encodeMsg valid)
    (hencMsg : ComputableInPolyTime (fun p => encodeMsg p.1 p.2)
      (encProd F.encDesc encMsg) Encoding.encBits) :
    Encryption.INDCPAOn valid encMsg
      (F.elGamalKeyGenProb d) (F.elGamalEncryptProb encodeMsg d) := by
  obtain ⟨c, d_exp, _, _, hconc⟩ :=
    DDHWithin.indcpaWithin_elGamalEncryptProb hDDH hvalid hsound hencMsg
  refine hconc.indistinguishable
    (fun T => ∃ f : (ℕ → ℕ) × (ℕ → ℕ),
      (∀ n, T n = f) ∧ PolynomiallyBounded f.1 ∧ PolynomiallyBounded f.2) ?_ ?_
  · intro adversary hA
    obtain ⟨t₁, ⟨T₁, hT₁, hle₁⟩, hc₁⟩ :=
      isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hA.choose.on
    obtain ⟨t₂, ⟨T₂, hT₂, hle₂⟩, hc₂⟩ :=
      isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hA.guess
    refine ⟨fun _ => (T₁, T₂), ⟨(T₁, T₂), fun _ => rfl, hT₁, hT₂⟩,
      fun _ => ⟨hc₁.mono fun p => hle₁ p, hc₂.mono fun x => hle₂ x⟩⟩
  · intro T ⟨f, hT, hf₁, hf₂⟩
    have hε : Negligible fun n => 2 * ε n (elGamalDDHTimeBound c d_exp f) :=
      (hneg _ (polynomiallyBounded_elGamalDDHTimeBound hf₁ hf₂)).const_mul 2
    have h4 : Negligible fun n => (4 : NNReal) / 2 ^ n := negligible_const_div_two_pow 4
    have hsum :
        (fun n => 2 * ε n (elGamalDDHTimeBound c d_exp (T n)) + 4 / 2 ^ n) =
          (fun n => 2 * ε n (elGamalDDHTimeBound c d_exp f)) + fun n => 4 / 2 ^ n :=
      funext fun n => by simp [hT]
    rw [hsum]
    exact hε.add h4

/-- Concrete-to-asymptotic recovery for bit ElGamal encryption
([BonehShoup2023], Section 11.5.2, pp. 448–451, Theorem 11.5, and Exercise 11.5(a), p. 459):
`DDHWithin` against `WithinDDHTime` with negligibility along polynomial runtime profiles implies
asymptotic `Encryption.INDCPA` for `(F.elGamalKeyGenProb d, F.elGamalEncryptProb F.encodeBit d)`. -/
theorem DDHWithin.indcpa_elGamalBitEncryptProb {F : PrimeOrderGroupFamily}
    {d : ℕ → F.Desc} {ε : ℕ → (ℕ → ℕ) → NNReal}
    (hDDH : F.DDHWithin (fun n => PMF.pure (d n)) F.WithinDDHTime ε)
    (hneg : ∀ T : ℕ → ℕ, PolynomiallyBounded T → Negligible fun n => ε n T) :
    Encryption.INDCPA (F.elGamalKeyGenProb d) (F.elGamalEncryptProb F.encodeBit d) := by
  have hind := DDHWithin.indcpaOn_elGamalEncryptProb hDDH hneg
    (valid := fun _ _ _ _ => true) (ComputableInPolyTime.const true)
    F.admitsGroupElements_encodeBit F.computableInPolyTime_encodeBit
  intro adversary hA
  exact hind adversary hA

end PrimeOrderGroupFamily

end Cslib.Crypto
