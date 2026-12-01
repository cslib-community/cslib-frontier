/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

import CslibFrontier.Crypto.Primitives.Garbling.AdaptiveAsymptotic
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Tactic.PolyTime

/-!
# Tests for asymptotic coarse-grained adaptive privacy (`Prv1`)

This module exercises `CslibFrontier.Crypto.Primitives.Garbling.AdaptiveAsymptotic`:

* Positive universal adaptive security (`identityScheme.Prv1SimSecureUniversal` and
  `identityScheme.Prv1SimSecure`, plus the implied selective `PrvSimSecureUniversal`);
* Non-vacuity via an insecure scheme (`leakyScheme`, which outputs the input in plaintext and fails
  `Scheme.Prv1SimSecure` and `Scheme.Prv1SimSecureUniversal`);
* A selective-vs-adaptive separation witness (`adaptiveSepScheme`): a valid, well-typed garbling
  scheme that releases a `k`-bit random pad `r` as `F` and sets `En(r, x) = [x == r]`. It is
  selectively `PrvSimSecureUniversal` (against all adversaries with advantage `≤ 2⁻ᵏ`) yet fails
  adaptive `Prv1SimSecure` (an adaptive adversary sees `r` first, flips a uniform bit `c`, and
  queries `c :: r.drop 1`, distinguishing the real world with advantage `≥ 1 / 2`).
-/

namespace CslibFrontierTests.Crypto.GarblingAdaptiveAsymptotic

open Cslib Cslib.Crypto Cslib.Crypto.Garbling Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ## Positive witness: `identityScheme` satisfies `Prv1SimSecureUniversal` -/

/-- A trivial scheme on bit strings of length `n`: `ev` is the identity, `Gb` returns empty `F`
and `e` with `n`-bit decoding info, and `En` returns `x`. -/
def identityScheme : Scheme ℕ :=
  ⟨id, id, id, fun _ x => x, fun _ _ _ _ => 0, fun _ n _ => ⟨[], [], List.replicate n false⟩,
    fun _ x => x, fun _ x => x, fun d y => if y.length = d.length then some y else none⟩

private theorem eq_of_mem_support_identityScheme {k n : ℕ} {g : Scheme.Garbled}
    (hg : g ∈ (ProbComp.eval (identityScheme.garble k n)).support) :
    g = ⟨[], [], List.replicate n false⟩ := by
  obtain ⟨-, -, rfl⟩ := identityScheme.mem_support_eval_garble_iff.mp hg
  rfl

/-- Stateful `Prv1` simulator for `identityScheme`: stage 1 produces `(⟨[], 0^n⟩, ())`, and stage 2
returns the target output `y` directly. -/
def identityPrv1Sim : ℕ → Prv1Simulator ℕ Unit := fun _ =>
  { garble := fun φ => pure (⟨[], List.replicate φ false⟩, ())
    input := fun _ y => pure y }

theorem isPPT_identityPrv1Sim : Prv1Simulator.IsPPT encUnary encUnit identityPrv1Sim where
  garble := by
    have h : ComputableInPolyTime (fun p : ℕ × ℕ =>
        ((⟨[], List.replicate p.snd false⟩ : GarbledFn), ()))
        (encPair encUnary encUnary) (encPair encGarbledFn encUnit) := by
      polytime
    exact h.isPPTOn.congr fun ⟨_, _⟩ => rfl
  input := by
    have h : ComputableInPolyTime (fun p : ℕ × Unit × List Bool => p.snd.snd)
        (encPair encUnary (encPair encUnit encBits)) encBits := by
      polytime
    exact h.isPPTOn.congr fun ⟨_, _, _⟩ => rfl

/-- `identityScheme` satisfies universal adaptive `prv1` simulation security. -/
theorem prv1SimSecureUniversal_identityScheme :
    identityScheme.Prv1SimSecureUniversal (SideInfo.circ identityScheme) encUnary encUnary := by
  refine ⟨Unit, encUnit, identityPrv1Sim, isPPT_identityPrv1Sim, fun σ τ encσ encτ A _ => ?_⟩
  refine negligible_of_eventually_le negligible_zero (Filter.Eventually.of_forall fun k => ?_)
  have heq : ProbComp.eval (prv1Experiment identityScheme (SideInfo.circ identityScheme) k
      (identityPrv1Sim k) (A k) false) =
      ProbComp.eval (prv1Experiment identityScheme (SideInfo.circ identityScheme) k
        (identityPrv1Sim k) (A k) true) := by
    simp only [prv1Experiment, identityPrv1Sim, SideInfo.circ, identityScheme, id_eq,
      Scheme.garble, Scheme.coins, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind,
      ProbComp.eval_pure, BitString.eval_sampleList, BitString.uniformList_zero, PMF.pure_bind]
    rfl
  simp only [prv1Advantage, Experiment.advantage, heq, Game.advantage_self, le_rfl]

theorem prv1SimSecure_identityScheme :
    identityScheme.Prv1SimSecure (SideInfo.circ identityScheme) encUnary encUnary :=
  prv1SimSecureUniversal_identityScheme.prv1SimSecure

theorem prvSimSecureUniversal_identityScheme_via_prv1 :
    identityScheme.PrvSimSecureUniversal (SideInfo.circ identityScheme) encUnary encUnary :=
  prv1SimSecureUniversal_identityScheme.prvSimSecureUniversal

/-! ## Negative non-vacuity witness: `leakyScheme` fails `Prv1SimSecure` -/

/-- A scheme on `n`-bit inputs returning empty outputs with plaintext encoding `En(e, x) = x`. -/
def leakyScheme : Scheme ℕ where
  inLen := id
  outLen _ := 0
  size := id
  ev _ _ := []
  coinLen _ _ _ _ := 0
  gb _ _ _ := ⟨[], [], []⟩
  encode _ x := x
  evalGarbled _ _ := []
  decode _ _ := some []

/-- Selective `prv.sim` adversary against `leakyScheme`: queries function `1` on a uniform bit `b`
and compares `b` against the first bit of the garbled input `X`. -/
noncomputable def bitGuesser : ℕ → PrvSimAdversary ℕ (List Bool) := fun _ =>
  { choose := fun _ => do
      let w ← BitString.sampleList 1
      return (⟨1, w⟩, w)
    guess := fun w V => pure ((V.getD ⟨[], [], []⟩).input.getD 0 false == w.getD 0 false) }

theorem isPPT_bitGuesser :
    TwoStage.IsPPT encUnit (encQuery ℕ encUnary) (encOption encPrvView) encBool encBits
      bitGuesser where
  choose := by
    have h : ComputableInPolyTime
        (fun p : (ℕ × Unit) × List Bool => ((⟨1, p.snd⟩ : Query ℕ), p.snd))
        (encPair (encPair encUnary encUnit) encBits) (encPair (encQuery ℕ encUnary) encBits) := by
      polytime
    refine (IsPPTOn.of_seeded (count := fun _ : ℕ × Unit => 1) (.const 1) h).congr fun x => ?_
    simp only [bitGuesser, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure]
    exact (PMF.bind_pure_comp _ _).symm
  guess := by
    have hX : ComputableInPolyTime (fun p : ℕ × List Bool × Option PrvView =>
        (p.snd.snd.getD ⟨[], [], []⟩).input.getD 0 false)
        (encPair encUnary (encPair encBits (encOption encPrvView))) encBool := by
      fun_prop
    have hw : ComputableInPolyTime
        (fun p : ℕ × List Bool × Option PrvView => p.snd.fst.getD 0 false)
        (encPair encUnary (encPair encBits (encOption encPrvView))) encBool := by
      fun_prop
    exact ((ComputableInPolyTime.of_finite fun q : Bool × Bool => q.fst == q.snd).comp
      (hX.prod hw)).isPPTOn.congr fun ⟨_, _, _⟩ => rfl

private theorem prvSimAdvantage_bitGuesser (S : PrvSimulator ℕ) (k : ℕ) :
    (prvSimAdvantage leakyScheme (SideInfo.circ leakyScheme) k S (bitGuesser k) : ℝ) = 1 / 2 := by
  have hsample : ProbComp.eval (BitString.sampleList 1) =
      (PMF.uniformOfFintype Bool).bind fun b => PMF.pure [b] := by
    rw [BitString.eval_sampleList, BitString.uniformList_succ, BitString.uniformList_zero]
    simp only [PMF.pure_map]
  have hreal : ProbComp.eval
      (prvSimExperiment leakyScheme (SideInfo.circ leakyScheme) k S (bitGuesser k) true) =
        PMF.pure true := by
    simp only [prvSimExperiment, bitGuesser, bind_pure_comp, List.getD_eq_getElem?_getD,
      leakyScheme, id_eq, ↓reduceIte, Scheme.prvView, Scheme.garble, Functor.map_map,
      Option.getD_some, Option.getD_none, List.length_nil, lt_self_iff_false, not_false_eq_true,
      getElem?_neg, Bool.false_beq, bind_map_left, BEq.rfl, ProbComp.eval_bind, hsample,
      PMF.bind_bind, PMF.pure_bind, List.length_cons, zero_add, ProbComp.eval_map,
      BitString.eval_sampleList, PMF.bind_const]
    exact PMF.map_const _ _
  have hsim : ProbComp.eval
      (prvSimExperiment leakyScheme (SideInfo.circ leakyScheme) k S (bitGuesser k) false) =
        (PMF.uniformOfFintype Bool).bind fun b =>
          ((ProbComp.eval (S [] 1)).map fun V => V.input.getD 0 false).map (· == b) := by
    simp [prvSimExperiment, bitGuesser, leakyScheme, hsample, PMF.map_comp, Function.comp_def,
      SideInfo.circ]
  rw [prvSimAdvantage, Experiment.advantage, hreal, hsim, Game.advantage_comm,
    Game.coe_advantage_pure_true_left]
  have h := Game.succProbability_uniform_bool_beq
    (fun _ => (ProbComp.eval (S [] 1)).map fun V => V.input.getD 0 false)
  rw [Game.coe_succProbability] at h
  rw [h]
  ring

/-- `leakyScheme` is not `Prv1SimSecure` (and hence not `Prv1SimSecureUniversal`). -/
theorem not_prv1SimSecure_leakyScheme :
    ¬ leakyScheme.Prv1SimSecure (SideInfo.circ leakyScheme) encUnary encUnary := by
  intro h
  obtain ⟨S, -, hneg⟩ := h.prvSimSecure (List Bool) encBits bitGuesser isPPT_bitGuesser
  refine not_negligible_of_eventually_ge (c := 1 / 2) (by norm_num) (Filter.Eventually.of_forall
    fun k => ?_) hneg
  rw [← NNReal.coe_le_coe, prvSimAdvantage_bitGuesser]
  norm_num

theorem not_prv1SimSecureUniversal_leakyScheme :
    ¬ leakyScheme.Prv1SimSecureUniversal (SideInfo.circ leakyScheme) encUnary encUnary :=
  fun h => not_prv1SimSecure_leakyScheme h.prv1SimSecure

/-! ## Selective-vs-adaptive separation witness (`PrvSimSecureUniversal ∧ ¬ Prv1SimSecure`) -/

/-- A valid, well-typed garbling scheme separating selective and adaptive privacy:
* `ev n x = [false]` computes the constant one-bit zero function on `n`-bit inputs;
* `Gb(1^k, n)` samples a `k`-bit random pad `r ← {0,1}ᵏ` and sets `F = r`, `e = r`, `d = [false]`;
* `En(r, x) = [x == r]` leaks a bit recording whether `x = r`.

Selectively (`PrvSim`), `x` is fixed before `r` is sampled, so `Pr[x = r] ≤ 2⁻ᵏ`. Adaptively
(`Prv1`), the adversary observes `F = r` first and can query `c :: r.drop 1` for a random bit `c`.
-/
def adaptiveSepScheme : Scheme ℕ where
  inLen := id
  outLen _ := 1
  size := id
  ev _ _ := [false]
  coinLen k _ _ _ := k
  gb _ _ r := ⟨r, r, [false]⟩
  encode e x := [x == e]
  evalGarbled _ _ := [false]
  decode d y := if y.length = d.length then some y else none

private theorem eq_of_mem_support_adaptiveSepScheme {k n : ℕ} {g : Scheme.Garbled}
    (hg : g ∈ (ProbComp.eval (adaptiveSepScheme.garble k n)).support) :
    ∃ r : List Bool, r.length = k ∧ g = ⟨r, r, [false]⟩ := by
  obtain ⟨r, hr, rfl⟩ := adaptiveSepScheme.mem_support_eval_garble_iff.mp hg
  exact ⟨r, hr, rfl⟩

theorem adaptiveSepScheme_isValid : adaptiveSepScheme.IsValid where
  length k _ f₁ f₂ hsame g₁ hg₁ g₂ hg₂ := by
    obtain ⟨r₁, hr₁, rfl⟩ := eq_of_mem_support_adaptiveSepScheme hg₁
    obtain ⟨r₂, hr₂, rfl⟩ := eq_of_mem_support_adaptiveSepScheme hg₂
    exact ⟨by simp [hr₁, hr₂], by simp [hr₁, hr₂], rfl⟩
  nonDegenerate k _ f₁ f₂ _ coins _ := ⟨rfl, rfl⟩
  correct k n _ x hx g hg := by
    obtain ⟨r, -, rfl⟩ := eq_of_mem_support_adaptiveSepScheme hg
    rfl

theorem adaptiveSepScheme_wellTyped : adaptiveSepScheme.WellTyped :=
  ⟨fun _ _ _ => rfl, fun _ _ _ g hg Y y hy => by
    obtain ⟨r, -, rfl⟩ := eq_of_mem_support_adaptiveSepScheme hg
    change (if Y.length = 1 then some Y else none) = some y at hy
    split_ifs at hy with hlen
    cases hy; exact hlen⟩

/-- Universal selective simulator for `adaptiveSepScheme`: samples `r ← {0,1}ᵏ` and returns
`(r, [false], [false])`. -/
noncomputable def adaptiveSepSelectiveSim : ℕ → PrvSimulator ℕ := fun k _ _ => do
  let r ← BitString.sampleList k
  return ⟨r, [false], [false]⟩

theorem isPPT_adaptiveSepSelectiveSim :
    IsPPTOn (encPair encUnary (encPair encBits encUnary)) encPrvView
      fun (k, y, φ) => adaptiveSepSelectiveSim k y φ := by
  have hsample : IsPPTOn (encPair encUnary (encPair encBits encUnary)) encBits
      (fun p : ℕ × List Bool × ℕ => BitString.sampleList p.fst) :=
    isPPTOn_sampleList.preprocess (middle := encUnary)
      (prepare := fun p : ℕ × List Bool × ℕ => p.fst) (ComputableInPolyTime.fst _ _)
  have hpost : ComputableInPolyTime
      (fun r : List Bool => (⟨r, [false], [false]⟩ : PrvView)) encBits encPrvView :=
    encPrvView_mk_polyTime ComputableInPolyTime.id'
      (ComputableInPolyTime.const [false]) (ComputableInPolyTime.const [false])
  exact (hsample.map hpost).congr fun ⟨k, y, φ⟩ => by
    simp only [adaptiveSepSelectiveSim, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure]
    rfl

private theorem prvSimAdvantage_adaptiveSepScheme_le (k : ℕ) {σ : Type} (B : PrvSimAdversary ℕ σ) :
    prvSimAdvantage adaptiveSepScheme (SideInfo.circ adaptiveSepScheme) k
      (adaptiveSepSelectiveSim k) B ≤ ((2 : ℝ≥0) ^ k)⁻¹ := by
  rw [← NNReal.coe_le_coe]
  simp only [prvSimAdvantage, Experiment.advantage, prvSimExperiment, ProbComp.eval_bind]
  refine Game.advantage_bind_le (ProbComp.eval (B.choose ())) _ _ fun ⟨q, st⟩ => ?_
  by_cases hlen : q.input.length = adaptiveSepScheme.inLen q.fn
  · simp only [hlen, ↓reduceIte, Bool.false_eq_true, adaptiveSepScheme, adaptiveSepSelectiveSim,
      Scheme.prvView, Scheme.garble, Scheme.coins, id_eq, ProbComp.eval_bind,
      BitString.eval_sampleList, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    open scoped ENNReal in
    refine (Game.advantage_le_of_apply_le (B := (1 : ENNReal) / 2 ^ k)
      (ENNReal.div_ne_top ENNReal.one_ne_top (by positivity)) ?_ ?_).trans ?_
    · rw [PMF.bind_apply, PMF.bind_apply]
      calc
        ∑' r : List Bool, BitString.uniformList k r *
            ProbComp.eval (B.guess st (some ⟨r, [false], [false]⟩)) true
          ≤ ∑' r : List Bool, (BitString.uniformList k r *
              ProbComp.eval (B.guess st (some ⟨r, [q.input == r], [false]⟩)) true +
              if r = q.input then (1 : ENNReal) / 2 ^ k else 0) := by
            refine tsum_le_tsum fun r => ?_
            by_cases hr : r = q.input
            · subst hr
              have h1 : BitString.uniformList k q.input *
                  ProbComp.eval (B.guess st (some ⟨q.input, [false], [false]⟩)) true ≤
                  BitString.uniformList k q.input := by
                simpa [mul_one] using
                  (by gcongr; exact PMF.coe_le_one _ _ :
                    BitString.uniformList k q.input *
                        ProbComp.eval (B.guess st (some ⟨q.input, [false], [false]⟩)) true ≤
                      BitString.uniformList k q.input * 1)
              exact (h1.trans (BitString.uniformList_apply_le k q.input)).trans (by simp)
            · simp [hr, beq_false_of_ne (Ne.symm hr)]
        _ = (∑' r : List Bool, BitString.uniformList k r *
              ProbComp.eval (B.guess st (some ⟨r, [q.input == r], [false]⟩)) true) +
            (1 : ENNReal) / 2 ^ k := by
            rw [tsum_add, tsum_ite_eq]
    · rw [PMF.bind_apply, PMF.bind_apply]
      calc
        ∑' r : List Bool, BitString.uniformList k r *
            ProbComp.eval (B.guess st (some ⟨r, [q.input == r], [false]⟩)) true
          ≤ ∑' r : List Bool, (BitString.uniformList k r *
              ProbComp.eval (B.guess st (some ⟨r, [false], [false]⟩)) true +
              if r = q.input then (1 : ENNReal) / 2 ^ k else 0) := by
            refine tsum_le_tsum fun r => ?_
            by_cases hr : r = q.input
            · subst hr
              have h1 : BitString.uniformList k q.input *
                  ProbComp.eval (B.guess st (some ⟨q.input, [q.input == q.input], [false]⟩)) true ≤
                  BitString.uniformList k q.input := by
                simpa [mul_one] using
                  (by gcongr; exact PMF.coe_le_one _ _ :
                    BitString.uniformList k q.input *
                        ProbComp.eval
                          (B.guess st (some ⟨q.input, [q.input == q.input], [false]⟩)) true ≤
                      BitString.uniformList k q.input * 1)
              exact (h1.trans (BitString.uniformList_apply_le k q.input)).trans (by simp)
            · simp [hr, beq_false_of_ne (Ne.symm hr)]
        _ = (∑' r : List Bool, BitString.uniformList k r *
              ProbComp.eval (B.guess st (some ⟨r, [false], [false]⟩)) true) +
            (1 : ENNReal) / 2 ^ k := by
            rw [tsum_add, tsum_ite_eq]
    · simp
  · simp only [hlen, ↓reduceIte, Game.advantage_self, NNReal.coe_zero]
    positivity

/-- `adaptiveSepScheme` IS selectively `PrvSimSecureUniversal` (and hence `PrvSimSecure`). -/
theorem prvSimSecureUniversal_adaptiveSepScheme :
    adaptiveSepScheme.PrvSimSecureUniversal
      (SideInfo.circ adaptiveSepScheme) encUnary encUnary := by
  refine ⟨adaptiveSepSelectiveSim, isPPT_adaptiveSepSelectiveSim, fun σ encσ B _ => ?_⟩
  exact negligible_of_eventually_le negligible_inv_two_pow
    (Filter.Eventually.of_forall fun k => prvSimAdvantage_adaptiveSepScheme_le k (B k))

theorem prvSimSecure_adaptiveSepScheme :
    adaptiveSepScheme.PrvSimSecure (SideInfo.circ adaptiveSepScheme) encUnary encUnary :=
  prvSimSecureUniversal_adaptiveSepScheme.prvSimSecure

private def adaptiveSepChooseInputPost (k : ℕ) (garbled : GarbledFn) (bits : List Bool) :
    List Bool × Option Bool :=
  if decide (garbled.fn.length = k) then
    (bits ++ garbled.fn.tail, some (bits.headD false == garbled.fn.headD false))
  else
    ([], none)

/-- Adaptive three-stage adversary breaking `adaptiveSepScheme` in `Prv1`:
1. `chooseFn`: submits function `k`;
2. `chooseInput`: reads `garbled = (F, d)` (checking `F.length = k`), flips a fair bit `c ← Bool`,
   queries `bits ++ F.tail`, and saves `some (c == F.headD false)`;
3. `guess`: outputs `X? == some [expected]`. -/
noncomputable def adaptiveSepAdversary : ℕ → Prv1Adversary ℕ Unit (Option Bool) := fun k =>
  { chooseFn := pure (k, ())
    chooseInput := fun _ garbled => adaptiveSepChooseInputPost k garbled <$> BitString.sampleList 1
    guess := fun st X? => pure (st.elim false fun expected => decide (X? = some [expected])) }

private theorem adaptiveSepChooseInputPost_polyTime :
    ComputableInPolyTime
      (fun p : (ℕ × Unit × GarbledFn) × List Bool =>
        adaptiveSepChooseInputPost p.fst.fst p.fst.snd.snd p.snd)
      (encPair (encPair encUnary (encPair encUnit encGarbledFn)) encBits)
      (encPair encBits (encOption encBool)) := by
  have hfn : ComputableInPolyTime
      (fun p : (ℕ × Unit × GarbledFn) × List Bool => p.fst.snd.snd.fn)
      (encPair (encPair encUnary (encPair encUnit encGarbledFn)) encBits) encBits :=
    encGarbledFn_fn_polyTime ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))
  have hlenFn : ComputableInPolyTime
      (fun p : (ℕ × Unit × GarbledFn) × List Bool => p.fst.snd.snd.fn.length)
      (encPair (encPair encUnary (encPair encUnit encGarbledFn)) encBits) encUnary :=
    ComputableInPolyTime.length_bits_comp hfn
  have hk : ComputableInPolyTime
      (fun p : (ℕ × Unit × GarbledFn) × List Bool => p.fst.fst)
      (encPair (encPair encUnary (encPair encUnit encGarbledFn)) encBits) encUnary :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hcond : ComputableInPolyTime
      (fun p : (ℕ × Unit × GarbledFn) × List Bool => decide (p.fst.snd.snd.fn.length = p.fst.fst))
      (encPair (encPair encUnary (encPair encUnit encGarbledFn)) encBits) encBool :=
    ComputableInPolyTime.decide_eq' hlenFn hk
  have hbitsArg : ComputableInPolyTime
      (fun p : (ℕ × Unit × GarbledFn) × List Bool => p.snd)
      (encPair (encPair encUnary (encPair encUnit encGarbledFn)) encBits) encBits :=
    ComputableInPolyTime.snd _ _
  have hword : ComputableInPolyTime
      (fun p : (ℕ × Unit × GarbledFn) × List Bool => p.snd ++ p.fst.snd.snd.fn.tail)
      (encPair (encPair encUnary (encPair encUnit encGarbledFn)) encBits) encBits :=
    ComputableInPolyTime.bitsAppend hbitsArg (ComputableInPolyTime.bitsTail.comp hfn)
  have hbit0 : ComputableInPolyTime
      (fun p : (ℕ × Unit × GarbledFn) × List Bool => p.snd.headD false)
      (encPair (encPair encUnary (encPair encUnit encGarbledFn)) encBits) encBool :=
    (ComputableInPolyTime.headD (encL := encBits) false).comp hbitsArg
  have hfn0 : ComputableInPolyTime
      (fun p : (ℕ × Unit × GarbledFn) × List Bool => p.fst.snd.snd.fn.headD false)
      (encPair (encPair encUnary (encPair encUnit encGarbledFn)) encBits) encBool :=
    (ComputableInPolyTime.headD (encL := encBits) false).comp hfn
  have hbeq : ComputableInPolyTime
      (fun p : (ℕ × Unit × GarbledFn) × List Bool =>
        some (p.snd.headD false == p.fst.snd.snd.fn.headD false))
      (encPair (encPair encUnary (encPair encUnit encGarbledFn)) encBits) (encOption encBool) :=
    (ComputableInPolyTime.optionSome encBool).comp
      ((ComputableInPolyTime.of_finite fun q : Bool × Bool => q.fst == q.snd).comp
        (hbit0.prod hfn0))
  exact ComputableInPolyTime.ite' hcond (hword.prod hbeq)
    (ComputableInPolyTime.const (([] : List Bool), (none : Option Bool)))

private theorem isPPT_adaptiveSepAdversary_chooseInput :
    IsPPTOn (encPair encUnary (encPair encUnit encGarbledFn)) (encPair encBits (encOption encBool))
      fun ⟨k, st, garbled⟩ => (adaptiveSepAdversary k).chooseInput st garbled := by
  have hbits : IsPPTOn (encPair encUnary (encPair encUnit encGarbledFn)) encBits
      (fun _ : ℕ × Unit × GarbledFn => BitString.sampleList 1) :=
    isPPTOn_sampleList.preprocess (middle := encUnary) (prepare := fun _ => 1)
      (ComputableInPolyTime.const 1)
  have hm := hbits.map_with
    (f := fun (p : ℕ × Unit × GarbledFn) bits => adaptiveSepChooseInputPost p.fst p.snd.snd bits)
    adaptiveSepChooseInputPost_polyTime
  exact hm.congr fun p => by rcases p with ⟨k, st, garbled⟩; simp only [adaptiveSepAdversary]

private theorem isPPT_adaptiveSepAdversary_guess :
    IsPPTOn (encPair encUnary (encPair (encOption encBool) (encOption encBits))) encBool
      fun ⟨k, st', X⟩ => (adaptiveSepAdversary k).guess st' X := by
  have hval : ComputableInPolyTime
      (fun p : ℕ × Option Bool × Option (List Bool) => p.snd.fst)
      (encPair encUnary (encPair (encOption encBool) (encOption encBits))) (encOption encBool) :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hX : ComputableInPolyTime
      (fun q : (ℕ × Option Bool × Option (List Bool)) × Bool => q.fst.snd.snd)
      (encPair (encPair encUnary (encPair (encOption encBool) (encOption encBits))) encBool)
      (encOption encBits) :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
  have hbits : ComputableInPolyTime
      (fun q : (ℕ × Option Bool × Option (List Bool)) × Bool => [q.snd])
      (encPair (encPair encUnary (encPair (encOption encBool) (encOption encBits))) encBool)
      encBits :=
    ComputableInPolyTime.bitsCons (ComputableInPolyTime.snd _ _)
      (ComputableInPolyTime.const [])
  have hbody : ComputableInPolyTime
      (fun q : (ℕ × Option Bool × Option (List Bool)) × Bool =>
        decide (q.fst.snd.snd = some [q.snd]))
      (encPair (encPair encUnary (encPair (encOption encBool) (encOption encBits))) encBool)
      encBool := by
    simpa only [Function.comp_def] using
      ComputableInPolyTime.decide_eq' hX ((ComputableInPolyTime.optionSome encBits).comp hbits)
  have h := ComputableInPolyTime.optionElimWithInput
    (body := fun (p : ℕ × Option Bool × Option (List Bool)) (b : Bool) =>
      decide (p.snd.snd = some [b]))
    hval (ComputableInPolyTime.const false) hbody
  exact h.isPPTOn.congr fun ⟨_, _, _⟩ => rfl

theorem isPPT_adaptiveSepAdversary :
    Prv1Adversary.IsPPT encUnary encUnit (encOption encBool) adaptiveSepAdversary where
  chooseFn := by
    have h : ComputableInPolyTime (fun k : ℕ => (k, ())) encUnary (encPair encUnary encUnit) :=
      ComputableInPolyTime.id'.prod (ComputableInPolyTime.const ())
    exact h.isPPTOn.congr fun _ => rfl
  chooseInput := isPPT_adaptiveSepAdversary_chooseInput
  guess := isPPT_adaptiveSepAdversary_guess

private theorem real_adaptiveSepAdversary {ρ : Type} (S : Prv1Simulator ℕ ρ) (k : ℕ) :
    ProbComp.eval (prv1Experiment adaptiveSepScheme (SideInfo.circ adaptiveSepScheme) (k + 1) S
      (adaptiveSepAdversary (k + 1)) true) = PMF.pure true := by
  have hsample : ProbComp.eval (BitString.sampleList 1) =
      (PMF.uniformOfFintype Bool).bind fun b => PMF.pure [b] := by
    rw [BitString.eval_sampleList, BitString.uniformList_succ, BitString.uniformList_zero]
    simp only [PMF.pure_map]
  simp only [prv1Experiment, adaptiveSepAdversary, adaptiveSepChooseInputPost, adaptiveSepScheme,
    Scheme.garble, Scheme.coins, id_eq, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_map,
    BitString.eval_sampleList, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, PMF.bind_map,
    Function.comp_def]
  trans (BitString.uniformList (k + 1)).bind fun _ => PMF.pure true
  · refine PMF.bind_congr_on_support _ _ _ fun r hr => ?_
    have hrlen : r.length = k + 1 := BitString.mem_support_uniformList_iff.mp hr
    obtain ⟨b₀, bs, rfl⟩ := List.exists_cons_of_length_eq_add_one hrlen
    have hlen : (1 + bs.length = k + 1) := by
      simp only [List.length_cons] at hrlen; omega
    simp only [hrlen, decide_true, ↓reduceIte, List.tail_cons, List.length_append]
    rw [← BitString.eval_sampleList, hsample, PMF.bind_bind]
    simp only [PMF.pure_bind]
    trans (PMF.uniformOfFintype Bool).bind fun _ => PMF.pure true
    · refine PMF.bind_congr_on_support _ _ _ fun b _ => ?_
      simp only [List.length_cons, List.length_nil, zero_add, hlen, ↓reduceIte,
        List.headD_cons, List.cons_append, List.nil_append, Option.elim_some, Option.some.injEq,
        List.cons.injEq, and_true]
      cases b <;> cases b₀ <;> simp
    · exact PMF.bind_const _ _
  · exact PMF.bind_const _ _

private theorem sim_adaptiveSepAdversary_le {ρ : Type} (S : Prv1Simulator ℕ ρ) (k : ℕ) :
    (ProbComp.eval (prv1Experiment adaptiveSepScheme (SideInfo.circ adaptiveSepScheme) (k + 1) S
      (adaptiveSepAdversary (k + 1)) false) true).toReal ≤ 1 / 2 := by
  have hsample : ProbComp.eval (BitString.sampleList 1) =
      (PMF.uniformOfFintype Bool).bind fun b => PMF.pure [b] := by
    rw [BitString.eval_sampleList, BitString.uniformList_succ, BitString.uniformList_zero]
    simp only [PMF.pure_map]
  simp only [prv1Experiment, adaptiveSepAdversary, adaptiveSepChooseInputPost, adaptiveSepScheme,
    id_eq, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_map,
    ProbComp.eval_pure, PMF.pure_bind, PMF.bind_map, Function.comp_def]
  open scoped ENNReal in
  refine (ENNReal.toReal_mono (b := (2 : ℝ≥0∞)⁻¹) (by norm_num) ?_).trans (by norm_num)
  rw [PMF.bind_apply]
  calc
    ∑' p : GarbledFn × ρ, ProbComp.eval (S.garble (k + 1)) p * _
      ≤ ∑' p : GarbledFn × ρ, ProbComp.eval (S.garble (k + 1)) p * (2 : ℝ≥0∞)⁻¹ := by
        refine tsum_le_tsum fun p => ?_
        gcongr
        by_cases hlen : p.fst.fn.length = k + 1
        · obtain ⟨b₀, bs, hbs⟩ := List.exists_cons_of_length_eq_add_one hlen
          have hbslen : bs.length = k := by rw [hbs, List.length_cons] at hlen; omega
          have hlen' : 1 + k = k + 1 := Nat.add_comm 1 k
          simp only [hbs, List.length_cons, hbslen, decide_true, ↓reduceIte, hsample, PMF.bind_bind,
            PMF.pure_bind, List.tail_cons, List.length_append, List.length_nil, zero_add, hlen',
            List.headD_cons, Option.elim_some, Option.some.injEq, ProbComp.eval_bind,
            ProbComp.eval_pure, PMF.bind_apply, PMF.uniformOfFintype_apply, Fintype.card_bool,
            Nat.cast_ofNat, PMF.pure_apply, tsum_fintype, Fintype.sum_bool, Bool.true_beq,
            Bool.false_beq, mul_ite, mul_one, mul_zero]
          rw [← mul_add, ← tsum_add]
          have hterm (X : List Bool) :
              (if true = decide (X = [b₀]) then ProbComp.eval (S.input p.snd [false]) X else 0) +
                (if true = decide (X = [!b₀]) then
                  ProbComp.eval (S.input p.snd [false]) X else 0) ≤
                ProbComp.eval (S.input p.snd [false]) X := by
            by_cases hT : X = [b₀] <;> by_cases hF : X = [!b₀]
            · exfalso
              have heq := hT.symm.trans hF
              cases b₀ <;> simp at heq
            · simp [hT]
            · simp [hF]
            · simp [hT, hF]
          calc
            (2 : ℝ≥0∞)⁻¹ * ∑' X,
                ((if true = decide (X = [b₀]) then ProbComp.eval (S.input p.snd [false]) X else 0) +
                  (if true = decide (X = [!b₀]) then
                    ProbComp.eval (S.input p.snd [false]) X else 0))
              ≤ (2 : ℝ≥0∞)⁻¹ * ∑' X, ProbComp.eval (S.input p.snd [false]) X := by
                  gcongr
                  exact hterm _
            _ = (2 : ℝ≥0∞)⁻¹ := by rw [PMF.tsum_coe, mul_one]
        · simp [hlen]
    _ = (2 : ℝ≥0∞)⁻¹ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

private theorem half_le_prv1Advantage_adaptiveSepScheme {ρ : Type} (S : Prv1Simulator ℕ ρ)
    (k : ℕ) :
    (1 / 2 : ℝ≥0) ≤ prv1Advantage adaptiveSepScheme (SideInfo.circ adaptiveSepScheme) (k + 1) S
      (adaptiveSepAdversary (k + 1)) := by
  rw [← NNReal.coe_le_coe]
  simp only [prv1Advantage, Experiment.advantage, real_adaptiveSepAdversary]
  rw [Game.advantage_comm, Game.coe_advantage_pure_true_left]
  have hsim := sim_adaptiveSepAdversary_le S k
  push_cast
  linarith

/-- **`adaptiveSepScheme` fails adaptive `Prv1SimSecure`** (and hence `Prv1SimSecureUniversal`),
completing the separation from `prvSimSecureUniversal_adaptiveSepScheme`. -/
theorem not_prv1SimSecure_adaptiveSepScheme :
    ¬ adaptiveSepScheme.Prv1SimSecure (SideInfo.circ adaptiveSepScheme) encUnary encUnary := by
  intro h
  obtain ⟨ρ, encρ, S, -, hneg⟩ :=
    h Unit (Option Bool) encUnit (encOption encBool) adaptiveSepAdversary isPPT_adaptiveSepAdversary
  refine not_negligible_of_eventually_ge (c := 1 / 2) (by norm_num) ?_ hneg
  rw [Filter.eventually_atTop]
  refine ⟨1, fun k hk => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  exact half_le_prv1Advantage_adaptiveSepScheme (S (m + 1)) m

theorem not_prv1SimSecureUniversal_adaptiveSepScheme :
    ¬ adaptiveSepScheme.Prv1SimSecureUniversal
        (SideInfo.circ adaptiveSepScheme) encUnary encUnary :=
  fun h => not_prv1SimSecure_adaptiveSepScheme h.prv1SimSecure

end CslibFrontierTests.Crypto.GarblingAdaptiveAsymptotic
