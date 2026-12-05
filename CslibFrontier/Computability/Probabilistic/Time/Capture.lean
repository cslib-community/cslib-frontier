/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
public import CslibFrontier.Computability.Probabilistic.Time
public import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.TidyNormalForm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.ExtendTapes
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.OutputPrefix

/-!
# Timed input capture and polynomial envelopes for halting probabilistic programs

Provides explicit polynomial step envelopes (`stepEnvelope`, `gluePoly`, `seqTime`) together with
timed capture and sequential composition lemmas for closed halting probabilistic Turing machines
(`ComputesInTimeOn`).

## Main definitions

* `Cslib.Probability.stepEnvelope`: monotone length-prefix maximum `max_{k ≤ m} T k`.
* `Cslib.Probability.gluePoly`: explicit polynomial `c * (m + 1) ^ d` for fixed glue overhead.
* `Cslib.Probability.seqTime`: sequential composition charge `2 * t₁ m + t₂ (t₁ m) + 4`.

## Main results

* `Cslib.Probability.exists_keep_time`, `Cslib.Probability.ComputesInTimeOn.pair_poly`: retain a
  polynomial-time deterministic value `keep a` alongside a sampled result of `program a` with an
  explicit additive polynomial overhead independent of `program`.
* `Cslib.Probability.exists_pure_time`, `Cslib.Probability.exists_prepare_time`,
  `Cslib.Probability.ComputesInTimeOn.bind_seqTime`: explicit-time deterministic glue, stage
  preparation, and length-indexed sequential composition helpers.
-/

public section

namespace Cslib.Probability

open Cslib.Encoding Turing Turing.MultiTapeTM Turing.MultiTapePTM

/-! ### Polynomial envelopes and sequential step budgets -/

/-- Monotone envelope `max_{k ≤ m} T k` of a step profile `T`. -/
@[expose] def stepEnvelope (T : ℕ → ℕ) (m : ℕ) : ℕ :=
  Finset.sup (Finset.range (m + 1)) T

/-- The polynomial `c * (m + 1) ^ d` charged for fixed polynomial-time glue. -/
@[expose] def gluePoly (c d m : ℕ) : ℕ :=
  c * (m + 1) ^ d

/-- The step charge `2 * t₁ m + t₂ (t₁ m) + 4` of running a length-`m` stage within `t₁` steps
followed by a stage within `t₂` steps of its (at most `t₁ m`-bit) intermediate input. -/
@[expose] def seqTime (t₁ t₂ : ℕ → ℕ) (m : ℕ) : ℕ :=
  2 * t₁ m + t₂ (t₁ m) + 4

theorem le_stepEnvelope (T : ℕ → ℕ) {k m : ℕ} (h : k ≤ m) : T k ≤ stepEnvelope T m :=
  Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le h))

theorem stepEnvelope_mono (T : ℕ → ℕ) : Monotone (stepEnvelope T) := fun _ _ h =>
  Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ h))

theorem stepEnvelope_le {T : ℕ → ℕ} {m t : ℕ} (h : ∀ k ≤ m, T k ≤ t) : stepEnvelope T m ≤ t :=
  Finset.sup_le fun k hk => h k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))

theorem stepEnvelope_const (t m : ℕ) : stepEnvelope (fun _ => t) m = t :=
  Finset.sup_const ⟨0, Finset.mem_range.mpr (Nat.succ_pos m)⟩ t

theorem gluePoly_mono {c d c' d' m m' : ℕ} (hc : c ≤ c') (hd : d ≤ d') (hm : m ≤ m') :
    gluePoly c d m ≤ gluePoly c' d' m' :=
  Nat.mul_le_mul hc (le_trans (Nat.pow_le_pow_left (Nat.succ_le_succ hm) d)
    (Nat.pow_le_pow_right (Nat.succ_pos m') hd))

theorem seqTime_mono {t₁ t₂ : ℕ → ℕ} (h₁ : Monotone t₁) (h₂ : Monotone t₂) :
    Monotone (seqTime t₁ t₂) := fun _ _ h => by
  have := h₁ h
  have := h₂ this
  simp only [seqTime]
  omega

theorem seqTime_le {t₁ t₂ t₁' t₂' : ℕ → ℕ} (h₁ : ∀ m, t₁ m ≤ t₁' m) (h₂ : ∀ m, t₂ m ≤ t₂' m)
    (h₂' : Monotone t₂') (m : ℕ) : seqTime t₁ t₂ m ≤ seqTime t₁' t₂' m := by
  have := h₁ m
  have := (h₂ (t₁ m)).trans (h₂' (h₁ m))
  simp only [seqTime]
  omega

theorem polynomiallyBounded_stepEnvelope {T : ℕ → ℕ} (hT : PolynomiallyBounded T) :
    PolynomiallyBounded (stepEnvelope T) := by
  obtain ⟨c, d, hle⟩ := polynomiallyBounded_iff_le.mp hT
  refine PolynomiallyBounded.of_forall_le c d fun m => stepEnvelope_le fun k hk => ?_
  exact le_trans (hle k) (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.succ_le_succ hk) d))

theorem polynomiallyBounded_gluePoly (c d : ℕ) : PolynomiallyBounded (gluePoly c d) :=
  (PolynomiallyBounded.const c).mul ((PolynomiallyBounded.id.add (.const 1)).pow d)

theorem polynomiallyBounded_seqTime {t₁ t₂ : ℕ → ℕ} (h₁ : PolynomiallyBounded t₁)
    (h₂ : PolynomiallyBounded t₂) : PolynomiallyBounded (seqTime t₁ t₂) :=
  (((PolynomiallyBounded.const 2).mul h₁).add (h₂.comp h₁)).add (.const 4)

/-- Every polynomially bounded function lies below some `gluePoly c d` with `1 ≤ c` and `1 ≤ d`. -/
theorem exists_le_gluePoly {f : ℕ → ℕ} (hf : PolynomiallyBounded f) :
    ∃ c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ ∀ m, f m ≤ gluePoly c d m := by
  obtain ⟨c, d, hle⟩ := polynomiallyBounded_iff_le.mp hf
  exact ⟨c + 1, d + 1, Nat.le_add_left 1 c, Nat.le_add_left 1 d, fun m =>
    le_trans (hle m) (gluePoly_mono (Nat.le_succ c) (Nat.le_succ d) le_rfl)⟩

/-! ### Timed input capture and sequential composition -/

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
  have hrun := MultiTapePTM.runConfigFrom_embed machine e (ProbComp.uniform Bool) Empty.elim
    (MultiTapeMachine.initialConfig machine inp) (fun _ _ => none) (fun _ => 0) fuel
  change final ∈ (ProbComp.eval ((machine.extendTapes e).runConfigFrom (ProbComp.uniform Bool)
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

/-- **Timed retention of polynomial-time data.** For a polynomial-time `keep`, there are constants
`(c, d)` such that pairing `keep a` with the output of any program running within `tp a` steps
takes at most `gluePoly c d (input a).length + tp a` steps. -/
theorem exists_keep_time {α κ : Type} {input : α ↪ List Bool} {keepEnc : κ ↪ List Bool}
    {keep : α → κ} (hkeep : ComputableInPolyTime keep input keepEnc) :
    ∃ c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ ∀ {β : Type} {right : β ↪ List Bool} {program : α → ProbComp β}
      {tp : α → ℕ}, ComputesInTimeOn input right tp program →
      ComputesInTimeOn input (encProd keepEnc right)
        (fun a => gluePoly c d (input a).length + tp a)
        (fun a => (fun b => (keep a, b)) <$> program a) := by
  have hdel : ComputableInPolyTime (fun a => delimit (keepEnc (keep a))) input Encoding.encBits :=
    ComputableInPolyTime.delimit.comp (ComputableInPolyTime.of_enc_eq hkeep fun _ => rfl)
  obtain ⟨t, s, ht, hs, hcomp⟩ := hdel.exists_bounds
  obtain ⟨c₀, k₁, State₁, _, tm, htidy⟩ :=
    ComputableInTimeAndSpace.exists_computableTidilyInTimeAndSpace hcomp
  obtain ⟨c, d, hc, hd, hle⟩ := exists_le_gluePoly
    ((((PolynomiallyBounded.const 2).mul ht).add ((PolynomiallyBounded.const 3).mul hs)).add
      (PolynomiallyBounded.const c₀))
  refine ⟨c, d, hc, hd, fun hprog => ?_⟩
  exact (computesInTimeOn_prepend_tidy tm (fun a => htidy a) hprog).mono fun a =>
    Nat.add_le_add_right (hle _) _

/-- Retain a plain polynomial-time deterministic value `keep a` alongside a sampled result of
`program a`, charging an additive polynomial overhead `tk (input a).length` independent of
`program`. -/
theorem ComputesInTimeOn.pair_poly {α κ β : Type} {input : α ↪ List Bool}
    {keepEnc : κ ↪ List Bool} {right : β ↪ List Bool} {keep : α → κ}
    (hkeep : ComputableInPolyTime keep input keepEnc) :
    ∃ tk : ℕ → ℕ, PolynomiallyBounded tk ∧
      ∀ {program : α → ProbComp β} {tp : α → ℕ},
        ComputesInTimeOn input right tp program →
        ComputesInTimeOn input (encProd keepEnc right) (fun a => tk (input a).length + tp a)
          (fun a => (fun b => (keep a, b)) <$> program a) := by
  obtain ⟨c, d, -, -, h⟩ := exists_keep_time hkeep
  exact ⟨gluePoly c d, polynomiallyBounded_gluePoly c d, fun hprog => h hprog⟩

/-- **Timed deterministic glue.** A polynomial-time function runs, as a probabilistic program,
within `gluePoly c d` steps of its encoded input length and has encoded output length at most
`gluePoly c d` of it. -/
theorem exists_pure_time {α β : Type} {input : α ↪ List Bool} {output : β ↪ List Bool}
    {f : α → β} (hf : ComputableInPolyTime f input output) :
    ∃ c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ComputesInTimeOn input output (fun a => gluePoly c d (input a).length)
        (fun a => pure (f a)) ∧
      ∀ a, (output (f a)).length ≤ gluePoly c d (input a).length := by
  obtain ⟨t, _, ht, _, hcomp⟩ := hf.exists_bounds
  obtain ⟨c, d, hc, hd, hle⟩ := exists_le_gluePoly ht
  have htime : ComputesInTimeOn input output (fun a => gluePoly c d (input a).length)
      (fun a => pure (f a)) := hcomp.computesInTimeOn.mono fun a => hle _
  refine ⟨c, d, hc, hd, htime, fun a => htime.length_le a ?_⟩
  rw [ProbComp.eval_pure, PMF.mem_support_pure_iff]

/-- **Timed preparation of an adversary stage.** For a polynomial-time `prepare`, there are
constants `(c, d)` such that running any program with profile `T` on `prepare a` takes at most
`2 * gluePoly c d m + stepEnvelope T (gluePoly c d m) + 4` steps, where `m` is the encoded length
of `a`. -/
theorem exists_prepare_time {α β : Type} {input : α ↪ List Bool} {middle : β ↪ List Bool}
    {prepare : α → β} (hprep : ComputableInPolyTime prepare input middle) :
    ∃ c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ ∀ {γ : Type} {output : γ ↪ List Bool} {program : β → ProbComp γ}
      {T : ℕ → ℕ}, ComputesInTimeOn middle output (fun b => T (middle b).length) program →
      ComputesInTimeOn input output
        (fun a => 2 * gluePoly c d (input a).length +
          stepEnvelope T (gluePoly c d (input a).length) + 4)
        (fun a => program (prepare a)) := by
  obtain ⟨t, _, ht, _, hcomp⟩ := hprep.exists_bounds
  obtain ⟨c, d, hc, hd, hle⟩ := exists_le_gluePoly ht
  refine ⟨c, d, hc, hd, fun {γ} {output} {program} {T} hprog =>
    (hprog.preprocess hcomp).mono fun a => ?_⟩
  have hlen : (middle (prepare a)).length ≤ t (input a).length :=
    hcomp.computesInTimeOn.length_le a (by rw [ProbComp.eval_pure, PMF.mem_support_pure_iff])
  have h1 := hle (input a).length
  have h2 := le_stepEnvelope T (hlen.trans h1)
  omega

/-- Sequential composition of length-indexed budgets: the second budget is monotone, and the
intermediate encoded length is at most the first budget. -/
theorem ComputesInTimeOn.bind_seqTime {α β γ : Type} {input : α ↪ List Bool}
    {middle : β ↪ List Bool} {output : γ ↪ List Bool} {t₁ t₂ : ℕ → ℕ}
    {first : α → ProbComp β} {second : β → ProbComp γ} (ht₂ : Monotone t₂)
    (h₁ : ComputesInTimeOn input middle (fun a => t₁ (input a).length) first)
    (h₂ : ComputesInTimeOn middle output (fun b => t₂ (middle b).length) second) :
    ComputesInTimeOn input output (fun a => seqTime t₁ t₂ (input a).length)
      (fun a => first a >>= second) :=
  h₁.bind h₂ fun a _ hb => ht₂ (h₁.length_le a hb)

end Cslib.Probability
