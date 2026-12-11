/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Probability.PMF.Coupling
import CslibFrontier.Probability.PMF.Filter
import CslibFrontier.Probability.PMF.Finiteness
import CslibFrontier.Probability.PMF.Independence
import CslibFrontier.Probability.PMF.Option.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product.Event
import CslibFrontier.Probability.Product.Split
import CslibFrontier.Probability.StatisticalDistance.Event
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity -- shake: keep

/-!
# Tests for discrete distributions (`PMF`): normalization, finiteness, and coupling

Covers the `pmf_norm` simp set, `finiteness` tactic rules (including negative `fail_if_success`
checks), Boolean union bounds, conditioning and splitting of product distributions, module-boundary
`RepInv` and `HiddenCoupling` dot-combinators, `IndepUniform` shift criteria, and `Option` bind
mass calculations.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.PMFNorm

section SimpNorm

open Cslib

-- The law of a `do` block becomes right-nested binds, with the returned value substituted.
example (p : ProbComp Bool) (f : Bool → ProbComp ℕ) (g : ℕ → ℕ) :
    ProbComp.eval (do
      let b ← p
      let n ← f b
      return g n) =
      (ProbComp.eval p).bind fun b => (ProbComp.eval (f b)).bind fun n => PMF.pure (g n) := by
  simp only [pmf_norm]

-- Postprocessing is pushed into the continuation, and composed maps become one map.
example (p : ProbComp Bool) (q : Bool → PMF ℕ) (g h : ℕ → ℕ) :
    (((ProbComp.eval p).bind q).map g).map h =
      (ProbComp.eval p).bind fun b => (q b).map fun n => h (g n) := by
  simp only [pmf_norm]

-- A map before a bind is absorbed into the continuation.
example (p : ProbComp Bool) (f : Bool → ℕ) (q : ℕ → PMF Bool) :
    (ProbComp.eval (f <$> p)).bind q = (ProbComp.eval p).bind fun b => q (f b) := by
  simp only [pmf_norm]

-- Monad notation on `PMF` itself is normalized too, and returning a value already bound is dropped.
example (μ : PMF ℕ) (ν : ℕ → PMF ℕ) :
    (do
      let a ← μ
      let b ← ν a
      pure b : PMF ℕ) = μ.bind ν := by
  simp only [pmf_norm]

-- The set leaves unrelated structure alone: a sum over the support is not unfolded.
example (μ : PMF Bool) (q : Bool → PMF Bool) :
    (do
      let a ← μ
      q a : PMF Bool) true = ∑' a, μ a * q a true := by
  simp only [pmf_norm]
  rw [PMF.bind_apply]

end SimpNorm

section Finiteness

open scoped ENNReal

variable {α ι G : Type*}

example (p : PMF α) (a : α) : p a ≠ ∞ := by finiteness

example (p : PMF α) (s : Set α) : p.toOuterMeasure s < ∞ := by finiteness

example (p : PMF α) (q : ι → PMF Bool) (s : Finset ι) (e : Set α) :
    p.toOuterMeasure e + ∑ i ∈ s, q i true ≠ ∞ := by finiteness

example [Fintype G] [Nonempty G] (c n : ℕ) (p : PMF Bool) :
    (c : ℝ≥0∞) * n * (Fintype.card G : ℝ≥0∞)⁻¹ + 2 * p true ≠ ∞ := by finiteness

example (p q : PMF Bool) :
    (p true + q true).toReal = (p true).toReal + (q true).toReal :=
  ENNReal.toReal_add (by finiteness) (by finiteness)

-- An unbounded factor is outside the rules: `finiteness` fails instead of guessing.
example (x : ℝ≥0∞) (p : PMF α) (a : α) : x * p a ≠ ∞ ∨ True := by
  fail_if_success (left; finiteness)
  exact Or.inr trivial

example (p : PMF α) (B : ι → Set α) (s : Finset ι) :
    ∑ j ∈ s, p.toOuterMeasure (B j) ≠ ∞ := by finiteness

example (x : ℝ≥0∞) (hx : x ≠ ∞) (p : PMF α) (a : α) : x * p a ≠ ∞ := by finiteness

example (f : ι → ℝ≥0∞) (s : Finset ι) (h : ∑ i ∈ s, f i < ∞) : ∑ i ∈ s, f i ≠ ∞ := by
  finiteness

example (x : ℝ≥0∞) (h : x < 1) (p : PMF α) (a : α) : x + p a ≠ ∞ := by finiteness

example (f : ι → ℝ≥0∞) (s : Finset ι) (h : ∀ i, f i ≠ ∞) : ∑ i ∈ s, f i ≠ ∞ := by finiteness

example (p : ι → PMF α) (x : ι → α) (s : Finset ι) : ∏ i ∈ s, p i (x i) ≠ ∞ := by finiteness

example [MeasurableSpace α] (μ : MeasureTheory.Measure α) [MeasureTheory.IsFiniteMeasure μ]
    (s : Set α) (p : PMF α) (a : α) : μ s + p a ≠ ∞ := by finiteness

end Finiteness

section BooleanAndConditioning

open Cslib.Probability Cslib.Probability.PMF
open scoped Cslib.Probability.PMF

example (p : PMF Bool) (h : p true = 1 / 4) : p false = 3 / 4 := by
  have hsum := PMF.apply_true_add_apply_false p
  have hq : (1 / 4 : ENNReal) + 3 / 4 = 1 := by
    rw [ENNReal.div_add_div_same, show (1 : ENNReal) + 3 = 4 by norm_num,
      ENNReal.div_self (by norm_num) (by norm_num)]
  rw [h] at hsum
  exact (ENNReal.add_right_inj (by simp)).1 (hsum.trans hq.symm)

-- Union bound over a finite index set: an outcome above `1` is `2` or `3` or above `3`.
example (p : PMF ℕ) :
    (p.map fun n => decide (1 < n)) true ≤ ∑ i ∈ ({2, 3, 4} : Finset ℕ),
      (p.map fun n => if i = 4 then decide (3 < n) else decide (n = i)) true := by
  refine PMF.map_true_le_sum p _ fun n _ hn => ?_
  simp only [decide_eq_true_eq] at hn
  rcases Nat.lt_or_ge 3 n with h | h
  · exact ⟨4, by simp, by simp [h]⟩
  · obtain rfl | rfl : n = 2 ∨ n = 3 := by omega
    · exact ⟨2, by simp, by simp⟩
    · exact ⟨3, by simp, by simp⟩

private noncomputable abbrev twoBits : PMF (Bool × Bool) :=
  (uniformOfFintype Bool).bind fun a => (uniformOfFintype Bool).map (a, ·)

private theorem true_mem : ∃ b ∈ ({true} : Set Bool), b ∈ (uniformOfFintype Bool).support :=
  ⟨true, rfl, by simp⟩

-- Conditioning on the first bit leaves the second bit uniform.
example (h : ∃ z ∈ ({true} : Set Bool) ×ˢ (Set.univ : Set Bool), z ∈ twoBits.support) :
    (twoBits.filter (({true} : Set Bool) ×ˢ Set.univ) h).map Prod.snd = uniformOfFintype Bool := by
  rw [map_snd_filter_bind_pair_prod _ _ _ _ _ ⟨true, trivial, by simp⟩,
    filter_eq_self_of_support_subset _ _ _ (Set.subset_univ _)]

-- Conditioning on both bits being `true` gives the point mass at `(true, true)`.
example (h : ∃ z ∈ ({true} : Set Bool) ×ˢ ({true} : Set Bool), z ∈ twoBits.support) :
    twoBits.filter (({true} : Set Bool) ×ˢ {true}) h = PMF.pure (true, true) := by
  have hpure : (uniformOfFintype Bool).filter {true} true_mem = PMF.pure true := by
    ext b
    cases b <;> simp [PMF.filter_apply, Set.indicator, uniformOfFintype_apply,
      ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
  rw [filter_bind_pair_prod _ _ _ _ h true_mem true_mem, hpure, PMF.pure_bind,
    PMF.pure_map]

-- Injective relabeling keeps two distinct point masses at distance one.
example : dist ((PMF.pure true).map some) ((PMF.pure false).map some) = 1 := by
  rw [dist_map_of_injective _ _ (Option.some_injective Bool)]
  exact dist_eq_one_of_disjoint_support (by simp)

-- Splitting off the first of two independent fair bits leaves the other one a fair bit.
example : ((pi fun _ : Fin 2 => uniformOfFintype Bool).map
      (Equiv.piEquivPiSubtypeProd (· = (0 : Fin 2)) _)).map Prod.snd =
    pi fun _ : {i : Fin 2 // ¬i = 0} => uniformOfFintype Bool := by
  have hk : ∀ a : {i : Fin 2 // i = 0} → Bool,
      ((pi fun _ : {i : Fin 2 // ¬i = 0} => uniformOfFintype Bool).map (a, ·)).map Prod.snd =
        pi fun _ : {i : Fin 2 // ¬i = 0} => uniformOfFintype Bool := fun a =>
    (PMF.map_comp _ _ _).trans (PMF.map_id _)
  rw [pi_map_piEquivPiSubtypeProd, PMF.map_bind]
  simp only [hk, PMF.bind_const]

-- Three independent coins of bias `p` all show `true` with probability `p³`.
example (p : unitInterval) :
    (pi fun _ : Fin 3 => coin p).toOuterMeasure {u | ∀ i, u i ∈ ({true} : Set Bool)} =
      ENNReal.ofReal p ^ 3 := by
  rw [toOuterMeasure_pi_forall]
  simp [coin_apply]

end BooleanAndConditioning

section Coupling

open Cslib.Probability.PMF

private noncomputable def loggedStep (step : PMF ℕ) (s : ℕ × List ℕ) : PMF (ℕ × List ℕ) :=
  step.map fun b => (s.1 + b, b :: s.2)

-- `RepInv` dot-combinators across a module boundary while transporting `s.2.sum = s.1`.
example (step : PMF ℕ) (m : ℕ) :
    RepInv
      ((PMF.pure (0, [])).bind fun s₀ =>
        (Nat.iterate (fun d => d.bind (loggedStep step)) m (PMF.pure s₀)).bind (loggedStep step))
      ((PMF.pure 0).bind fun n₀ =>
        (Nat.iterate (fun d => d.bind fun n => step.map (n + ·)) m (PMF.pure n₀)).bind
          fun n => step.map (n + ·))
      Prod.fst (fun s => s.2.sum = s.1) := by
  have hstep : ∀ s : ℕ × List ℕ, s.2.sum = s.1 →
      RepInv (loggedStep step s) (step.map (s.1 + ·))
        Prod.fst (fun s' => s'.2.sum = s'.1) := fun s hs =>
    (RepInv.of_eq (PMF.map_id step)).map fun b _ _ => ⟨rfl, by simp [hs, Nat.add_comm]⟩
  exact (RepInv.pure (rep := Prod.fst) (inv := fun s : ℕ × List ℕ => s.2.sum = s.1) rfl rfl).bind
    fun s₀ _ hs₀ =>
      (RepInv.iterate (m := m) (init := s₀) (rep := Prod.fst)
        (fun _ s => s.2.sum = s.1) rfl hs₀ (fun _ _ s hs => hstep s hs)).bind
        fun s _ hs => hstep s hs

private noncomputable def explainBit (coin : PMF Bool) : Option Bool → PMF Bool
  | some b => PMF.pure b
  | none => coin

private noncomputable def lazyBitStep (coin : PMF Bool) (s : List Bool × Option Bool) :
    PMF (List Bool × Option Bool) :=
  match s.2 with
  | some b => PMF.pure (b :: s.1, some b)
  | none => coin.map fun b => (b :: s.1, some b)

-- `HiddenCoupling` dot-combinators couple `m + 1` lazy bit reads against eager sampling.
example (coin : PMF Bool) (m : ℕ) :
    HiddenCoupling
      ((Nat.iterate (fun d => d.bind (lazyBitStep coin)) m (PMF.pure ([], none))).bind fun s =>
        (lazyBitStep coin s).bind fun s' => coin.map fun extra => ((extra, s'.1), s'.2))
      coin (fun out => explainBit coin out.2) Prod.fst
      (fun k => (Nat.iterate (fun d => d.bind fun l => PMF.pure (k :: l)) m (PMF.pure [])).bind
        fun l => coin.map fun extra => (extra, k :: l))
      (fun out => ∀ b ∈ out.1.2, out.2 = some b) := by
  have hstep : ∀ s : List Bool × Option Bool, (∀ b ∈ s.1, s.2 = some b) →
      HiddenCoupling (lazyBitStep coin s) (explainBit coin s.2) (fun s' => explainBit coin s'.2)
        Prod.fst (fun k => PMF.pure (k :: s.1)) (fun s' => ∀ b ∈ s'.1, s'.2 = some b) := by
    rintro ⟨log, none | b⟩ hinv
    · exact ⟨by simp [lazyBitStep, explainBit, PMF.map], fun s' hs' b' hb' => by
        obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hs'
        have hnil : log = [] := List.eq_nil_iff_forall_not_mem.mpr fun x hx => by cases hinv x hx
        subst hnil; simp [List.mem_singleton.mp hb']⟩
    · exact .pure rfl (fun _ hk => by rw [(PMF.mem_support_pure_iff b _).mp hk])
        fun b' hb' => (List.mem_cons.mp hb').elim (by rintro rfl; rfl) (hinv b')
  have hit : HiddenCoupling
      (Nat.iterate (fun d => d.bind (lazyBitStep coin)) m (PMF.pure ([], none)))
      coin (fun s => explainBit coin s.2) Prod.fst
      (fun k => Nat.iterate (fun d => d.bind fun l => PMF.pure (k :: l)) m (PMF.pure []))
      (fun s => ∀ b ∈ s.1, s.2 = some b) := by
    apply HiddenCoupling.iterate
      fun (_ : ℕ) (s : List Bool × Option Bool) => ∀ b ∈ s.1, s.2 = some b
    · rfl
    · exact fun _ _ => rfl
    · simp
    exact fun _ _ s hs => hstep s hs
  apply (hit.congr rfl (fun _ _ => rfl) fun _ _ h => h).bind
  intro s _ hs
  apply HiddenCoupling.bind_pure (f₂ := fun _ l' => coin.map fun extra => (extra, l')) (hstep s hs)
  intro s' _ hs'
  have hc : HiddenCoupling coin (explainBit coin s'.2) (fun _ => explainBit coin s'.2) id
      (fun _ => coin) (fun _ => True) :=
    ⟨by simp only [PMF.map, Function.comp_def]; exact PMF.bind_comm _ _ _, fun _ _ => trivial⟩
  apply hc.map; intro _ _ _
  exact ⟨rfl, fun _ _ => rfl, hs'⟩

end Coupling

section IndependenceAndOptionBind

open Cslib.Probability Cslib.Probability.PMF ProbabilityTheory
open scoped ENNReal

example : IndepFun Prod.fst Prod.snd (PMF.uniformOfFintype (Bool × Bool)).toMeasure ∧
    (PMF.uniformOfFintype (Bool × Bool)).map Prod.snd = PMF.uniformOfFintype Bool :=
  (indepUniform_iff measurable_fst measurable_snd).1
    ⟨by rw [uniformOfFintype_prod_map_fst, PMF.uniformOfFintype_prod]; exact PMF.map_id _⟩

-- Non-additive shift criterion: for uniform `(a, b)` in `ZMod 5 × ZMod 5`, `b + a * a` is
-- uniform and independent of `a`.
example : IndepUniform (PMF.uniformOfFintype (ZMod 5 × ZMod 5)) Prod.fst
    (fun ω : ZMod 5 × ZMod 5 => ω.snd + ω.fst * ω.fst) :=
  IndepUniform.of_shift (fun c => (0, c))
    (fun ω c => by rw [Prod.fst_add, add_zero])
    (fun ω c => by rw [Prod.fst_add, Prod.snd_add, add_zero, add_right_comm])

private theorem half_success (a : Unit) :
    PMF.uniformOfFintype (Option Unit) (some a) =
      (1 / 2 : ℝ≥0∞) * PMF.pure () a := by
  cases a
  norm_num [PMF.uniformOfFintype_apply]

-- Failure accepts while success flips a fair bit: dropping failure would give `1/4`, not `3/4`.
example :
    (((PMF.uniformOfFintype (Option Unit)).bind
      (fun out => out.elim (PMF.pure true) (fun _ => PMF.uniformOfFintype Bool)))
      true).toReal = 3 / 4 := by
  rw [PMF.bind_option_apply_of_some _ (PMF.pure ()) (1 / 2) half_success]
  norm_num only [PMF.uniformOfFintype_apply, Fintype.card_option, Fintype.card_unit,
    Nat.cast_ofNat, Nat.reduceAdd, PMF.pure_apply_self, mul_one, PMF.pure_bind,
    Option.elim_none, Option.elim_some, Fintype.card_bool]
  rw [ENNReal.toReal_add (by simp) (ENNReal.mul_ne_top (by simp) (by simp))]
  norm_num

-- The same successful continuation has mass `1/4` when the failure branch rejects.
example :
    (((PMF.uniformOfFintype (Option Unit)).bind
      (fun out => out.elim (PMF.pure false) (fun _ => PMF.uniformOfFintype Bool)))
      true).toReal = 1 / 4 := by
  rw [PMF.bind_option_apply_of_some _ (PMF.pure ()) (1 / 2) half_success]
  norm_num [PMF.uniformOfFintype_apply, ENNReal.toReal_add]

-- Zero success mass is permitted; the continuation of certain failure remains observable.
example (k : Option Unit → PMF Bool) (b : Bool) :
    ((PMF.pure none).bind k) b = (PMF.pure (none : Option Unit)) none * k none b +
      (0 : ℝ≥0∞) * ((PMF.pure ()).bind (fun a => k (some a))) b :=
  PMF.bind_option_apply_of_some _ _ 0 (by simp) k b

end IndependenceAndOptionBind

end CslibFrontierTests.PMFNorm
