/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits

public import CslibFrontier.Computability.Complexity.Classes.SharpP.Completeness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential

/-!
# Metric reductions and #P-hardness under one-query reductions

A *metric reduction* [Krentel][Krentel1988] from `f : α → Y` to `g : β → Z` is a pair of
polynomial-time functions, a query map `r : α → β` and a recovery map `post : α × Z → Y`, with
`f a = post (a, g (r a))`: one query to `g`, whose answer is post-processed together with the
input. Parsimonious reductions are the metric reductions whose recovery returns the answer
(`ParsimoniousReducible.metricReducible`). The reductions of Valiant's theorem
[Valiant][Valiant1979], [Arora and Barak, Section 9.2][AroraBarak07],
[Goldreich, Section 6.2.1][Goldreich2007Draft] are of this form but are not parsimonious: the
permanent of the matrix built from a formula is a fixed power `c ^ m` times the number of
satisfying assignments, and the integer permanent is recovered from a 0/1 permanent by reduction
modulo a large number.

Both books define #P-completeness by polynomial-time oracle (Cook) reductions. Here
`MetricReducible` and `SharpPMetricHard` keep Krentel's two-function formulation with no built-in
polynomial bound on `(encZ (g (r a))).length`. For polynomially output-length-bounded targets `g`
(in particular every `g ∈ #P`, hence `SharpPMetricComplete`, and polynomially bit-length-bounded
integer problems such as `IntPermanent` under `encIntBin`), a metric reduction is a one-query
polynomial-time oracle (Cook) reduction
(`CslibFrontier.Computability.Complexity.Classes.SharpP.MetricOracle`:
`MetricReducible.polyTimeOracleProgram`, `SharpPMetricComplete.computableInPolyTimeWithOracle`),
weaker than parsimonious hardness (`SharpPHard.sharpPMetricHard`). Without an output-length bound
on `encZ (g (r a))`, exponentially long encoded answers can pad `post`'s runtime (for instance
`id : ℕ → ℕ` under `(encNat, encUnary)`, or `x ↦ 2 ^ (2 ^ x.length)` under `(encBits, encNat)`),
so `SharpPMetricHard` alone implies Cook `#P`-hardness only when `g` has polynomially bounded
encoded outputs. `SharpPMetricHard.computableInPolyTime` remains unconditional because
`ComputableInPolyTime g encB encZ` already enforces polynomial output length.

## Main definitions

* `Cslib.Complexity.MetricReducible`: one-query polynomial-time counting reductions.
* `Cslib.Complexity.SharpPMetricHard`, `Cslib.Complexity.SharpPMetricComplete`.

## Main results

* `Cslib.Complexity.MetricReducible.refl`, `Cslib.Complexity.MetricReducible.trans`.
* `Cslib.Complexity.ParsimoniousReducible.metricReducible`: parsimonious reductions are metric.
* `Cslib.Complexity.SharpPHard.sharpPMetricHard`, `Cslib.Complexity.SharpPMetricHard.trans`.
* `Cslib.Complexity.SharpPMetricHard.computableInPolyTime`: a polynomial-time computable
  #P-hard function puts all of #P in polynomial time.

## References

* [M. Krentel, *The complexity of optimization problems*][Krentel1988]
* [L. Valiant, *The complexity of computing the permanent*][Valiant1979]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, 2007 draft][AroraBarak07]
* [O. Goldreich, *Computational Complexity: A Conceptual Perspective*, 2007 draft]
  [Goldreich2007Draft]
-/

@[expose] public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

variable {α β γ Y Z W : Type}

/-- `f` reduces to `g` by a metric reduction: a polynomial-time query map `r` and a polynomial-time
recovery map `post`, reading the input and the answer of `g`, satisfy `f a = post (a, g (r a))`.
This two-function definition imposes no bound on `(encZ (g (r a))).length`; see
`Cslib.Complexity.MetricReducible.polyTimeOracleProgram` for the one-query Cook-reduction
interpretation when `g` has polynomially bounded encoded outputs. -/
def MetricReducible (encA : α ↪ List Bool) (encB : β ↪ List Bool) (encY : Y ↪ List Bool)
    (encZ : Z ↪ List Bool) (f : α → Y) (g : β → Z) : Prop :=
  ∃ (r : α → β) (post : α × Z → Y), ComputableInPolyTime r encA encB ∧
    ComputableInPolyTime post (encProd encA encZ) encY ∧ ∀ a, f a = post (a, g (r a))

variable {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
  {encY : Y ↪ List Bool} {encZ : Z ↪ List Bool} {encW : W ↪ List Bool}

/-- Every function reduces to itself by a metric reduction. -/
theorem MetricReducible.refl (encA : α ↪ List Bool) (encY : Y ↪ List Bool) (f : α → Y) :
    MetricReducible encA encA encY encY f f :=
  ⟨id, Prod.snd, ComputableInPolyTime.id', by fun_prop, fun _ => rfl⟩

/-- Metric reductions compose: query the second reduction's instance and recover twice. -/
theorem MetricReducible.trans {f : α → Y} {g : β → Z} {h : γ → W}
    (hfg : MetricReducible encA encB encY encZ f g)
    (hgh : MetricReducible encB encC encZ encW g h) :
    MetricReducible encA encC encY encW f h := by
  obtain ⟨r, post, hr, hpost, hfg⟩ := hfg
  obtain ⟨s, post', hs, hpost', hgh⟩ := hgh
  have hinner : ComputableInPolyTime (fun x : α × W => post' (r x.1, x.2))
      (encProd encA encW) encZ := hpost'.comp (by fun_prop)
  refine ⟨s ∘ r, fun x => post (x.1, post' (r x.1, x.2)), hs.comp hr, hpost.comp (by fun_prop), ?_⟩
  exact fun a => by rw [hfg a, hgh (r a)]; rfl

/-- **Parsimonious reductions are metric reductions**, recovering the answer unchanged. -/
theorem ParsimoniousReducible.metricReducible {f : α → ℕ} {g : β → ℕ}
    (h : ParsimoniousReducible encA encB f g) : MetricReducible encA encB encNat encNat f g :=
  let ⟨r, hr, hfg⟩ := h
  ⟨r, Prod.snd, hr, by fun_prop, hfg⟩

/-- `g` is #P-hard under Krentel-style two-function metric reductions: every function in #P, with
any encoding of its instances, reduces to `g` by a metric reduction. The values of `g` are encoded
by `encZ`, so that integer-valued problems such as the integer permanent are included. When
`(encZ (g b)).length` is polynomially bounded in `(encB b).length` (for example under
`SharpPMetricComplete`), this strengthens one-query Cook `#P`-hardness
(`Cslib.Complexity.SharpPMetricComplete.computableInPolyTimeWithOracle`); for targets with
superpolynomial encoded output lengths, `post` can use the answer length as padding. -/
def SharpPMetricHard (encB : β ↪ List Bool) (encZ : Z ↪ List Bool) (g : β → Z) : Prop :=
  HardUnder (fun enc => MetricReducible enc encB encNat encZ) @SharpP g

/-- `g` is in #P and #P-hard under metric reductions. -/
def SharpPMetricComplete (encB : β ↪ List Bool) (g : β → ℕ) : Prop :=
  g ∈ SharpP encB ∧ SharpPMetricHard encB encNat g

/-- Parsimonious #P-hardness implies #P-hardness under metric reductions. -/
theorem SharpPHard.sharpPMetricHard {g : β → ℕ} (hg : SharpPHard encB g) :
    SharpPMetricHard encB encNat g :=
  fun _ _ _ hf => (hg _ _ hf).metricReducible

/-- Parsimonious #P-completeness implies #P-completeness under metric reductions. -/
theorem SharpPComplete.sharpPMetricComplete {g : β → ℕ} (hg : SharpPComplete encB g) :
    SharpPMetricComplete encB g :=
  ⟨hg.1, hg.2.sharpPMetricHard⟩

/-- #P-hardness under metric reductions transfers along a metric reduction. -/
theorem SharpPMetricHard.trans {g : β → Z} {h : γ → W} (hg : SharpPMetricHard encB encZ g)
    (hgh : MetricReducible encB encC encZ encW g h) : SharpPMetricHard encC encW h :=
  fun _ _ _ hf => (hg _ _ hf).trans hgh

/-- If a function that is #P-hard under metric reductions is computable in polynomial time, then
so is every function in #P. -/
theorem SharpPMetricHard.computableInPolyTime {g : β → Z} (hg : SharpPMetricHard encB encZ g)
    (hpoly : ComputableInPolyTime g encB encZ) {enc : α ↪ List Bool} {f : α → ℕ}
    (hf : f ∈ SharpP enc) : ComputableInPolyTime f enc encNat := by
  obtain ⟨r, post, hr, hpost, hfg⟩ := hg _ _ hf
  have hgr : ComputableInPolyTime (fun a => g (r a)) enc encZ := hpoly.comp hr
  rw [show f = fun a => post (a, g (r a)) from funext hfg]
  exact hpost.comp (by fun_prop)

/-! ### Boundary witnesses for output-length padding -/

/-- Positive witness: `id : ℕ → ℕ` under `(encNat, encNat)` admits a metric reduction from
`n ↦ n + 1` via polynomial-time post-processing. -/
private example : MetricReducible encNat encNat encNat encNat (fun n : ℕ => n + 1) id :=
  ⟨id, fun q => q.2 + 1, ComputableInPolyTime.id', by fun_prop, fun _ => rfl⟩

/-- Boundary witness: without a polynomial bound on `(encZ (g (r a))).length`, `id : ℕ → ℕ` under
`(encNat, encUnary)` receives a metric reduction from the non-polynomial-time map `n ↦ 2 ^ n`
(`encUnary → encUnary`) via exponential output-length inflation. -/
private example :
    MetricReducible encUnary encNat encUnary encUnary (fun n : ℕ => 2 ^ n) id ∧
    ¬ ComputableInPolyTime (fun n : ℕ => 2 ^ n) encUnary encUnary := by
  refine ⟨⟨fun n => 2 ^ n, Prod.snd, ComputableInPolyTime.binary_two_pow,
    ComputableInPolyTime.snd encUnary encUnary, fun _ => rfl⟩, fun h => ?_⟩
  obtain ⟨c, d, hcd⟩ := h.polyBounded_length.exists_le
  have hpb : PolynomiallyBounded (fun n : ℕ => c * (n + 1) ^ d) := by fun_prop
  obtain ⟨n, hn⟩ := hpb.eventually_lt_two_pow.exists
  have hle := hcd n
  simp only [encUnary_apply, List.length_replicate] at hle
  omega

/-- Boundary witness: without an output-length bound on `encZ (g (r a))`, `id : ℕ → ℕ` under
`(encNat, encUnary)` is `SharpPMetricHard`, because `r a = 2 ^ p(|encA a|)` pads `post` with
exponential unary input length to brute-force `#P`. -/
private example : SharpPMetricHard encNat encUnary (id : ℕ → ℕ) := by
  intro α encA f hf
  obtain ⟨p, V, hV, hVf⟩ := mem_SharpP.mp hf
  let r : α → ℕ := fun a => 2 ^ p.eval (encA a).length
  let post : α × ℕ → ℕ := fun q =>
    (List.range q.2).countP fun i => V (q.1, Cslib.BitString.lowBits (p.eval (encA q.1).length) i)
  have hr : ComputableInPolyTime r encA encNat :=
    ComputableInPolyTime.binary_two_pow.comp
      ((ComputableInPolyTime.unary_eval p).comp (ComputableInPolyTime.encoding_length encA))
  have hpost : ComputableInPolyTime post (encProd encA encUnary) encNat := by
    have hrange : ComputableInPolyTime (fun q : α × ℕ => List.range q.2)
        (encProd encA encUnary) (encList encNat) :=
      ComputableInPolyTime.range_binary.comp (ComputableInPolyTime.snd encA encUnary)
    have hwidth : ComputableInPolyTime
        (fun z : (α × ℕ) × ℕ => p.eval (encA z.1.1).length)
        (encProd (encProd encA encUnary) encNat) encUnary :=
      (ComputableInPolyTime.unary_eval p).comp
        ((ComputableInPolyTime.encoding_length encA).comp
          ((ComputableInPolyTime.fst encA encUnary).comp
            (ComputableInPolyTime.fst (encProd encA encUnary) encNat)))
    have htest : ComputableInPolyTime
        (fun z : (α × ℕ) × ℕ =>
          V (z.1.1, Cslib.BitString.lowBits (p.eval (encA z.1.1).length) z.2))
        (encProd (encProd encA encUnary) encNat) encBool :=
      hV.comp (((ComputableInPolyTime.fst encA encUnary).comp
        (ComputableInPolyTime.fst (encProd encA encUnary) encNat)).prod
        (ComputableInPolyTime.bitsLow hwidth
          (ComputableInPolyTime.snd (encProd encA encUnary) encNat)))
    exact ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.countPWithInput hrange htest)
  refine ⟨r, post, hr, hpost, fun a => ?_⟩
  rw [hVf a, acceptCount]
  dsimp only [post, r, id_eq]
  rw [List.countP_range_eq_card_filter]
  exact (Finset.card_equiv (Cslib.BitString.equivFin (p.eval (encA a).length)).symm fun j => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Cslib.BitString.lowBits_eq_ofFn_equivFin_symm]).symm

end Cslib.Complexity
