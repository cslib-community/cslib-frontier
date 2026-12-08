/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.ComputedWithin
public import CslibFrontier.Computability.Circuit.Arithmetic.VNP
public import CslibFrontier.Computability.Circuit.Weft
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import CslibFrontier.Foundations.Data.MvPolynomial.Substitution
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Max

/-!
# Parameterized Valiant's Classes (`VFPT` and the `VW`-Hierarchy)

Fixed-parameter analogues of Valiant's algebraic complexity classes, following
[Bläser and Engels, Sections 4 and 6][BlaserEngels2019].

A *parameterized family* of polynomials over a commutative semiring `K` assigns to every input
parameter `n` and complexity parameter `k` a multivariate polynomial `poly n k` in `vars n`
indeterminates. It is a *parameterized p-family* (`ParamPolynomialFamily.IsParamPFamily`,
Definition 4.1) when `vars` is polynomially bounded in `n` and `totalDegree (poly n k)` is
polynomially bounded in `n + k`; it is *degree-parameterized*
(`ParamPolynomialFamily.IsDegreeParameterized`) when `poly n k` is the `t k`-homogeneous component
of a p-family `(p_n)` for a function `t : ℕ → ℕ` of `k` alone.

A two-parameter quantity `f : ℕ → ℕ → ℕ` is *fpt-bounded* (`FptBounded`) when `f n k ≤ a k * b n`
for an arbitrary `a : ℕ → ℕ` (not required to be computable, as Valiant's model is nonuniform) and
a polynomially bounded `b : ℕ → ℕ`. A parameterized p-family belongs to `VFPT K` (Definition 4.7)
when its arithmetic circuit complexity over `arithSignature K` is fpt-bounded, with degree-indexed
subclass `VFPTDeg K`.

The `VW`-hierarchy (`VW K t` and `VWDeg K t`, Definition 4.15) is the algebraic analogue of `#W[t]`:
a parameterized p-family belongs to `VW K t` when it fpt-substitutes into a weight-`k` Boolean sum
`∑_{e ∈ ⟨q n, k⟩} g_n(X, e)` (`weightKBooleanSum`) of a p-family `(g_n)` computed by
polynomial-size, constant-depth unbounded fan-in arithmetic circuits (`unboundedArithSignature K`)
of weft at most `t` (`Cslib.Circuits.Circuit.weft`, charging gates of fan-in strictly greater than
`2`).

Three modeling choices are made explicit:

* **Coefficients.** Bläser and Engels state their definitions over a field; as in
  `CslibFrontier.Computability.Circuit.Arithmetic.VP` and `VNP`, all definitions and structural
  theorems in this file hold over an arbitrary commutative semiring `K`, with circuits evaluated
  formally in `MvPolynomial (Fin n) K`.
* **Reduction index bounds.** In `IsFptProjection` (Definition 4.8) and `IsFptSubstitution`
  (Definition 4.11), the target instance index satisfies `n' ≤ r n * s k` (with `r` polynomially
  bounded) and `k' ≤ t k`, matching the composition step `r' (r n * s k) * s' k'` in the proof of
  transitivity (Lemmas 4.10 and 4.13) when `r'` has a constant term or `k'` depends on `n`. Closure
  of `VFPT`, `VFPTDeg`, and `VW K t` assumes the reduced family already lies in the ambient class
  of parameterized p-families (respectively degree-parameterized families), and `IsVWDegHardProj`
  quantifies over `g ∈ VWDeg K t` (matching Lemma 6.3). Oracle reductions (`fpt-c-reductions`,
  Definition 4.16) are not formalized here.
* **Base level `VFPT = VW[0]`.** Lemma 6.1 holds as an equality in both directions
  (`VFPT_eq_VW_zero`, `VFPTDeg_eq_VWDeg_zero`): inclusion `VFPT K ⊆ VW K 0` uses the substitution
  closure, while `VW K 0 ⊆ VFPT K` observes that a weft-`0` circuit of depth at most `d` has fan-in
  at most `2` at every gate along paths to the output, hence depends on at most `2 ^ d` summation
  variables; grouping `weightKVectors (q n) k` by restriction to those variables expresses each
  weight-`k` sum as a linear combination of at most `2 ^ (2 ^ d)` projections, each of constant
  circuit size.

## Main definitions

* `Cslib.Circuits.Arithmetic.FptBounded`: fpt-bounded two-parameter functions `ℕ → ℕ → ℕ`.
* `Cslib.Circuits.Arithmetic.ParamPolynomialFamily`,
  `Cslib.Circuits.Arithmetic.ParamPolynomialFamily.IsParamPFamily`,
  `Cslib.Circuits.Arithmetic.ParamPolynomialFamily.IsDegreeParameterized`:
  parameterized polynomial families, parameterized p-families, and degree-parameterized families.
* `Cslib.Circuits.Arithmetic.VFPT`, `Cslib.Circuits.Arithmetic.VFPTDeg`: parameterized Valiant
  classes `VFPT` and `VFPT_deg`.
* `Cslib.Circuits.Arithmetic.IsFptProjection`, `Cslib.Circuits.Arithmetic.IsFptSubstitution`:
  fpt-projections and fpt-substitutions between parameterized polynomial families.
* `Cslib.Circuits.Arithmetic.UnboundedArithOp`,
  `Cslib.Circuits.Arithmetic.unboundedArithSignature`,
  `Cslib.Circuits.Arithmetic.unboundedPolynomial`,
  `Cslib.Circuits.Arithmetic.unboundedSize`: unbounded fan-in arithmetic circuits over `K`.
* `Cslib.Circuits.Arithmetic.weightKVectors`, `Cslib.Circuits.Arithmetic.weightKBooleanSum`,
  `Cslib.Circuits.Arithmetic.weightKSumFamily`: sums over Boolean vectors of Hamming weight `k`.
* `Cslib.Circuits.Arithmetic.VW`, `Cslib.Circuits.Arithmetic.VWDeg`,
  `Cslib.Circuits.Arithmetic.IsVWHardSubst`, `Cslib.Circuits.Arithmetic.IsVWCompleteSubst`,
  `Cslib.Circuits.Arithmetic.IsVWDegHardSubst`, `Cslib.Circuits.Arithmetic.IsVWDegCompleteSubst`,
  `Cslib.Circuits.Arithmetic.IsVWDegHardProj`, `Cslib.Circuits.Arithmetic.IsVWDegCompleteProj`:
  the `VW`-hierarchy and hardness/completeness notions.

## Main results

* `Cslib.Circuits.Arithmetic.mem_VFPT_iff_computedWithin`: characterization of `VFPT` via
  `ComputedWithin`.
* `Cslib.Circuits.Arithmetic.VFPT.of_isFptProjection`,
  `Cslib.Circuits.Arithmetic.VFPTDeg.of_isFptProjection`,
  `Cslib.Circuits.Arithmetic.IsFptProjection.trans`: closure and transitivity of fpt-projections
  (Lemmas 4.9 and 4.10).
* `Cslib.Circuits.Arithmetic.VFPT.of_isFptSubstitution`,
  `Cslib.Circuits.Arithmetic.IsFptSubstitution.trans`: closure and transitivity of
  fpt-substitutions (Lemmas 4.12 and 4.13).
* `Cslib.Circuits.Arithmetic.VFPT_eq_VW_zero`,
  `Cslib.Circuits.Arithmetic.VFPTDeg_eq_VWDeg_zero`: `VFPT K = VW K 0` and
  `VFPTDeg K = VWDeg K 0` (Lemma 6.1).
* `Cslib.Circuits.Arithmetic.VW_subset_VW_succ`,
  `Cslib.Circuits.Arithmetic.VWDeg_subset_VWDeg_succ`: monotonicity of the `VW`-hierarchy
  (Lemma 6.2).
* `Cslib.Circuits.Arithmetic.VW_eq_succ_of_complete`,
  `Cslib.Circuits.Arithmetic.VWDeg_eq_succ_of_complete_subst`,
  `Cslib.Circuits.Arithmetic.VWDeg_eq_succ_of_complete_proj`: adjacent-level collapse from
  completeness (Lemma 6.3).

## References

* [M. Bläser and C. Engels, *Parameterized Valiant's Classes*][BlaserEngels2019]
-/

@[expose] public section

namespace Cslib.Circuits.Arithmetic

open MvPolynomial

universe u

/-! ### FPT-bounded functions -/

/-- A two-parameter function `f : ℕ → ℕ → ℕ` is *fpt-bounded* if `f n k ≤ a k * b n` for some
arbitrary `a : ℕ → ℕ` and polynomially bounded `b : ℕ → ℕ`
[Bläser and Engels, Definition 4.7][BlaserEngels2019]. -/
def FptBounded (f : ℕ → ℕ → ℕ) : Prop :=
  ∃ (a b : ℕ → ℕ), PolynomiallyBounded b ∧ ∀ n k, f n k ≤ a k * b n

namespace FptBounded

theorem mono_of_le {f g : ℕ → ℕ → ℕ} (hg : FptBounded g) (h : ∀ n k, f n k ≤ g n k) :
    FptBounded f := by
  obtain ⟨a, b, hb, hgb⟩ := hg
  exact ⟨a, b, hb, fun n k => (h n k).trans (hgb n k)⟩

theorem const (c : ℕ) : FptBounded (fun _ _ => c) :=
  ⟨fun _ => c, fun _ => 1, PolynomiallyBounded.const 1, fun _ _ => by simp⟩

theorem of_poly {b : ℕ → ℕ} (hb : PolynomiallyBounded b) : FptBounded (fun n _ => b n) :=
  ⟨fun _ => 1, b, hb, fun _ _ => by simp⟩

theorem of_param (a : ℕ → ℕ) : FptBounded (fun _ k => a k) :=
  ⟨a, fun _ => 1, PolynomiallyBounded.const 1, fun _ _ => by simp⟩

theorem add {f g : ℕ → ℕ → ℕ} (hf : FptBounded f) (hg : FptBounded g) :
    FptBounded (fun n k => f n k + g n k) := by
  obtain ⟨a₁, b₁, hb₁, h₁⟩ := hf
  obtain ⟨a₂, b₂, hb₂, h₂⟩ := hg
  refine ⟨fun k => a₁ k + a₂ k, fun n => b₁ n + b₂ n, hb₁.add hb₂, fun n k => ?_⟩
  calc f n k + g n k ≤ a₁ k * b₁ n + a₂ k * b₂ n := Nat.add_le_add (h₁ n k) (h₂ n k)
    _ ≤ a₁ k * (b₁ n + b₂ n) + a₂ k * (b₁ n + b₂ n) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
          (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
    _ = (a₁ k + a₂ k) * (b₁ n + b₂ n) := by ring

theorem mul {f g : ℕ → ℕ → ℕ} (hf : FptBounded f) (hg : FptBounded g) :
    FptBounded (fun n k => f n k * g n k) := by
  obtain ⟨a₁, b₁, hb₁, h₁⟩ := hf
  obtain ⟨a₂, b₂, hb₂, h₂⟩ := hg
  refine ⟨fun k => a₁ k * a₂ k, fun n => b₁ n * b₂ n, hb₁.mul hb₂, fun n k => ?_⟩
  calc f n k * g n k ≤ (a₁ k * b₁ n) * (a₂ k * b₂ n) := Nat.mul_le_mul (h₁ n k) (h₂ n k)
    _ = (a₁ k * a₂ k) * (b₁ n * b₂ n) := by ring

theorem pow {f : ℕ → ℕ → ℕ} (hf : FptBounded f) (d : ℕ) :
    FptBounded (fun n k => f n k ^ d) := by
  obtain ⟨a, b, hb, h⟩ := hf
  refine ⟨fun k => a k ^ d, fun n => b n ^ d, hb.pow d, fun n k => ?_⟩
  calc f n k ^ d ≤ (a k * b n) ^ d := Nat.pow_le_pow_left (h n k) d
    _ = a k ^ d * b n ^ d := mul_pow _ _ _

/-- Upper bound of `a j` over `j ≤ t`. -/
private def paramSup (a : ℕ → ℕ) (t : ℕ) : ℕ :=
  (Finset.range (t + 1)).sup a

private theorem le_paramSup (a : ℕ → ℕ) {j t : ℕ} (hj : j ≤ t) : a j ≤ paramSup a t :=
  Finset.le_sup (f := a) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

/-- Upper bound of `f n' k'` over the box `n' ≤ M` and `k' ≤ T`. -/
private def rectSup (f : ℕ → ℕ → ℕ) (M T : ℕ) : ℕ :=
  (Finset.range (T + 1)).sup fun k' => (Finset.range (M + 1)).sup fun n' => f n' k'

private theorem le_rectSup (f : ℕ → ℕ → ℕ) {n' M k' T : ℕ} (hn : n' ≤ M) (hk : k' ≤ T) :
    f n' k' ≤ rectSup f M T := by
  refine le_trans ?_ (Finset.le_sup
    (f := fun j => (Finset.range (M + 1)).sup fun i => f i j)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
  exact Finset.le_sup (f := fun i => f i k') (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))

/-- Any polynomially bounded function evaluated at an fpt-bounded argument is fpt-bounded. -/
theorem poly_comp_fpt {p : ℕ → ℕ} (hp : PolynomiallyBounded p) {m : ℕ → ℕ → ℕ}
    (hm : FptBounded m) : FptBounded (fun n k => p (m n k)) := by
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.1 hp
  obtain ⟨a, b, hb, hmb⟩ := hm
  refine ⟨fun k => c * (a k + 1) ^ d, fun n => (b n + 1) ^ d,
    (hb.add (PolynomiallyBounded.const 1)).pow d, fun n k => ?_⟩
  have h1 : m n k + 1 ≤ (a k + 1) * (b n + 1) := by
    have := hmb n k
    nlinarith
  calc p (m n k) ≤ c * (m n k + 1) ^ d := hcd (m n k)
    _ ≤ c * ((a k + 1) * (b n + 1)) ^ d := Nat.mul_le_mul_left c (Nat.pow_le_pow_left h1 d)
    _ = c * (a k + 1) ^ d * (b n + 1) ^ d := by rw [mul_pow, mul_assoc]

/-- Taking the supremum of an fpt-bounded function over `n' ≤ m n k` and `k' ≤ t k` (with `m`
fpt-bounded) preserves fpt-boundedness. -/
private theorem rectSup_fpt {f : ℕ → ℕ → ℕ} (hf : FptBounded f) {m : ℕ → ℕ → ℕ}
    (hm : FptBounded m) (t : ℕ → ℕ) :
    FptBounded (fun n k => rectSup f (m n k) (t k)) := by
  obtain ⟨a, b, hb, hfab⟩ := hf
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.1 hb
  have hbm : FptBounded (fun n k => c * (m n k + 1) ^ d) :=
    (const c).mul ((hm.add (const 1)).pow d)
  refine ((of_param (fun k => paramSup a (t k))).mul hbm).mono_of_le fun n k => ?_
  refine Finset.sup_le fun k' hk' => Finset.sup_le fun n' hn' => ?_
  have hk'le : k' ≤ t k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk')
  have hn'le : n' ≤ m n k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn')
  calc f n' k' ≤ a k' * b n' := hfab n' k'
    _ ≤ paramSup a (t k) * (c * (n' + 1) ^ d) :=
        Nat.mul_le_mul (le_paramSup a hk'le) (hcd n')
    _ ≤ paramSup a (t k) * (c * (m n k + 1) ^ d) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) d))

/-- A pointwise bound `f n k ≤ g n' k'` with `n' ≤ m n k` and `k' ≤ t k` preserves
fpt-boundedness. -/
private theorem comp_pointwise {g : ℕ → ℕ → ℕ} (hg : FptBounded g) {m : ℕ → ℕ → ℕ}
    (hm : FptBounded m) {t : ℕ → ℕ} {f : ℕ → ℕ → ℕ}
    (h : ∀ n k, ∃ n' ≤ m n k, ∃ k' ≤ t k, f n k ≤ g n' k') :
    FptBounded f := by
  refine (hg.rectSup_fpt hm t).mono_of_le fun n k => ?_
  obtain ⟨n', hn', k', hk', hle⟩ := h n k
  exact hle.trans (le_rectSup g hn' hk')

/-- A polynomially bounded function of `n + k` is fpt-bounded. -/
theorem of_poly_add {p : ℕ → ℕ} (hp : PolynomiallyBounded p) :
    FptBounded (fun n k => p (n + k)) :=
  poly_comp_fpt hp ((of_poly PolynomiallyBounded.id).add (of_param id))

/-- A function bounded by `a k * b n` with `b` p-bounded is bounded by `r n * s k` with `r`
p-bounded. -/
private theorem exists_poly_mul {f : ℕ → ℕ → ℕ} (hf : FptBounded f) :
    ∃ (r s : ℕ → ℕ), PolynomiallyBounded r ∧ ∀ n k, f n k ≤ r n * s k := by
  obtain ⟨a, b, hb, h⟩ := hf
  exact ⟨b, a, hb, fun n k => (h n k).trans_eq (mul_comm _ _)⟩

end FptBounded

/-! ### Parameterized polynomial families -/

/-- A *parameterized family* of multivariate polynomials over `K`: for each input size `n` and
parameter `k`, a polynomial `poly n k` in `vars n` variables
[Bläser and Engels, Definition 4.1][BlaserEngels2019]. -/
structure ParamPolynomialFamily (K : Type u) [CommSemiring K] where
  /-- Number of variables at input index `n`. -/
  vars : ℕ → ℕ
  /-- The `(n, k)`-th polynomial in `vars n` variables. -/
  poly : ∀ n, ℕ → MvPolynomial (Fin (vars n)) K

namespace ParamPolynomialFamily

variable {K : Type u} [CommSemiring K]

/-- A parameterized family is a *parameterized p-family* if the number of variables is polynomially
bounded in `n` and the total degree is polynomially bounded in `n + k`
[Bläser and Engels, Definition 4.1][BlaserEngels2019]. -/
def IsParamPFamily (f : ParamPolynomialFamily K) : Prop :=
  PolynomiallyBounded f.vars ∧
    ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧ ∀ n k, (f.poly n k).totalDegree ≤ p (n + k)

/-- A parameterized family is *degree-parameterized* if `f.poly n k` is the `t k`-homogeneous
component of a p-family `(p_n)` for some `t : ℕ → ℕ` depending solely on `k`
[Bläser and Engels, Section 4][BlaserEngels2019]. -/
def IsDegreeParameterized (f : ParamPolynomialFamily K) : Prop :=
  ∃ (p : ∀ n, MvPolynomial (Fin (f.vars n)) K) (t : ℕ → ℕ),
    (⟨f.vars, p⟩ : PolynomialFamily K).IsPFamily ∧
    ∀ n k, f.poly n k = (p n).homogeneousComponent (t k)

/-- Every degree-parameterized family is a parameterized p-family. -/
theorem IsDegreeParameterized.isParamPFamily {f : ParamPolynomialFamily K}
    (hf : f.IsDegreeParameterized) : f.IsParamPFamily := by
  obtain ⟨p, t, ⟨hvars, hdeg⟩, hfeq⟩ := hf
  refine ⟨hvars, fun m => (Finset.range (m + 1)).sup fun n => (p n).totalDegree, ?_, ?_⟩
  · obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.1 hdeg
    refine PolynomiallyBounded.of_forall_le c d fun m => Finset.sup_le fun n hn => ?_
    have hnm : n ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    exact (hcd n).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d))
  · intro n k
    rw [hfeq n k]
    have hle : ((p n).homogeneousComponent (t k)).totalDegree ≤ (p n).totalDegree := by
      refine Finset.sup_le fun s hs => le_totalDegree ?_
      rw [mem_support_iff, coeff_homogeneousComponent] at hs
      split_ifs at hs
      · exact mem_support_iff.mpr hs
      · exact (hs rfl).elim
    exact hle.trans (FptBounded.le_paramSup (fun i => (p i).totalDegree) (Nat.le_add_right n k))

end ParamPolynomialFamily

/-! ### The classes `VFPT` and `VFPT_deg` -/

section VFPT

variable {K : Type u} [CommSemiring K]

/-- `VFPT K` consists of all parameterized p-families over `K` computed by arithmetic circuits of
fpt-bounded size [Bläser and Engels, Definition 4.7][BlaserEngels2019]. -/
def VFPT (K : Type u) [CommSemiring K] : Set (ParamPolynomialFamily K) :=
  {f | f.IsParamPFamily ∧
    ∃ c : ∀ n, ℕ → Circuit (arithSignature K) (f.vars n) 1,
      FptBounded (fun n k => (c n k).size) ∧
      ∀ n k, (c n k).polynomial 0 = f.poly n k}

/-- `VFPTDeg K` is the subclass of `VFPT K` of degree-parameterized families
[Bläser and Engels, Definition 4.7][BlaserEngels2019]. -/
def VFPTDeg (K : Type u) [CommSemiring K] : Set (ParamPolynomialFamily K) :=
  {f | f ∈ VFPT K ∧ f.IsDegreeParameterized}

/-- Characterization of `VFPT` via `ComputedWithin` (the parameterized counterpart of
`Cslib.Circuits.Arithmetic.mem_VP_iff`). -/
theorem mem_VFPT_iff_computedWithin {f : ParamPolynomialFamily K} :
    f ∈ VFPT K ↔ f.IsParamPFamily ∧
      ∃ b : ℕ → ℕ → ℕ, FptBounded b ∧ ∀ n k, ComputedWithin (f.poly n k) (b n k) := by
  constructor
  · rintro ⟨hf, c, hc, hcf⟩
    refine ⟨hf, fun n k => f.vars n + (c n k).size, (FptBounded.of_poly hf.1).add hc,
      fun n k => ⟨f.vars n, id, c n k, le_rfl, by rw [rename_id, AlgHom.id_apply, hcf]⟩⟩
  · rintro ⟨hf, b, hb, h⟩
    choose m x c hs hc using h
    refine ⟨hf, fun n k => (c n k).mapInputs (x n k),
      hb.mono_of_le fun n k => (Nat.le_add_left _ _).trans (hs n k), fun n k => ?_⟩
    rw [Circuit.polynomial, Circuit.eval_mapInputs, ← Circuit.rename_polynomial, hc]

end VFPT

/-! ### FPT-projections and FPT-substitutions -/

section Reductions

variable {K : Type u} [CommSemiring K]

/-- An *fpt-projection* (`f ≤_p^{fpt} g`): for every `n, k`, `f.poly n k` is a projection of
`g.poly n' k'` for some `n' ≤ r n * s k` and `k' ≤ t k` with `r` polynomially bounded
[Bläser and Engels, Definition 4.8][BlaserEngels2019]. -/
def IsFptProjection (f g : ParamPolynomialFamily K) : Prop :=
  ∃ (r s t : ℕ → ℕ), PolynomiallyBounded r ∧
    ∀ n k, ∃ n' ≤ r n * s k, ∃ k' ≤ t k, IsProjection (f.poly n k) (g.poly n' k')

/-- An *fpt-substitution* (`f ≤_s^{fpt} g`): for every `n, k`, `f.poly n k` is obtained from
`g.poly n' k'` (with `n' ≤ r n * s k`, `k' ≤ t k`, and `r` polynomially bounded) by substituting
polynomials whose degrees and circuit sizes are fpt-bounded
[Bläser and Engels, Definition 4.11][BlaserEngels2019]. -/
def IsFptSubstitution (f g : ParamPolynomialFamily K) : Prop :=
  ∃ (r s t : ℕ → ℕ) (bDeg bSize : ℕ → ℕ → ℕ),
    PolynomiallyBounded r ∧ FptBounded bDeg ∧ FptBounded bSize ∧
    ∀ n k, ∃ n' ≤ r n * s k, ∃ k' ≤ t k,
      ∃ h : Fin (g.vars n') → MvPolynomial (Fin (f.vars n)) K,
        aeval h (g.poly n' k') = f.poly n k ∧
        (∀ i, (h i).totalDegree ≤ bDeg n k) ∧
        (∀ i, ∃ c : Circuit (arithSignature K) (f.vars n) 1,
          c.polynomial 0 = h i ∧ c.size ≤ bSize n k)

end Reductions

/-! ### Unbounded fan-in arithmetic circuits and the `VW[t]` hierarchy -/

section VW

variable {K : Type u} [CommSemiring K]

/-- Operations of an unbounded fan-in arithmetic circuit over `K`: arbitrary fan-in sums and
products together with scalar constants [Bläser and Engels, Section 4][BlaserEngels2019]. -/
inductive UnboundedArithOp (K : Type u) : Type u
  | add (arity : ℕ)
  | mul (arity : ℕ)
  | const (a : K)

/-- Arity of an unbounded fan-in arithmetic operation. -/
abbrev UnboundedArithOp.arity : UnboundedArithOp K → ℕ
  | .add m => m
  | .mul m => m
  | .const _ => 0

/-- Signature of unbounded fan-in arithmetic circuits over `K`. -/
abbrev unboundedArithSignature (K : Type u) : Signature.{u} where
  Op := UnboundedArithOp K
  Arity := UnboundedArithOp.arity

/-- Interpretation of unbounded fan-in arithmetic operations in a commutative semiring `R`. -/
def unboundedArithInterpWith {R : Type*} [CommSemiring R] (constant : K → R) :
    Interpretation (unboundedArithSignature K) R
  | .add _, x => ∑ i, x i
  | .mul _, x => ∏ i, x i
  | .const a, _ => constant a

/-- Formal polynomial computed at output `j` of an unbounded fan-in arithmetic circuit. -/
noncomputable def unboundedPolynomial {n m : ℕ}
    (c : Circuit (unboundedArithSignature K) n m) (j : Fin m) : MvPolynomial (Fin n) K :=
  c.eval (unboundedArithInterpWith (K := K) C) X j

/-- Total gate-plus-wire size of an unbounded fan-in arithmetic circuit, charging `arity + 1` for
each gate so that arbitrary fan-in is accounted for. -/
def unboundedSize {n m : ℕ} (c : Circuit (unboundedArithSignature K) n m) : ℕ :=
  ∑ idx : Fin c.size, ((c.program.lines idx).op.arity + 1)

/-- The set `⟨q, k⟩` of Boolean vectors of length `q` with Hamming weight `k`. -/
def weightKVectors (q k : ℕ) : Finset (Fin q → Bool) :=
  Finset.univ.filter fun e => (Finset.univ.filter fun i => e i = true).card = k

/-- The weight-`k` Boolean sum `∑_{e ∈ ⟨q, k⟩} P(X, e)` over Boolean assignments of Hamming weight
`k` [Bläser and Engels, Definition 4.15][BlaserEngels2019]. -/
noncomputable def weightKBooleanSum {n : ℕ} (q k : ℕ)
    (P : MvPolynomial (Fin (n + q)) K) : MvPolynomial (Fin n) K :=
  ∑ e ∈ weightKVectors q k, projection (booleanAssignment e) P

/-- A weight-`k` Boolean sum has no larger degree than the summed polynomial. -/
theorem totalDegree_weightKBooleanSum_le {n q k : ℕ} (P : MvPolynomial (Fin (n + q)) K) :
    (weightKBooleanSum q k P).totalDegree ≤ P.totalDegree :=
  totalDegree_finsetSum_le fun _ _ => totalDegree_projection_le _ _

/-- The parameterized family of weight-`k` Boolean sums of a polynomial sequence
`g n ∈ K[X_1, …, X_{p n}, Y_1, …, Y_{q n}]`. -/
noncomputable def weightKSumFamily (p q : ℕ → ℕ)
    (g : ∀ n, MvPolynomial (Fin (p n + q n)) K) : ParamPolynomialFamily K where
  vars := p
  poly n k := weightKBooleanSum (q n) k (g n)

/-- `weightKSumFamily` of a polynomial sequence with polynomially bounded variable count and degree
is a parameterized p-family. -/
theorem weightKSumFamily_isParamPFamily {p q : ℕ → ℕ}
    {g : ∀ n, MvPolynomial (Fin (p n + q n)) K}
    (hp : PolynomiallyBounded p)
    (hgDeg : PolynomiallyBounded fun n => (g n).totalDegree) :
    (weightKSumFamily p q g).IsParamPFamily := by
  obtain ⟨a, e, hae⟩ := polynomiallyBounded_iff_le.1 hgDeg
  refine ⟨hp, fun m => a * (m + 1) ^ e, PolynomiallyBounded.of_forall_le a e fun _ => le_rfl,
    fun n k => ?_⟩
  exact (totalDegree_weightKBooleanSum_le (g n)).trans
    ((hae n).trans (Nat.mul_le_mul_left a (Nat.pow_le_pow_left (by omega) e)))

/-- The class `VW[t]` over `K`: parameterized p-families that fpt-substitute into the weight-`k`
Boolean sum of a p-family computed by constant-depth, weft-`≤ t`, polynomial-size unbounded fan-in
arithmetic circuits [Bläser and Engels, Definition 4.15][BlaserEngels2019]. -/
def VW (K : Type u) [CommSemiring K] (t : ℕ) : Set (ParamPolynomialFamily K) :=
  {f | f.IsParamPFamily ∧
    ∃ (p q : ℕ → ℕ) (d : ℕ)
      (c : ∀ n, Circuit (unboundedArithSignature K) (p n + q n) 1),
      PolynomiallyBounded p ∧
      PolynomiallyBounded q ∧
      PolynomiallyBounded (fun n => unboundedSize (c n)) ∧
      PolynomiallyBounded (fun n => (unboundedPolynomial (c n) 0).totalDegree) ∧
      (∀ n, (c n).depth ≤ d) ∧
      (∀ n, (c n).weft ≤ t) ∧
      IsFptSubstitution f (weightKSumFamily p q fun n => unboundedPolynomial (c n) 0)}

/-- `VWDeg K t` is the subclass of `VW K t` of degree-parameterized families
[Bläser and Engels, Definition 4.15][BlaserEngels2019]. -/
def VWDeg (K : Type u) [CommSemiring K] (t : ℕ) : Set (ParamPolynomialFamily K) :=
  {f | f ∈ VW K t ∧ f.IsDegreeParameterized}

/-! ### Hardness and completeness definitions -/

/-- `VW[t]`-hardness under fpt-substitutions [Bläser and Engels, Section 6][BlaserEngels2019]. -/
def IsVWHardSubst (t : ℕ) (f : ParamPolynomialFamily K) : Prop :=
  ∀ g ∈ VW K t, IsFptSubstitution g f

/-- `VW[t]`-completeness under fpt-substitutions
[Bläser and Engels, Section 6][BlaserEngels2019]. -/
def IsVWCompleteSubst (t : ℕ) (f : ParamPolynomialFamily K) : Prop :=
  f ∈ VW K t ∧ IsVWHardSubst t f

/-- `VW_deg[t]`-hardness under fpt-substitutions
[Bläser and Engels, Section 6][BlaserEngels2019]. -/
def IsVWDegHardSubst (t : ℕ) (f : ParamPolynomialFamily K) : Prop :=
  ∀ g ∈ VWDeg K t, IsFptSubstitution g f

/-- `VW_deg[t]`-completeness under fpt-substitutions
[Bläser and Engels, Section 6][BlaserEngels2019]. -/
def IsVWDegCompleteSubst (t : ℕ) (f : ParamPolynomialFamily K) : Prop :=
  f ∈ VWDeg K t ∧ IsVWDegHardSubst t f

/-- `VW_deg[t]`-hardness under fpt-projections [Bläser and Engels, Section 6][BlaserEngels2019]. -/
def IsVWDegHardProj (t : ℕ) (f : ParamPolynomialFamily K) : Prop :=
  ∀ g ∈ VWDeg K t, IsFptProjection g f

/-- `VW_deg[t]`-completeness under fpt-projections
[Bläser and Engels, Section 6][BlaserEngels2019]. -/
def IsVWDegCompleteProj (t : ℕ) (f : ParamPolynomialFamily K) : Prop :=
  f ∈ VWDeg K t ∧ IsVWDegHardProj t f

end VW

/-! ### Closure and transitivity of FPT-projections and FPT-substitutions -/

section ClosureProperties

variable {K : Type u} [CommSemiring K]

/-- Composing a circuit `c` with `m` single-output circuits `hs` evaluates `c`'s polynomial at the
polynomials computed by `hs`. -/
private theorem polynomial_comp_pi {m n p : ℕ} (c : Circuit (arithSignature K) m p)
    (hs : Fin m → Circuit (arithSignature K) n 1) (j : Fin p) :
    (c.comp (Circuit.pi hs)).polynomial j =
      aeval (fun i => (hs i).polynomial 0) (c.polynomial j) := by
  rw [Circuit.aeval_polynomial_mvPolynomial, Circuit.polynomial, Circuit.eval_comp]
  congr 1 with i : 1
  simp [Circuit.eval_pi, Circuit.polynomial]

/-- **[Bläser and Engels, Lemma 4.9][BlaserEngels2019]:** if `f ∈ VFPT K` and a parameterized
p-family `g` satisfies `g ≤_p^{fpt} f`, then `g ∈ VFPT K`. -/
theorem VFPT.of_isFptProjection {f g : ParamPolynomialFamily K} (hf : f ∈ VFPT K)
    (hg : g.IsParamPFamily) (hgf : IsFptProjection g f) : g ∈ VFPT K := by
  obtain ⟨⟨hfvars, _⟩, cf, hcfSize, hcfPoly⟩ := hf
  obtain ⟨r, s, t, hr, hproj⟩ := hgf
  have hspec : ∀ n k, ∃ c : Circuit (arithSignature K) (g.vars n) 1,
      c.polynomial 0 = g.poly n k ∧
      ∃ n' ≤ r n * s k, ∃ k' ≤ t k, c.size ≤ f.vars n' + (cf n' k').size := by
    intro n k
    obtain ⟨n', hn', k', hk', ρ, hρ⟩ := hproj n k
    refine ⟨(cf n' k').comp (projectionCircuit ρ), ?_, n', hn', k', hk', ?_⟩
    · rw [polynomial_comp_projectionCircuit, hcfPoly, hρ]
    · rw [Circuit.size_comp]
      exact Nat.add_le_add_right (size_projectionCircuit_le ρ) _
  choose cg hcgPoly hcgBound using hspec
  refine ⟨hg, cg, ?_, hcgPoly⟩
  exact ((FptBounded.of_poly hfvars).add hcfSize).comp_pointwise
    ((FptBounded.of_poly hr).mul (FptBounded.of_param s)) hcgBound

/-- **[Bläser and Engels, Lemma 4.9][BlaserEngels2019]:** if `f ∈ VFPTDeg K` and a
degree-parameterized family `g` satisfies `g ≤_p^{fpt} f`, then `g ∈ VFPTDeg K`. -/
theorem VFPTDeg.of_isFptProjection {f g : ParamPolynomialFamily K} (hf : f ∈ VFPTDeg K)
    (hg : g.IsDegreeParameterized) (hgf : IsFptProjection g f) : g ∈ VFPTDeg K :=
  ⟨VFPT.of_isFptProjection hf.1 hg.isParamPFamily hgf, hg⟩

/-- Reflexivity of fpt-projections. -/
theorem IsFptProjection.refl (f : ParamPolynomialFamily K) : IsFptProjection f f :=
  ⟨fun n => n, fun _ => 1, id, PolynomiallyBounded.id,
    fun n k => ⟨n, by simp, k, le_rfl, IsProjection.refl _⟩⟩

/-- **[Bläser and Engels, Lemma 4.10][BlaserEngels2019]:** transitivity of fpt-projections. -/
theorem IsFptProjection.trans {f g h : ParamPolynomialFamily K}
    (hfg : IsFptProjection f g) (hgh : IsFptProjection g h) : IsFptProjection f h := by
  obtain ⟨r₁, s₁, t₁, hr₁, h₁⟩ := hfg
  obtain ⟨r₂, s₂, t₂, hr₂, h₂⟩ := hgh
  have hbound : FptBounded (fun n k =>
      FptBounded.rectSup (fun n' k' => r₂ n' * s₂ k') (r₁ n * s₁ k) (t₁ k)) :=
    ((FptBounded.of_poly hr₂).mul (FptBounded.of_param s₂)).rectSup_fpt
      ((FptBounded.of_poly hr₁).mul (FptBounded.of_param s₁)) t₁
  obtain ⟨r, s, hr, hrs⟩ := hbound.exists_poly_mul
  refine ⟨r, s, fun k => FptBounded.paramSup t₂ (t₁ k), hr, fun n k => ?_⟩
  obtain ⟨n₁, hn₁, k₁, hk₁, hp₁⟩ := h₁ n k
  obtain ⟨n₂, hn₂, k₂, hk₂, hp₂⟩ := h₂ n₁ k₁
  refine ⟨n₂, ?_, k₂, hk₂.trans (FptBounded.le_paramSup t₂ hk₁), hp₁.trans hp₂⟩
  exact hn₂.trans
    ((FptBounded.le_rectSup (fun n' k' => r₂ n' * s₂ k') hn₁ hk₁).trans (hrs n k))

/-- **[Bläser and Engels, Lemma 4.12][BlaserEngels2019]:** if `f ∈ VFPT K` and a parameterized
p-family `g` satisfies `g ≤_s^{fpt} f`, then `g ∈ VFPT K`. -/
theorem VFPT.of_isFptSubstitution {f g : ParamPolynomialFamily K} (hf : f ∈ VFPT K)
    (hg : g.IsParamPFamily) (hgf : IsFptSubstitution g f) : g ∈ VFPT K := by
  obtain ⟨⟨hfvars, _⟩, cf, hcfSize, hcfPoly⟩ := hf
  obtain ⟨r, s, t, _, bSize, hr, _, hbSize, hsubst⟩ := hgf
  have hspec : ∀ n k, ∃ c : Circuit (arithSignature K) (g.vars n) 1,
      c.polynomial 0 = g.poly n k ∧
      ∃ n' ≤ r n * s k, ∃ k' ≤ t k, c.size ≤ f.vars n' * bSize n k + (cf n' k').size := by
    intro n k
    obtain ⟨n', hn', k', hk', h, hheq, _, hcirc⟩ := hsubst n k
    choose ch hchPoly hchSize using hcirc
    refine ⟨(cf n' k').comp (Circuit.pi ch), ?_, n', hn', k', hk', ?_⟩
    · rw [polynomial_comp_pi, hcfPoly, show (fun i => (ch i).polynomial 0) = h from funext hchPoly,
        hheq]
    · rw [Circuit.size_comp, Circuit.size_pi]
      refine Nat.add_le_add ?_ le_rfl
      calc ∑ i : Fin (f.vars n'), (ch i).size
          ≤ ∑ _i : Fin (f.vars n'), bSize n k := Finset.sum_le_sum fun i _ => hchSize i
        _ = f.vars n' * bSize n k := by simp
  choose cg hcgPoly hcgBound using hspec
  refine ⟨hg, cg, ?_, hcgPoly⟩
  have hM : FptBounded (fun n k => r n * s k) :=
    (FptBounded.of_poly hr).mul (FptBounded.of_param s)
  have hvarsSup : FptBounded (fun n k => FptBounded.paramSup f.vars (r n * s k)) :=
    ((FptBounded.of_poly hfvars).rectSup_fpt hM (fun _ => 0)).mono_of_le fun n k =>
      FptBounded.le_paramSup (fun _ => FptBounded.paramSup f.vars (r n * s k)) le_rfl
  have hcfSup : FptBounded (fun n k =>
      FptBounded.rectSup (fun n' k' => (cf n' k').size) (r n * s k) (t k)) :=
    hcfSize.rectSup_fpt hM t
  refine ((hvarsSup.mul hbSize).add hcfSup).mono_of_le fun n k => ?_
  obtain ⟨n', hn', k', hk', hle⟩ := hcgBound n k
  refine hle.trans (Nat.add_le_add
    (Nat.mul_le_mul_right _ (FptBounded.le_paramSup f.vars hn'))
    (FptBounded.le_rectSup (fun i j => (cf i j).size) hn' hk'))

/-- Reflexivity of fpt-substitutions. -/
theorem IsFptSubstitution.refl (f : ParamPolynomialFamily K) : IsFptSubstitution f f :=
  ⟨fun n => n, fun _ => 1, id, fun _ _ => 1, fun _ _ => 0,
    PolynomiallyBounded.id, FptBounded.const 1, FptBounded.const 0, fun n k =>
      ⟨n, by simp, k, le_rfl, X, aeval_X_left_apply _,
        fun i => totalDegree_X_le i,
        fun i => ⟨Circuit.wiring _ (fun _ => i), by simp [Circuit.polynomial], by simp⟩⟩⟩

/-- Every fpt-projection is an fpt-substitution. -/
theorem IsFptProjection.to_isFptSubstitution {f g : ParamPolynomialFamily K}
    (h : IsFptProjection f g) : IsFptSubstitution f g := by
  obtain ⟨r, s, t, hr, hproj⟩ := h
  refine ⟨r, s, t, fun _ _ => 1, fun _ _ => 1, hr,
    FptBounded.const 1, FptBounded.const 1, fun n k => ?_⟩
  obtain ⟨n', hn', k', hk', ρ, hρ⟩ := hproj n k
  refine ⟨n', hn', k', hk', fun i => Sum.elim X C (ρ i), hρ, fun i => ?_, fun i => ?_⟩
  · rcases hρi : ρ i with j | a
    · simpa [hρi] using totalDegree_X_le (R := K) j
    · simp [hρi, totalDegree_C]
  · rcases hρi : ρ i with j | a
    · exact ⟨Circuit.wiring _ (fun _ => j), by simp [Circuit.polynomial, hρi], by simp⟩
    · exact ⟨Circuit.oneGate (.const a) Fin.elim0,
        by simp [Circuit.polynomial, hρi], le_rfl⟩

/-- **[Bläser and Engels, Lemma 4.13][BlaserEngels2019]:** transitivity of fpt-substitutions,
given that the intermediate family `g` has polynomially bounded variable count. -/
theorem IsFptSubstitution.trans {f g h : ParamPolynomialFamily K}
    (hgvars : PolynomiallyBounded g.vars)
    (hfg : IsFptSubstitution f g) (hgh : IsFptSubstitution g h) : IsFptSubstitution f h := by
  obtain ⟨r₁, s₁, t₁, bDeg₁, bSize₁, hr₁, hbDeg₁, hbSize₁, h₁⟩ := hfg
  obtain ⟨r₂, s₂, t₂, bDeg₂, bSize₂, hr₂, hbDeg₂, hbSize₂, h₂⟩ := hgh
  have hM : FptBounded (fun n k => r₁ n * s₁ k) :=
    (FptBounded.of_poly hr₁).mul (FptBounded.of_param s₁)
  obtain ⟨r, s, hr, hrs⟩ :=
    (((FptBounded.of_poly hr₂).mul (FptBounded.of_param s₂)).rectSup_fpt hM t₁).exists_poly_mul
  let bDeg₂' : ℕ → ℕ → ℕ := fun n k => FptBounded.rectSup bDeg₂ (r₁ n * s₁ k) (t₁ k)
  let bSize₂' : ℕ → ℕ → ℕ := fun n k => FptBounded.rectSup bSize₂ (r₁ n * s₁ k) (t₁ k)
  let bVars' : ℕ → ℕ → ℕ := fun n k => FptBounded.paramSup g.vars (r₁ n * s₁ k)
  have hbVars' : FptBounded bVars' :=
    ((FptBounded.of_poly hgvars).rectSup_fpt hM (fun _ => 0)).mono_of_le fun n k =>
      FptBounded.le_paramSup (fun _ => bVars' n k) le_rfl
  refine ⟨r, s, fun k => FptBounded.paramSup t₂ (t₁ k),
    fun n k => bDeg₂' n k * bDeg₁ n k,
    fun n k => bVars' n k * bSize₁ n k + bSize₂' n k,
    hr, (hbDeg₂.rectSup_fpt hM t₁).mul hbDeg₁,
    (hbVars'.mul hbSize₁).add (hbSize₂.rectSup_fpt hM t₁), fun n k => ?_⟩
  obtain ⟨n₁, hn₁, k₁, hk₁, u, huEq, huDeg, huCirc⟩ := h₁ n k
  obtain ⟨n₂, hn₂, k₂, hk₂, v, hvEq, hvDeg, hvCirc⟩ := h₂ n₁ k₁
  choose cu hcuPoly hcuSize using huCirc
  choose cv hcvPoly hcvSize using hvCirc
  refine ⟨n₂, hn₂.trans ((FptBounded.le_rectSup (fun i j => r₂ i * s₂ j) hn₁ hk₁).trans (hrs n k)),
    k₂, hk₂.trans (FptBounded.le_paramSup t₂ hk₁),
    fun i => aeval u (v i), ?_, fun i => ?_, fun i => ?_⟩
  · have hcomp : aeval (fun i => aeval u (v i)) (h.poly n₂ k₂) =
        aeval u (aeval v (h.poly n₂ k₂)) := by
      change (aeval (fun i => aeval u (v i))) (h.poly n₂ k₂) =
        ((aeval u).comp (aeval v)) (h.poly n₂ k₂)
      congr 1
      exact algHom_ext fun i => by simp
    rw [hcomp, hvEq, huEq]
  · exact (totalDegree_aeval_le_mul huDeg (v i)).trans
      (Nat.mul_le_mul_right _ ((hvDeg i).trans (FptBounded.le_rectSup bDeg₂ hn₁ hk₁)))
  · refine ⟨(cv i).comp (Circuit.pi cu), ?_, ?_⟩
    · rw [polynomial_comp_pi, hcvPoly i,
        show (fun j => (cu j).polynomial 0) = u from funext hcuPoly]
    · rw [Circuit.size_comp, Circuit.size_pi]
      refine Nat.add_le_add ?_ ((hcvSize i).trans (FptBounded.le_rectSup bSize₂ hn₁ hk₁))
      calc ∑ j : Fin (g.vars n₁), (cu j).size
          ≤ ∑ _j : Fin (g.vars n₁), bSize₁ n k := Finset.sum_le_sum fun j _ => hcuSize j
        _ = g.vars n₁ * bSize₁ n k := by simp
        _ ≤ bVars' n k * bSize₁ n k :=
            Nat.mul_le_mul_right _ (FptBounded.le_paramSup g.vars hn₁)

/-! ### Base level `VFPT = VW[0]` and hierarchy properties -/

/-- Every family in `VFPT K` belongs to `VW K 0`. -/
private theorem VFPT_subset_VW_zero : VFPT K ⊆ VW K 0 := by
  rintro f ⟨hfP, cf, hcfSize, hcfPoly⟩
  refine ⟨hfP, fun _ => 1, fun _ => 0, 0, fun _ => Circuit.wiring _ (fun _ => 0),
    PolynomiallyBounded.const 1, PolynomiallyBounded.const 0,
    (PolynomiallyBounded.const 0).mono_of_le (fun _ => by simp [unboundedSize]),
    (PolynomiallyBounded.const 1).mono_of_le (fun _ => by
      simpa [unboundedPolynomial] using totalDegree_X_le (R := K) (0 : Fin 1)),
    fun _ => by simp, fun _ => by simp [Circuit.weft], ?_⟩
  have hdegFpt : FptBounded (fun n k => (f.poly n k).totalDegree) := by
    obtain ⟨_, p, hp, hfp⟩ := hfP
    exact (FptBounded.of_poly_add hp).mono_of_le hfp
  refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun n k => (f.poly n k).totalDegree,
    fun n k => (cf n k).size, PolynomiallyBounded.const 0, hdegFpt, hcfSize, fun n k => ?_⟩
  refine ⟨0, le_rfl, 0, le_rfl, fun _ => f.poly n k, ?_, fun _ => le_rfl,
    fun _ => ⟨cf n k, hcfPoly n k, le_rfl⟩⟩
  change aeval (fun _ : Fin 1 => f.poly n k) (weightKBooleanSum 0 0 (X 0)) = f.poly n k
  have hw : weightKVectors 0 0 = Finset.univ := by
    ext e
    simp [weightKVectors]
  have hsum : weightKBooleanSum (K := K) (n := 1) 0 0 (X 0) = X 0 := by
    rw [weightKBooleanSum, hw, Fintype.sum_unique, projection_X,
      show (0 : Fin (1 + 0)) = Fin.castAdd 0 (0 : Fin 1) from rfl,
      booleanAssignment, Fin.append_left]
    rfl
  rw [hsum, aeval_X]

/-- Boolean projection commutes with every unbounded fan-in arithmetic gate operation. -/
private theorem projection_unboundedArithInterpWith_congr {m q : ℕ}
    (e₁ e₂ : Fin q → Bool) (op : UnboundedArithOp K)
    (args : Fin op.arity → MvPolynomial (Fin (m + q)) K)
    (h : ∀ a, projection (booleanAssignment e₁) (args a) =
      projection (booleanAssignment e₂) (args a)) :
    projection (booleanAssignment e₁) (unboundedArithInterpWith (K := K) C op args) =
      projection (booleanAssignment e₂) (unboundedArithInterpWith (K := K) C op args) := by
  cases op with
  | add _ =>
    simp only [unboundedArithInterpWith, map_sum]
    exact Finset.sum_congr rfl fun a _ => h a
  | mul _ =>
    simp only [unboundedArithInterpWith, map_prod]
    exact Finset.prod_congr rfl fun a _ => h a
  | const _ => simp [unboundedArithInterpWith]

/-- A bounded fan-in (`arity ≤ 2`) gate over children computed within `5 ^ D'` nodes is computed
within `5 ^ (D' + 1)` nodes after Boolean projection. -/
private theorem computedWithin_projection_unboundedArithInterpWith {m q D' : ℕ}
    (e : Fin q → Bool) (op : UnboundedArithOp K) (harity : op.arity ≤ 2)
    (args : Fin op.arity → MvPolynomial (Fin (m + q)) K)
    (h : ∀ a, ComputedWithin (projection (booleanAssignment e) (args a)) (5 ^ D')) :
    ComputedWithin (projection (booleanAssignment e)
      (unboundedArithInterpWith (K := K) C op args)) (5 ^ (D' + 1)) := by
  have hsize : ∀ r ≤ 2, r * (5 ^ D' + 1) + 1 ≤ 5 ^ (D' + 1) := fun r hr => by
    have h1 : 1 ≤ 5 ^ D' := Nat.one_le_pow D' 5 (by decide)
    rw [Nat.pow_succ]
    calc r * (5 ^ D' + 1) + 1 ≤ 2 * (5 ^ D' + 1) + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul_right _ hr) 1
      _ ≤ 5 ^ D' * 5 := by omega
  cases op with
  | add r =>
    simp only [unboundedArithInterpWith, map_sum]
    exact (ComputedWithin.sum Finset.univ fun a _ => h a).mono (by simpa using hsize r harity)
  | mul r =>
    simp only [unboundedArithInterpWith, map_prod]
    exact (ComputedWithin.prod Finset.univ fun a _ => h a).mono (by simpa using hsize r harity)
  | const c =>
    simp only [unboundedArithInterpWith, projection_C]
    exact (computedWithin_C c).mono (Nat.one_le_pow _ 5 (by decide))

/-- Every wire of weft `0` and depth `D` in an unbounded fan-in arithmetic program over `m + q`
variables depends on at most `2 ^ D` of the last `q` variables and, under every Boolean assignment
to those `q` variables, is computed within `5 ^ D` binary arithmetic nodes. -/
private theorem weft_zero_trace_deps {m q g : ℕ}
    (prog : Program (unboundedArithSignature K) (m + q) g) (w : Wire (m + q) g)
    (hw : prog.wireDepthsWith (largeGateCost (unboundedArithSignature K)) w = 0) :
    let P := prog.trace (unboundedArithInterpWith (K := K) C) X w
    let D := prog.wireDepths w
    ∃ S : Finset (Fin q), S.card ≤ 2 ^ D ∧
      (∀ e₁ e₂ : Fin q → Bool, (∀ j ∈ S, e₁ j = e₂ j) →
        projection (booleanAssignment e₁) P = projection (booleanAssignment e₂) P) ∧
      (∀ e : Fin q → Bool,
        ComputedWithin (projection (booleanAssignment e) P) (5 ^ D)) := by
  induction w using prog.wire_induction with
  | input v =>
    refine Fin.addCases (fun i => ⟨∅, by simp, fun e₁ e₂ _ => ?_, fun e => ?_⟩)
      (fun j => ⟨{j}, by simp, fun e₁ e₂ he => ?_, fun e => ?_⟩) v
    · simp [Program.trace, projection_X, booleanAssignment]
    · simpa [Program.trace, projection_X, booleanAssignment] using
        computedWithin_X (K := K) i
    · have hj := he j (Finset.mem_singleton_self j)
      simp [Program.trace, projection_X, booleanAssignment, hj]
    · simpa [Program.trace, projection_X, booleanAssignment] using
        computedWithin_C (σ := Fin m) (K := K) (if e j then 1 else 0)
  | gate idx ih =>
    have hcost : largeGateCost (unboundedArithSignature K) (prog.lines idx).op = 0 :=
      Nat.eq_zero_of_le_zero ((prog.cost_le_depthsWith _ idx).trans hw.le)
    have harity : (prog.lines idx).op.arity ≤ 2 := by
      simp only [largeGateCost, ite_eq_right_iff, one_ne_zero, imp_false, not_lt] at hcost
      exact hcost
    have harg_weft : ∀ a,
        prog.wireDepthsWith (largeGateCost (unboundedArithSignature K))
          ((prog.lines idx).wires a) = 0 := fun a =>
      Nat.eq_zero_of_le_zero ((le_add_of_nonneg_right (Nat.zero_le _)).trans
        ((prog.wireDepthsWith_lines_add_le _ idx a).trans hw.le))
    have harg_depth : ∀ a, prog.wireDepths ((prog.lines idx).wires a) ≤ prog.depths idx - 1 :=
      fun a => Nat.le_pred_of_lt (prog.wireDepths_lines_lt idx a)
    choose Sa hSa_card hSa_dep hSa_comp using fun a => ih a (harg_weft a)
    let D' := prog.depths idx - 1
    have hD : D' + 1 = prog.depths idx := Nat.succ_pred_eq_of_pos (prog.depths_pos idx)
    refine ⟨Finset.univ.biUnion Sa, ?_, ?_, ?_⟩
    · calc (Finset.univ.biUnion Sa).card
          ≤ ∑ a, (Sa a).card := Finset.card_biUnion_le
        _ ≤ ∑ _a : Fin (prog.lines idx).op.arity, 2 ^ D' := Finset.sum_le_sum fun a _ =>
            (hSa_card a).trans (Nat.pow_le_pow_right (by decide) (harg_depth a))
        _ = (prog.lines idx).op.arity * 2 ^ D' := by simp
        _ ≤ 2 * 2 ^ D' := Nat.mul_le_mul_right _ harity
        _ = 2 ^ prog.depths idx := by rw [← hD, Nat.pow_succ, Nat.mul_comm]
    · intro e₁ e₂ he
      rw [prog.trace_gate]
      exact projection_unboundedArithInterpWith_congr e₁ e₂ (prog.lines idx).op _ fun a =>
        hSa_dep a e₁ e₂ fun j hj =>
          he j (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, hj⟩)
    · intro e
      change ComputedWithin (projection (booleanAssignment e) (prog.trace _ X (.gate idx)))
        (5 ^ prog.depths idx)
      rw [prog.trace_gate, ← hD]
      exact computedWithin_projection_unboundedArithInterpWith e (prog.lines idx).op harity _
        fun a => (hSa_comp a e).mono (Nat.pow_le_pow_right (by decide) (harg_depth a))

/-- Grouping `weightKVectors q k` by restriction to a variable subset `S` containing all active
summation variables expresses `weightKBooleanSum q k P` within `2 ^ S.card * (s + 3) + 1` nodes. -/
private theorem computedWithin_weightKBooleanSum_of_deps {m q s : ℕ}
    (P : MvPolynomial (Fin (m + q)) K) (S : Finset (Fin q))
    (hdep : ∀ e₁ e₂ : Fin q → Bool, (∀ j ∈ S, e₁ j = e₂ j) →
      projection (booleanAssignment e₁) P = projection (booleanAssignment e₂) P)
    (hcomp : ∀ e : Fin q → Bool, ComputedWithin (projection (booleanAssignment e) P) s)
    (k : ℕ) :
    ComputedWithin (weightKBooleanSum q k P) (2 ^ S.card * (s + 3) + 1) := by
  let ext : (S → Bool) → Fin q → Bool := fun a j => if h : j ∈ S then a ⟨j, h⟩ else false
  let mult : (S → Bool) → ℕ := fun a =>
    ((weightKVectors q k).filter fun e => (fun x : S => e x.val) = a).card
  have hsum : weightKBooleanSum q k P =
      ∑ a : S → Bool, C (mult a : K) * projection (booleanAssignment (ext a)) P := by
    rw [weightKBooleanSum,
      ← Finset.sum_fiberwise_of_maps_to (g := fun e (x : S) => e x.val)
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun a _ => ?_
    calc ∑ e ∈ (weightKVectors q k).filter (fun e => (fun x : S => e x.val) = a),
            projection (booleanAssignment e) P
        = ∑ _e ∈ (weightKVectors q k).filter (fun e => (fun x : S => e x.val) = a),
            projection (booleanAssignment (ext a)) P := by
          refine Finset.sum_congr rfl fun e he => hdep e (ext a) fun j hj => ?_
          have hea := congrFun (Finset.mem_filter.mp he).2 ⟨j, hj⟩
          simp [ext, hj, hea]
      _ = C (mult a : K) * projection (booleanAssignment (ext a)) P := by
          simp [mult]
  rw [hsum]
  have hterm : ∀ a ∈ (Finset.univ : Finset (S → Bool)),
      ComputedWithin (C (mult a : K) * projection (booleanAssignment (ext a)) P) (s + 2) :=
    fun a _ => by
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
        (computedWithin_C (mult a : K)).mul (hcomp (ext a))
  refine (ComputedWithin.sum Finset.univ hterm).mono ?_
  simp

/-- Every family in `VW K 0` belongs to `VFPT K`. -/
private theorem VW_zero_subset_VFPT : VW K 0 ⊆ VFPT K := by
  rintro f ⟨hfP, p, q, d, c, hp, _, _, hcDeg, hcDepth, hcWeft, hsub⟩
  let G : ParamPolynomialFamily K :=
    weightKSumFamily p q fun n => unboundedPolynomial (c n) 0
  have hGP : G.IsParamPFamily := weightKSumFamily_isParamPFamily hp hcDeg
  have hGmem : G ∈ VFPT K := by
    rw [mem_VFPT_iff_computedWithin]
    refine ⟨hGP, fun _ _ => 2 ^ 2 ^ d * (5 ^ d + 3) + 1, FptBounded.const _, fun n k => ?_⟩
    have hw0 : (c n).program.wireDepthsWith
        (largeGateCost (unboundedArithSignature K)) ((c n).outputs 0) = 0 :=
      Nat.eq_zero_of_le_zero (((c n).weft_le_iff.mp (hcWeft n)) 0)
    have hd0 : (c n).program.wireDepths ((c n).outputs 0) ≤ d :=
      (by simpa using (c n).wireDepthsWith_outputs_le_depthWith 1 0 :
        (c n).program.wireDepths ((c n).outputs 0) ≤ (c n).depth).trans (hcDepth n)
    obtain ⟨S, hScard, hSdep, hScomp⟩ := weft_zero_trace_deps (c n).program ((c n).outputs 0) hw0
    have hcomp' : ∀ u : Fin (q n) → Bool,
        ComputedWithin (projection (booleanAssignment u) (unboundedPolynomial (c n) 0)) (5 ^ d) :=
      fun u => (hScomp u).mono (Nat.pow_le_pow_right (by decide) hd0)
    refine (computedWithin_weightKBooleanSum_of_deps (unboundedPolynomial (c n) 0) S
      hSdep hcomp' k).mono ?_
    exact Nat.add_le_add_right
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
        (hScard.trans (Nat.pow_le_pow_right (by decide) hd0)))) 1
  exact VFPT.of_isFptSubstitution hGmem hfP hsub

/-- **[Bläser and Engels, Lemma 6.1][BlaserEngels2019]:** `VFPT` coincides with the zeroth level
`VW[0]` of the `VW`-hierarchy. -/
theorem VFPT_eq_VW_zero : VFPT K = VW K 0 :=
  Set.Subset.antisymm VFPT_subset_VW_zero VW_zero_subset_VFPT

/-- **[Bläser and Engels, Lemma 6.1][BlaserEngels2019]:** `VFPT_deg` coincides with the zeroth
level `VW_deg[0]` of the degree-parameterized `VW`-hierarchy. -/
theorem VFPTDeg_eq_VWDeg_zero : VFPTDeg K = VWDeg K 0 := by
  ext f
  simp [VFPTDeg, VWDeg, VFPT_eq_VW_zero]

/-- `VW[t]` is closed downward under fpt-substitutions among parameterized p-families. -/
theorem VW.of_isFptSubstitution {t : ℕ} {f g : ParamPolynomialFamily K} (hg : g ∈ VW K t)
    (hf : f.IsParamPFamily) (hfg : IsFptSubstitution f g) : f ∈ VW K t := by
  obtain ⟨hgP, p, q, d, c, hp, hq, hcSize, hcDeg, hcDepth, hcWeft, hgsub⟩ := hg
  exact ⟨hf, p, q, d, c, hp, hq, hcSize, hcDeg, hcDepth, hcWeft, hfg.trans hgP.1 hgsub⟩

/-- **[Bläser and Engels, Lemma 6.2][BlaserEngels2019]:** monotonicity `VW[t] ⊆ VW[t + 1]`. -/
theorem VW_subset_VW_succ (t : ℕ) : VW K t ⊆ VW K (t + 1) := by
  rintro f ⟨hfP, p, q, d, c, hp, hq, hcSize, hcDeg, hcDepth, hcWeft, hsub⟩
  exact ⟨hfP, p, q, d, c, hp, hq, hcSize, hcDeg, hcDepth,
    fun n => (hcWeft n).trans (Nat.le_succ t), hsub⟩

/-- **[Bläser and Engels, Lemma 6.2][BlaserEngels2019]:** monotonicity
`VW_deg[t] ⊆ VW_deg[t + 1]`. -/
theorem VWDeg_subset_VWDeg_succ (t : ℕ) : VWDeg K t ⊆ VWDeg K (t + 1) :=
  fun _ ⟨hvw, hdeg⟩ => ⟨VW_subset_VW_succ t hvw, hdeg⟩

/-- **[Bläser and Engels, Lemma 6.3][BlaserEngels2019]:** if `f` is `VW[t + 1]`-complete under
fpt-substitutions and `f ∈ VW[t]`, then `VW[t] = VW[t + 1]`. -/
theorem VW_eq_succ_of_complete {t : ℕ} {f : ParamPolynomialFamily K}
    (hcomp : IsVWCompleteSubst (t + 1) f) (hmem : f ∈ VW K t) :
    VW K t = VW K (t + 1) :=
  Set.Subset.antisymm (VW_subset_VW_succ t) fun g hg =>
    VW.of_isFptSubstitution hmem hg.1 (hcomp.2 g hg)

/-- **[Bläser and Engels, Lemma 6.3][BlaserEngels2019]:** if `f` is `VW_deg[t + 1]`-complete under
fpt-substitutions and `f ∈ VW_deg[t]`, then `VW_deg[t] = VW_deg[t + 1]`. -/
theorem VWDeg_eq_succ_of_complete_subst {t : ℕ} {f : ParamPolynomialFamily K}
    (hcomp : IsVWDegCompleteSubst (t + 1) f) (hmem : f ∈ VWDeg K t) :
    VWDeg K t = VWDeg K (t + 1) :=
  Set.Subset.antisymm (VWDeg_subset_VWDeg_succ t) fun g hg =>
    ⟨VW.of_isFptSubstitution hmem.1 hg.1.1 (hcomp.2 g hg), hg.2⟩

/-- **[Bläser and Engels, Lemma 6.3][BlaserEngels2019]:** if `f` is `VW_deg[t + 1]`-complete under
fpt-projections and `f ∈ VW_deg[t]`, then `VW_deg[t] = VW_deg[t + 1]`. -/
theorem VWDeg_eq_succ_of_complete_proj {t : ℕ} {f : ParamPolynomialFamily K}
    (hcomp : IsVWDegCompleteProj (t + 1) f) (hmem : f ∈ VWDeg K t) :
    VWDeg K t = VWDeg K (t + 1) :=
  Set.Subset.antisymm (VWDeg_subset_VWDeg_succ t) fun g hg =>
    ⟨VW.of_isFptSubstitution hmem.1 hg.1.1 (hcomp.2 g hg).to_isFptSubstitution, hg.2⟩

end ClosureProperties

end Cslib.Circuits.Arithmetic
