/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.NOF.Protocol
public import CslibFrontier.Computability.RandomizedCost
public import Cslib.Probability.PMF
public import Mathlib.Basic.Real.Basic

/-!
# Randomized number-on-forehead protocols

In a *public-coin* number-on-forehead protocol the players share random bits, which they use to
draw a deterministic protocol from a distribution and run it (`NOF.PublicCoin`, an abbreviation for
`ViewProtocol.PublicCoin (NOF.View X)`). This module specializes `ViewProtocol`'s
`Cslib.RandomizedCost` bridge, Yao minimax characterization, and majority error amplification
(after [Kushilevitz and Nisan, Chapters 3 and 6][KushilevitzNisan1997] and
[Yao1977, vonNeumann1928]) to `NOF.view`.

## Main definitions

* `Cslib.Communication.NOF.Protocol.randomizedCost`: deterministic NOF protocols as a
  `Cslib.RandomizedCost` model.
* `Cslib.Communication.NOF.Protocol.distributionalError`,
  `Cslib.Communication.NOF.Protocol.distributionalComplexity`: distributional error and least depth
  under an input distribution `ν`.
* `Cslib.Communication.NOF.PublicCoin`: public-coin NOF protocols (`ViewProtocol.PublicCoin`), with
  `NOF.PublicCoin.errorProb`, `NOF.PublicCoin.Solves`, `NOF.PublicCoin.ecomplexity`, and
  `NOF.PublicCoin.ecomplexityFun`.

## Main results

* `Cslib.Communication.NOF.PublicCoin.ecomplexity_le_protocol`: randomness does not hurt.
* `Cslib.Communication.NOF.PublicCoin.Solves.exists_distributionalError_le`,
  `Cslib.Communication.NOF.PublicCoin.distributionalComplexity_le_ecomplexity`: averaging lower
  bound for public-coin NOF protocols.
* `Cslib.Communication.NOF.PublicCoin.ecomplexity_le_of_forall_distributionalComplexity_le`,
  `Cslib.Communication.NOF.PublicCoin.ecomplexity_eq_iSup_distributionalComplexity`,
  `Cslib.Communication.NOF.PublicCoin.ecomplexityFun_eq_iSup_distributionalComplexity`: multiparty
  NOF minimax characterization.
* `Cslib.Communication.NOF.PublicCoin.Solves.amplify`,
  `Cslib.Communication.NOF.PublicCoin.ecomplexity_le_two_mul_mul`,
  `Cslib.Communication.NOF.PublicCoin.ecomplexityFun_le_two_mul_mul_one_third`: majority error
  amplification for Boolean NOF protocols.

## References

* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
* [E. Kushilevitz and N. Nisan, *Communication Complexity*][KushilevitzNisan1997]
* [A. C.-C. Yao, *Probabilistic computations: toward a unified measure of complexity*][Yao1977]
* [J. von Neumann, *Zur Theorie der Gesellschaftsspiele*][vonNeumann1928]
-/

@[expose] public section

namespace Cslib.Communication.NOF

open Probability

universe u v w

variable {ι : Type u} {X : ι → Type v} {Z : Type w}

/-- A public-coin number-on-forehead protocol: the players use shared random bits to draw a
deterministic protocol from this distribution, and run it. -/
abbrev PublicCoin (X : ι → Type v) (Z : Type w) : Type (max u v w) :=
  ViewProtocol.PublicCoin (View X) Z

/-- Deterministic NOF protocols as a `RandomizedCost` model with evaluation `Protocol.run` and
worst-case cost `ViewProtocol.depth`. -/
def Protocol.randomizedCost (X : ι → Type v) (Z : Type w) :
    RandomizedCost (Protocol X Z) (∀ i, X i) Z :=
  ViewProtocol.randomizedCost view Z

namespace Protocol

/-- The error of a deterministic protocol on inputs drawn from `ν`: the probability that its output
on an input drawn from `ν` is not related to it by `R`. -/
noncomputable def distributionalError (p : Protocol X Z) (ν : PMF (∀ i, X i))
    (R : (∀ i, X i) → Z → Prop) : ℝ :=
  ViewProtocol.distributionalError view p ν R

/-- The *distributional complexity* `D^ν_ε(R)` of `R` under `ν`: the least depth of a deterministic
NOF protocol erring with probability at most `ε` on inputs drawn from `ν`, or `⊤` if none exists. -/
noncomputable def distributionalComplexity (ε : ℝ) (R : (∀ i, X i) → Z → Prop)
    (ν : PMF (∀ i, X i)) : ℕ∞ :=
  ViewProtocol.distributionalComplexity view ε R ν

variable {p : Protocol X Z} {ε ε' : ℝ} {R : (∀ i, X i) → Z → Prop} {ν : PMF (∀ i, X i)}

theorem distributionalComplexity_le_depth (hp : p.distributionalError ν R ≤ ε) :
    distributionalComplexity ε R ν ≤ p.depth :=
  ViewProtocol.distributionalComplexity_le_depth hp

theorem le_distributionalComplexity_iff {k : ℕ∞} :
    k ≤ distributionalComplexity ε R ν ↔
      ∀ p : Protocol X Z, p.distributionalError ν R ≤ ε → k ≤ p.depth :=
  ViewProtocol.le_distributionalComplexity_iff

theorem distributionalComplexity_le_iff {k : ℕ} :
    distributionalComplexity ε R ν ≤ k ↔
      ∃ p : Protocol X Z, p.distributionalError ν R ≤ ε ∧ p.depth ≤ k :=
  ViewProtocol.distributionalComplexity_le_iff

/-- Allowing more error makes a relation easier under `ν`. -/
theorem distributionalComplexity_anti (hε : ε ≤ ε') :
    distributionalComplexity ε' R ν ≤ distributionalComplexity ε R ν :=
  ViewProtocol.distributionalComplexity_anti hε

end Protocol

namespace PublicCoin

/-- The probability that the protocol drawn from `μ` outputs, on the input `x`, a value not related
to `x` by `R`. -/
noncomputable def errorProb (μ : PublicCoin X Z) (R : (∀ i, X i) → Z → Prop) (x : ∀ i, X i) : ℝ :=
  ViewProtocol.PublicCoin.errorProb view μ R x

/-- A public-coin protocol `μ` solves `R` on `A` with error `ε` when on every input of `A` its
output is not related to the input with probability at most `ε`. -/
def Solves (μ : PublicCoin X Z) (ε : ℝ) (R : (∀ i, X i) → Z → Prop) (A : Set (∀ i, X i)) :
    Prop :=
  ViewProtocol.PublicCoin.Solves view μ ε R A

/-- The public-coin communication complexity of `R` on `A` with error `ε`: the least cost of a
public-coin protocol solving it with error `ε`, or `⊤` if there is none. -/
noncomputable def ecomplexity (ε : ℝ) (R : (∀ i, X i) → Z → Prop) (A : Set (∀ i, X i)) : ℕ∞ :=
  ViewProtocol.PublicCoin.ecomplexity view ε R A

/-- The public-coin communication complexity of computing `f` with error `ε`: `ecomplexity` of the
relation `f x = z` on all inputs. -/
noncomputable def ecomplexityFun (ε : ℝ) (f : (∀ i, X i) → Z) : ℕ∞ :=
  ViewProtocol.PublicCoin.ecomplexityFun view ε f

variable {μ : PublicCoin X Z} {p : Protocol X Z} {R : (∀ i, X i) → Z → Prop}
  {A A' : Set (∀ i, X i)} {ε ε' : ℝ} {x : ∀ i, X i}

theorem errorProb_nonneg : 0 ≤ μ.errorProb R x :=
  ViewProtocol.PublicCoin.errorProb_nonneg

theorem errorProb_le_one : μ.errorProb R x ≤ 1 :=
  ViewProtocol.PublicCoin.errorProb_le_one

open Classical in
theorem errorProb_pure (p : Protocol X Z) (R : (∀ i, X i) → Z → Prop) (x : ∀ i, X i) :
    errorProb (PMF.pure p) R x = if R x (p.run x) then 0 else 1 :=
  ViewProtocol.PublicCoin.errorProb_pure view p R x

theorem Solves.mono (h : μ.Solves ε R A) (hε : ε ≤ ε') (hA : A' ⊆ A) : μ.Solves ε' R A' :=
  ViewProtocol.PublicCoin.Solves.mono h hε hA

/-- A deterministic protocol solving `R` is a public-coin protocol solving it with any nonnegative
error. -/
theorem solves_pure (hp : p.Solves R A) (hε : 0 ≤ ε) : Solves (PMF.pure p) ε R A :=
  ViewProtocol.PublicCoin.solves_pure hp hε

/-- **The averaging argument**, the easy direction of Yao's principle: if `μ` solves `R` on `A`
with error `ε`, then for every distribution `ν` on `A` some protocol that `μ` can draw errs with
probability at most `ε` on inputs drawn from `ν`. -/
theorem Solves.exists_distributionalError_le (h : μ.Solves ε R A) (ν : PMF (∀ i, X i))
    (hν : ∀ x ∈ ν.support, x ∈ A) :
    ∃ p ∈ μ.support, Protocol.distributionalError p ν R ≤ ε :=
  ViewProtocol.PublicCoin.Solves.exists_distributionalError_le h ν hν

theorem ecomplexity_le_depth (h : μ.Solves ε R A) : ecomplexity ε R A ≤ μ.depth :=
  ViewProtocol.PublicCoin.ecomplexity_le_depth h

theorem le_ecomplexity_iff {k : ℕ∞} :
    k ≤ ecomplexity ε R A ↔ ∀ μ : PublicCoin X Z, μ.Solves ε R A → k ≤ μ.depth :=
  ViewProtocol.PublicCoin.le_ecomplexity_iff

theorem ecomplexity_le_iff {k : ℕ} :
    ecomplexity ε R A ≤ k ↔ ∃ μ : PublicCoin X Z, μ.Solves ε R A ∧ μ.depth ≤ k :=
  ViewProtocol.PublicCoin.ecomplexity_le_iff

/-- Allowing more error makes a relation easier. -/
theorem ecomplexity_anti (hε : ε ≤ ε') : ecomplexity ε' R A ≤ ecomplexity ε R A :=
  ViewProtocol.PublicCoin.ecomplexity_anti hε

/-- Solving a relation on a larger set is harder. -/
theorem ecomplexity_mono (hA : A' ⊆ A) : ecomplexity ε R A' ≤ ecomplexity ε R A :=
  ViewProtocol.PublicCoin.ecomplexity_mono hA

/-- Public-coin protocols with nonnegative error are at least as good as deterministic ones. -/
theorem ecomplexity_le_protocol (hε : 0 ≤ ε) : ecomplexity ε R A ≤ Protocol.ecomplexity R A :=
  ViewProtocol.PublicCoin.ecomplexity_le_protocol hε

theorem ecomplexityFun_le_protocol {f : (∀ i, X i) → Z} (hε : 0 ≤ ε) :
    ecomplexityFun ε f ≤ Protocol.ecomplexityFun f :=
  ecomplexity_le_protocol hε

/-! ### Distributional lower bounds and minimax duality for NOF protocols -/

/-- Multiparty NOF instantiation of
`ViewProtocol.PublicCoin.distributionalComplexity_le_ecomplexity`
(after [Yao1977] and [Kushilevitz and Nisan, Chapter 3][KushilevitzNisan1997]). -/
theorem distributionalComplexity_le_ecomplexity {ν : PMF (∀ i, X i)}
    (hν : ∀ x ∈ ν.support, x ∈ A) :
    Protocol.distributionalComplexity ε R ν ≤ ecomplexity ε R A :=
  ViewProtocol.PublicCoin.distributionalComplexity_le_ecomplexity hν

/-- Multiparty NOF instantiation of
`ViewProtocol.PublicCoin.ecomplexity_le_of_forall_distributionalComplexity_le` (after
[Kushilevitz and Nisan, Theorem 3.20 and Chapter 6][KushilevitzNisan1997] and
[Yao1977, vonNeumann1928]). -/
theorem ecomplexity_le_of_forall_distributionalComplexity_le [Finite A] [Nonempty Z] {c : ℕ}
    (h : ∀ ν : PMF (∀ i, X i), (∀ x ∈ ν.support, x ∈ A) →
      Protocol.distributionalComplexity ε R ν ≤ c) :
    ecomplexity ε R A ≤ c :=
  ViewProtocol.PublicCoin.ecomplexity_le_of_forall_distributionalComplexity_le h

/-- Multiparty NOF instantiation of
`ViewProtocol.PublicCoin.ecomplexity_le_iff_forall_distributionalComplexity_le`. -/
theorem ecomplexity_le_iff_forall_distributionalComplexity_le [Finite A] [Nonempty Z] {c : ℕ} :
    ecomplexity ε R A ≤ c ↔
      ∀ ν : PMF (∀ i, X i), (∀ x ∈ ν.support, x ∈ A) →
        Protocol.distributionalComplexity ε R ν ≤ c :=
  ViewProtocol.PublicCoin.ecomplexity_le_iff_forall_distributionalComplexity_le

/-- Multiparty NOF instantiation of
`ViewProtocol.PublicCoin.ecomplexity_eq_iSup_distributionalComplexity`
(after [Kushilevitz and Nisan, Theorem 3.20 and Chapter 6][KushilevitzNisan1997] and [Yao1977]). -/
theorem ecomplexity_eq_iSup_distributionalComplexity [Finite A] [Nonempty Z] :
    ecomplexity ε R A =
      ⨆ (ν : PMF (∀ i, X i)) (_ : ∀ x ∈ ν.support, x ∈ A),
        Protocol.distributionalComplexity ε R ν :=
  ViewProtocol.PublicCoin.ecomplexity_eq_iSup_distributionalComplexity

/-- Multiparty NOF instantiation of
`ViewProtocol.PublicCoin.ecomplexityFun_eq_iSup_distributionalComplexity`. -/
theorem ecomplexityFun_eq_iSup_distributionalComplexity [Finite ι] [∀ i, Finite (X i)] [Nonempty Z]
    (f : (∀ i, X i) → Z) :
    ecomplexityFun ε f =
      ⨆ ν : PMF (∀ i, X i), Protocol.distributionalComplexity ε (fun x z => f x = z) ν :=
  ViewProtocol.PublicCoin.ecomplexityFun_eq_iSup_distributionalComplexity f

/-! ### Majority error amplification for Boolean NOF protocols -/

section Amplification

variable {μ : PublicCoin X Bool} {f : (∀ i, X i) → Bool}

/-- Multiparty NOF instantiation of `ViewProtocol.PublicCoin.Solves.amplify` (after
[Kushilevitz and Nisan, Chapter 3][KushilevitzNisan1997]). -/
theorem Solves.amplify (hμ : μ.Solves ε (fun x b => f x = b) A) (hε : ε ≤ 1 / 2) (r : ℕ) :
    PublicCoin.Solves (μ.amplify r) ((4 * ε * (1 - ε)) ^ r) (fun x b => f x = b) A :=
  ViewProtocol.PublicCoin.Solves.amplify hμ hε r

/-- Multiparty NOF instantiation of `ViewProtocol.PublicCoin.ecomplexity_le_two_mul_mul`. -/
theorem ecomplexity_le_two_mul_mul (hε : ε ≤ 1 / 2) (r : ℕ) :
    ecomplexity ((4 * ε * (1 - ε)) ^ r) (fun x b => f x = b) A ≤
      2 * r * ecomplexity ε (fun x b => f x = b) A :=
  ViewProtocol.PublicCoin.ecomplexity_le_two_mul_mul hε r

/-- Multiparty NOF instantiation of `ViewProtocol.PublicCoin.ecomplexityFun_le_two_mul_mul`. -/
theorem ecomplexityFun_le_two_mul_mul (hε : ε ≤ 1 / 2) (r : ℕ) :
    ecomplexityFun ((4 * ε * (1 - ε)) ^ r) f ≤ 2 * r * ecomplexityFun ε f :=
  ViewProtocol.PublicCoin.ecomplexityFun_le_two_mul_mul hε r

/-- Specialization of `ecomplexityFun_le_two_mul_mul` from error `1 / 3`: `2 r` NOF runs reduce the
error to `(8 / 9) ^ r`. -/
theorem ecomplexityFun_le_two_mul_mul_one_third (r : ℕ) :
    ecomplexityFun ((8 / 9) ^ r) f ≤ 2 * r * ecomplexityFun (1 / 3) f :=
  ViewProtocol.PublicCoin.ecomplexityFun_le_two_mul_mul_one_third r

end Amplification

end PublicCoin

end Cslib.Communication.NOF
