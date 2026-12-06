/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import Cslib.Probability.PMF
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Data.Fintype.Pi
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination

/-!
# Fixed-group finite-index Multi-DDH rerandomization

Algebraic fixed-first-coordinate DDH rerandomization ([BonehShoup2023], Section 10.11,
Exercises 10.8 and 10.11, pp. 425–426) formulated directly over an additive `ZMod q`-module
`G` with base element `g : G`, shared by both `PrimeOrderGroupFamily` Multi-DDH reductions
(`CslibFrontier/Crypto/Computational/DiffieHellman/MultiDDH.lean`) and fixed-group threshold
DDH-PRF reductions (`CslibFrontier/Crypto/Protocols/ThresholdPRF.lean`).

## Main definitions

* `Cslib.Crypto.ddhFixedURerandomize`: fixed-first-coordinate rerandomizer
  `(σ • g + τ • v, σ • u + τ • w)`.
* `Cslib.Crypto.finiteMultiDDHRealTupleLaw`: finite-index real tuple law
  `i ↦ (B i • g, (α * B i) • g)`.
* `Cslib.Crypto.finiteMultiDDHRandomTupleLaw`: finite-index random tuple law
  `i ↦ (B₀ i • g, B₁ i • g)`.
* `Cslib.Crypto.finiteMultiDDHRerandomizeLaw`: independent per-coordinate rerandomization law over
  an index type `ι`.

## Main results

* `Cslib.Crypto.finiteMultiDDHRerandomizeLaw_real`: on any real DDH triple
  `(α • g, β • g, (α * β) • g)`, `finiteMultiDDHRerandomizeLaw` equals
  `finiteMultiDDHRealTupleLaw`.
* `Cslib.Crypto.finiteMultiDDHRerandomizeLaw_random`: on any non-DDH triple
  `(α • g, β • g, γ • g)` (`γ ≠ α * β`, `[Fact q.Prime]`), `finiteMultiDDHRerandomizeLaw` equals
  `finiteMultiDDHRandomTupleLaw`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 10.11, Exercises 10.8 and 10.11 (pp. 425–426).
-/

public section

namespace Cslib.Crypto

open Probability

section Algebra

/-- Fixed-$u$ DDH rerandomization ([BonehShoup2023], Section 10.11, Exercise 10.8, p. 425):
given `(u, v, w)` and exponents `σ, τ : ZMod q`, output `(σ • g + τ • v, σ • u + τ • w)`. -/
@[expose] def ddhFixedURerandomize {G : Type*} [AddCommGroup G] (q : ℕ) [Module (ZMod q) G]
    (g u v w : G) (σ τ : ZMod q) : G × G :=
  (σ • g + τ • v, σ • u + τ • w)

/-- Algebraic action of `ddhFixedURerandomize` on multiples of `g`:
`v* = (σ + τ * β) • g` and `w* = (α * (σ + τ * β) + τ * (γ - α * β)) • g`. -/
theorem ddhFixedURerandomize_smul_generator {G : Type*} [AddCommGroup G] (q : ℕ)
    [Module (ZMod q) G] (g : G) (α β γ σ τ : ZMod q) :
    ddhFixedURerandomize q g (α • g) (β • g) (γ • g) σ τ =
      ((σ + τ * β) • g, (α * (σ + τ * β) + τ * (γ - α * β)) • g) := by
  simp only [ddhFixedURerandomize, smul_smul, ← add_smul]
  refine Prod.ext rfl (congrArg (· • g) (by ring))

end Algebra

section Laws

/-- Finite-index real Multi-DDH tuple law `i ↦ (B i • g, (α * B i) • g)` for a fixed `α`. -/
@[expose] noncomputable def finiteMultiDDHRealTupleLaw {G : Type*} [AddCommGroup G] (q : ℕ)
    [NeZero q] [Module (ZMod q) G] (g : G) (ι : Type*) [Fintype ι] [DecidableEq ι]
    (α : ZMod q) : PMF (ι → G × G) :=
  (PMF.uniformOfFintype (ι → ZMod q)).map fun B i => (B i • g, (α * B i) • g)

/-- Finite-index random Multi-DDH tuple law `i ↦ (B₀ i • g, B₁ i • g)`. -/
@[expose] noncomputable def finiteMultiDDHRandomTupleLaw {G : Type*} [AddCommGroup G] (q : ℕ)
    [NeZero q] [Module (ZMod q) G] (g : G) (ι : Type*) [Fintype ι] [DecidableEq ι] :
    PMF (ι → G × G) :=
  (PMF.uniformOfFintype (ι → ZMod q × ZMod q)).map fun B i => ((B i).1 • g, (B i).2 • g)

/-- Per-coordinate fixed-$u$ Multi-DDH rerandomization law over index type `ι`. -/
@[expose] noncomputable def finiteMultiDDHRerandomizeLaw {G : Type*} [AddCommGroup G] (q : ℕ)
    [NeZero q] [Module (ZMod q) G] (g : G) (ι : Type*) [Fintype ι] [DecidableEq ι]
    (u v w : G) : PMF (ι → G × G) :=
  (PMF.uniformOfFintype (ι → ZMod q × ZMod q)).map fun r i =>
    ddhFixedURerandomize q g u v w (r i).1 (r i).2

/-- On any real DDH triple `(α • g, β • g, (α * β) • g)`, `finiteMultiDDHRerandomizeLaw` equals
`finiteMultiDDHRealTupleLaw q g ι α`. -/
theorem finiteMultiDDHRerandomizeLaw_real {G : Type*} [AddCommGroup G] (q : ℕ) [NeZero q]
    [Module (ZMod q) G] (g : G) (ι : Type*) [Fintype ι] [DecidableEq ι] (α β : ZMod q) :
    finiteMultiDDHRerandomizeLaw q g ι (α • g) (β • g) ((α * β) • g) =
      finiteMultiDDHRealTupleLaw q g ι α := by
  rw [finiteMultiDDHRealTupleLaw,
    ← PMF.uniformOfFintype_prod_map_fst (α := ι → ZMod q) (β := ι → ZMod q),
    PMF.map_comp, finiteMultiDDHRerandomizeLaw]
  relabel_uniform
    (fun r : ι → ZMod q × ZMod q => (fun i => (r i).1 + (r i).2 * β, fun i => (r i).2))
  · intro r₁ r₂ h
    funext i
    have h₁ := congr_fun (Prod.mk.inj h).1 i
    have h₂ := congr_fun (Prod.mk.inj h).2 i
    rw [h₂] at h₁
    exact Prod.ext (add_right_cancel h₁) h₂
  · funext i
    simp [ddhFixedURerandomize_smul_generator]

/-- On any non-DDH triple `(α • g, β • g, γ • g)` (`γ ≠ α * β`, prime `q`),
`finiteMultiDDHRerandomizeLaw` equals `finiteMultiDDHRandomTupleLaw q g ι`. -/
theorem finiteMultiDDHRerandomizeLaw_random {G : Type*} [AddCommGroup G] (q : ℕ) [Fact q.Prime]
    [Module (ZMod q) G] (g : G) (ι : Type*) [Fintype ι] [DecidableEq ι] {α β γ : ZMod q}
    (hγ : γ ≠ α * β) :
    finiteMultiDDHRerandomizeLaw q g ι (α • g) (β • g) (γ • g) =
      finiteMultiDDHRandomTupleLaw q g ι := by
  rw [finiteMultiDDHRandomTupleLaw, finiteMultiDDHRerandomizeLaw]
  relabel_uniform
    (fun r : ι → ZMod q × ZMod q => fun i =>
      ((r i).1 + (r i).2 * β, α * ((r i).1 + (r i).2 * β) + (r i).2 * (γ - α * β)))
  · intro r₁ r₂ h
    funext i
    have hi := Prod.mk.inj (congr_fun h i)
    have h₂ : (r₁ i).2 = (r₂ i).2 := by
      apply mul_right_cancel₀ (sub_ne_zero.mpr hγ)
      linear_combination -α * hi.1 + hi.2
    exact Prod.ext (add_right_cancel (by rw [h₂] at hi; exact hi.1)) h₂
  · funext i
    simp [ddhFixedURerandomize_smul_generator]

end Laws

end Cslib.Crypto
