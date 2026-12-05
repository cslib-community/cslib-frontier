/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Probability.PMF
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Data.Fintype.Pi
import CslibFrontier.Foundations.Algebra.Module.ZModPrimeOrder

/-!
# Uniform multiples of a generator in a group of prime order

Let `q` be prime and let `G` be a `ZMod q`-module with `q` elements, that is, a group of prime
order `q` written additively. For `g ≠ 0` the map `c ↦ c • g` is a bijection `ZMod q → G`
(`ZMod.smul_left_bijective_of_card_eq`), so `c • g` for uniform `c : ZMod q` is uniform on `G`,
and so is its translate `a + c • g` by any fixed `a : G`.

These are the facts behind "a random power of a generator is a random group element" and behind
one-time masking by `c • g` in discrete-logarithm-based schemes.

## Main results

* `Cslib.Probability.PMF.uniformOfFintype_map_smul_of_card_eq`: `c • g` for uniform `c` is
  uniform on `G`.
* `Cslib.Probability.PMF.uniformOfFintype_map_add_smul_of_card_eq`: `a + c • g` for uniform `c`
  is uniform on `G`.
-/

public section

namespace Cslib.Probability.PMF

variable {q : ℕ} [Fact q.Prime] {G : Type*} [AddCommGroup G] [Module (ZMod q) G] [Fintype G]

/-- In a `ZMod q`-module `G` with `q` elements, `q` prime, and for `g ≠ 0`, the element `c • g`
for uniform `c : ZMod q` is uniform on `G`. -/
theorem uniformOfFintype_map_smul_of_card_eq (hcard : Fintype.card G = q) {g : G} (hg : g ≠ 0) :
    (PMF.uniformOfFintype (ZMod q)).map (fun c => c • g) = PMF.uniformOfFintype G :=
  uniformOfFintype_map_equiv (Equiv.ofBijective _ (ZMod.smul_left_bijective_of_card_eq hcard hg))

/-- In a `ZMod q`-module `G` with `q` elements, `q` prime, and for `g ≠ 0`, the element
`a + c • g` for uniform `c : ZMod q` is uniform on `G`, for every fixed `a : G`. -/
theorem uniformOfFintype_map_add_smul_of_card_eq (hcard : Fintype.card G = q) {g : G}
    (hg : g ≠ 0) (a : G) :
    (PMF.uniformOfFintype (ZMod q)).map (fun c => a + c • g) = PMF.uniformOfFintype G :=
  uniformOfFintype_map_equiv
    ((Equiv.ofBijective _ (ZMod.smul_left_bijective_of_card_eq hcard hg)).trans (Equiv.addLeft a))

open scoped ENNReal in
/-- Any nonzero `ZMod q`-linear form `α ↦ ∑ i, α i * δ i` pushes the uniform distribution on
`ι → ZMod q` forward to the uniform distribution on `ZMod q` when `q` is prime. -/
theorem map_uniform_dotProd_of_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (δ : ι → ZMod q) (hδ : δ ≠ 0) :
    (PMF.uniformOfFintype (ι → ZMod q)).map (fun α => ∑ i : ι, α i * δ i) =
      PMF.uniformOfFintype (ZMod q) := by
  classical
  have hnz : NeZero q := ⟨Fact.out (p := q.Prime) |>.ne_zero⟩
  have hne0 : ∃ i₀ : ι, δ i₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hδ (funext h)
  obtain ⟨i₀, hi₀⟩ := hne0
  let p := (PMF.uniformOfFintype (ι → ZMod q)).map (fun α => ∑ i : ι, α i * δ i)
  have hshift : ∀ k : ZMod q, p k = p 0 := by
    intro k
    let c : ι → ZMod q := Pi.single (M := fun _ => ZMod q) i₀ (k * (δ i₀)⁻¹)
    let e : (ι → ZMod q) ≃ (ι → ZMod q) := Equiv.addLeft c
    have hinj : ∀ α : ι → ZMod q,
        (∑ i : ι, (e α) i * δ i) = k + ∑ i : ι, α i * δ i := by
      intro α
      simp only [e, Equiv.coe_addLeft, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      have hsingle : (∑ i : ι, c i * δ i) = k := by
        rw [Finset.sum_eq_single i₀]
        · simp [c, mul_assoc, inv_mul_cancel₀ hi₀]
        · intro j _ hji
          simp [c, hji]
        · intro hmem
          exact absurd (Finset.mem_univ i₀) hmem
      rw [hsingle]
    have hmap := congrArg (fun ν : PMF (ι → ZMod q) =>
        ν.map fun α => ∑ i : ι, α i * δ i) (PMF.uniformOfFintype_map_equiv e)
    rw [PMF.map_comp] at hmap
    have hcomp : ((fun α => ∑ i : ι, α i * δ i) ∘ e) =
        (fun s => k + s) ∘ (fun α => ∑ i : ι, α i * δ i) := by
      funext α
      exact hinj α
    rw [hcomp, ← PMF.map_comp] at hmap
    have heval := congrArg (fun ν : PMF (ZMod q) => ν k) hmap
    dsimp only [p] at heval ⊢
    rw [PMF.map_apply] at heval
    have htsum : (∑' s : ZMod q, if k = k + s then p s else 0) = p 0 := by
      rw [tsum_eq_single (0 : ZMod q)]
      · simp [p]
      · intro s hs
        have : k ≠ k + s := fun hk => hs (by simpa using hk.symm)
        simp [this]
    calc p k = ∑' s : ZMod q, if k = k + s then p s else 0 := by convert heval.symm
      _ = p 0 := by convert htsum
  have hsum : (q : ℝ≥0∞) * p 0 = 1 := by
    have h1 := p.tsum_coe
    rw [tsum_fintype] at h1
    simp only [hshift, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at h1
    exact h1
  ext k
  rw [hshift k, PMF.uniformOfFintype_apply, ZMod.card]
  have hq0 : (q : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out (p := q.Prime)).ne_zero
  have hqtop : (q : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top q
  calc p 0 = (q : ℝ≥0∞)⁻¹ * ((q : ℝ≥0∞) * p 0) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hq0 hqtop, one_mul]
    _ = (q : ℝ≥0∞)⁻¹ := by rw [hsum, mul_one]

end Cslib.Probability.PMF
