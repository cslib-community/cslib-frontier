/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Time
public import CslibFrontier.Crypto.Computational.MerkleDamgard.LengthStrengthened
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PPT

/-!
# Concrete collision-resistance reductions for Merkle–Damgård hashing

This module states non-asymptotic collision-resistance reductions from a compression function `h` to
both one-bit-per-block Merkle–Damgård (`Cslib.Crypto.merkleDamgard h`, for `n ≥ 2`) and
length-strengthened Merkle–Damgård `Cslib.Crypto.lengthStrengthenedMD h` (whenever the adversary
step schedule keeps output lengths within `(T n n + n / 2) / n + 1 < 2 ^ (n / 2)`), together with
explicit polynomial `ComputesInTime` halting-time overhead bounds depending only on `h`.

Note on resource model (tracked under `#5285`): `Cslib.Probability.ComputesInTime` charges halting
step counts on an explicit `MultiTapePTM` without bounding finite-control size `(k, |State|)`.
Accordingly, this module states explicit-time wrapper reductions and unconditional or block-bounded
concrete advantage inequalities rather than quantifying over `Game.SuccWithin` resource predicates.
Asymptotic collision resistance via uniform `IsPPT` is proved in
`CslibFrontier.Crypto.Computational.MerkleDamgard` and
`CslibFrontier.Crypto.Computational.MerkleDamgard.LengthStrengthened`.

## Main definitions

* `Cslib.Crypto.merkleDamgardWrapper`: collision-extractor wrapper for `merkleDamgard h`.

## Main results

* `Cslib.Crypto.isPPT_merkleDamgardWrapper`: uniform PPT preservation for `merkleDamgardWrapper`.
* `Cslib.Crypto.succProbability_collisionGame_merkleDamgard_le`: concrete advantage bound for
  one-bit-per-block Merkle–Damgård (`merkleDamgard h`) at any key length `n ≥ 2`.
* `Cslib.Crypto.exists_computesInTime_merkleDamgardWrapper`: explicit polynomial `ComputesInTime`
  overhead certificate for `merkleDamgardWrapper`.
* `Cslib.Crypto.succProbability_collisionGame_lengthStrengthenedMD_eq_of_computesInTime`: concrete
  advantage equality for `lengthStrengthenedMD h` via
  `Cslib.Crypto.lengthStrengthenedWrapper h (fun _ _ => true)` whenever
  `(T n n + n / 2) / n + 1 < 2 ^ (n / 2)`.
* `Cslib.Crypto.exists_computesInTime_lengthStrengthenedWrapper`: explicit polynomial
  `ComputesInTime` overhead certificate for
  `Cslib.Crypto.lengthStrengthenedWrapper h (fun _ _ => true)`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Theorem 8.3.
-/

@[expose] public section

namespace Cslib.Crypto

open Cslib Cslib.Probability
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapePTM

section Overhead

private theorem length_encUnary_bits_le (n m : ℕ) {k : List Bool} (hk : k.length = m) :
    (encProd encUnary encBits (n, k)).length ≤ 2 * n + 2 + m := by
  simp only [length_encProd, encUnary_apply, List.length_replicate, encBits_apply, hk]
  omega

private theorem exists_computesInTime_post
    (post : ℕ × List Bool → List Bool × List Bool → List Bool × List Bool)
    (hpost : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × (List Bool × List Bool) => post p.1 p.2)
      (encProd (encProd encUnary encBits) (encProd encBits encBits))
      (encProd encBits encBits)) :
    ∃ c₀ d₀ c₁ d₁ : ℕ,
      let Φ : ℕ → ℕ → ℕ := fun n t =>
        2 * (c₀ * (3 * n + 3) ^ d₀ + t) +
          c₁ * (c₀ * (3 * n + 3) ^ d₀ + t + 1) ^ d₁ + 4
      (∀ n, Monotone (Φ n)) ∧
      (∀ T : ℕ → ℕ, PolynomiallyBounded T → PolynomiallyBounded (fun n => Φ n (T n))) ∧
      (∀ (T : ℕ → ℕ → ℕ) (adversary : CollisionFinder),
        ComputesInTime (encProd encBits encBits) T adversary →
        ComputesInTime (encProd encBits encBits) (fun n m => Φ (max n m) (T n m))
          (fun n k => do let pair ← adversary n k; pure (post (n, k) pair))) := by
  have hkeep : ComputableInPolyTime
      (fun p : ℕ × List Bool => delimit (encProd encUnary encBits p))
      (encProd encUnary encBits) encBits := by
    polytime
  obtain ⟨c₀, d₀, c₁, d₁, hcomp⟩ := ComputesInTimeOn.exists_polyOverhead_map_with hkeep hpost
  let Φ : ℕ → ℕ → ℕ := fun n t =>
    2 * (c₀ * (3 * n + 3) ^ d₀ + t) + c₁ * (c₀ * (3 * n + 3) ^ d₀ + t + 1) ^ d₁ + 4
  refine ⟨c₀, d₀, c₁, d₁, ?_, ?_, ?_⟩
  · intro n t₁ t₂ ht
    dsimp only [Φ]
    have hpow : (c₀ * (3 * n + 3) ^ d₀ + t₁ + 1) ^ d₁ ≤
        (c₀ * (3 * n + 3) ^ d₀ + t₂ + 1) ^ d₁ :=
      Nat.pow_le_pow_left (by omega) _
    gcongr
  · intro T hT
    dsimp only [Φ]
    have hlin : PolynomiallyBounded (fun n => 3 * n + 3) :=
      ((PolynomiallyBounded.const 3).mul .id).add (.const 3)
    have hinner : PolynomiallyBounded (fun n => c₀ * (3 * n + 3) ^ d₀ + T n) :=
      ((PolynomiallyBounded.const c₀).mul (hlin.pow d₀)).add hT
    exact (((PolynomiallyBounded.const 2).mul hinner).add
      ((PolynomiallyBounded.const c₁).mul ((hinner.add (.const 1)).pow d₁))).add (.const 4)
  · intro T adversary hcomp_T
    refine ((hcomp (fun p => T p.1 p.2.length) (fun p => adversary p.1 p.2) hcomp_T).congr
      fun ⟨n', k'⟩ => by simp).mono ?_
    rintro ⟨n', k'⟩
    dsimp only [Φ]
    have hlen := length_encUnary_bits_le n' k'.length rfl
    have hb1 : ((encProd encUnary encBits (n', k')).length + 1) ^ d₀ ≤
        (3 * max n' k'.length + 3) ^ d₀ :=
      Nat.pow_le_pow_left (by omega) _
    have hb2 : c₀ * ((encProd encUnary encBits (n', k')).length + 1) ^ d₀ + T n' k'.length ≤
        c₀ * (3 * max n' k'.length + 3) ^ d₀ + T n' k'.length := by
      gcongr
    have hb3 : (c₀ * ((encProd encUnary encBits (n', k')).length + 1) ^ d₀ +
        T n' k'.length + 1) ^ d₁ ≤
        (c₀ * (3 * max n' k'.length + 3) ^ d₀ + T n' k'.length + 1) ^ d₁ :=
      Nat.pow_le_pow_left (by omega) _
    gcongr

end Overhead

section MerkleDamgardConcrete

/-- Collision-extractor wrapper for one-bit-per-block Merkle–Damgård (`merkleDamgard h`): runs
`adversary n k` and extracts a `2n`-bit compression collision via
`extractMerkleDamgardCollision h k`. -/
noncomputable def merkleDamgardWrapper (h : List Bool → List Bool → List Bool)
    (adversary : CollisionFinder) : CollisionFinder := fun n k => do
  let pair ← adversary n k
  pure (extractMerkleDamgardCollision h k pair.1 pair.2)

/-- Uniform strict PPT certificate for `merkleDamgardWrapper`. -/
@[program_certificate]
theorem isPPT_merkleDamgardWrapper {h : List Bool → List Bool → List Bool}
    {adversary : CollisionFinder}
    (hh : ComputableInPolyTime (fun p : List Bool × List Bool => h p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ k x, x.length = 2 * k.length → (h k x).length = k.length)
    (ha : IsPPT (encProd encBits encBits) adversary) :
    IsPPT (encProd encBits encBits) (merkleDamgardWrapper h adversary) := by
  have hext := computableInPolyTime_extractMerkleDamgardCollision hh hlen
  unfold merkleDamgardWrapper
  ppt

/-- **Concrete collision-resistance reduction for one-bit-per-block Merkle–Damgård
(`merkleDamgard h`, `2 ≤ n`)**: any `adversary` finding a collision in `merkleDamgard h` succeeds
with probability at most the success probability of `merkleDamgardWrapper h adversary` against the
compression function `h`. -/
theorem succProbability_collisionGame_merkleDamgard_le
    {h : List Bool → List Bool → List Bool} {n : ℕ}
    (hlen : ∀ k x, k.length = n → x.length = 2 * n → (h k x).length = n)
    (adversary : CollisionFinder) (hn : 2 ≤ n) :
    Game.succProbability
        (ProbComp.eval (collisionGame (merkleDamgard h) (fun _ _ => true) adversary n)) ≤
      Game.succProbability
        (ProbComp.eval
          (collisionGame h validCompressionInput (merkleDamgardWrapper h adversary) n)) := by
  refine succProbability_collisionGame_le_of_extract
    (H₁ := merkleDamgard h) (valid₁ := fun _ _ => true) (H₂ := h) (valid₂ := validCompressionInput)
    (fun _ => extractMerkleDamgardCollision h) adversary n fun k hk m₁ m₂ hcol => ?_
  simp only [isCollision, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, Bool.true_and] at hcol
  rw [← hk]
  exact isCollision_extractMerkleDamgardCollision
    (fun x hx => hk ▸ hlen k x hk (hk ▸ hx)) (hk ▸ hn) hcol.1 hcol.2

/-- Explicit polynomial `ComputesInTime` overhead bound for `merkleDamgardWrapper`: from a halting
schedule `T` for `adversary`, `merkleDamgardWrapper h adversary` halts in schedule
`(n, m) ↦ Φ (max n m) (T n m)`, where `Φ` depends only on `h`, is monotone in its second argument,
and preserves polynomial time bounds. -/
theorem exists_computesInTime_merkleDamgardWrapper {h : List Bool → List Bool → List Bool}
    (hh : ComputableInPolyTime (fun p : List Bool × List Bool => h p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ k x, x.length = 2 * k.length → (h k x).length = k.length) :
    ∃ c₀ d₀ c₁ d₁ : ℕ,
      let Φ : ℕ → ℕ → ℕ := fun n t =>
        2 * (c₀ * (3 * n + 3) ^ d₀ + t) +
          c₁ * (c₀ * (3 * n + 3) ^ d₀ + t + 1) ^ d₁ + 4
      (∀ n, Monotone (Φ n)) ∧
      (∀ T : ℕ → ℕ, PolynomiallyBounded T → PolynomiallyBounded (fun n => Φ n (T n))) ∧
      (∀ (T : ℕ → ℕ → ℕ) (adversary : CollisionFinder),
        ComputesInTime (encProd encBits encBits) T adversary →
        ComputesInTime (encProd encBits encBits) (fun n m => Φ (max n m) (T n m))
          (merkleDamgardWrapper h adversary)) := by
  have hext := computableInPolyTime_extractMerkleDamgardCollision hh hlen
  have hpost : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × (List Bool × List Bool) =>
        extractMerkleDamgardCollision h p.1.2 p.2.1 p.2.2)
      (encProd (encProd encUnary encBits) (encProd encBits encBits))
      (encProd encBits encBits) := by
    polytime
  exact exists_computesInTime_post
    (fun nk pair => extractMerkleDamgardCollision h nk.2 pair.1 pair.2) hpost

end MerkleDamgardConcrete

section LengthStrengthenedConcrete

/-- **Boneh–Shoup Theorem 8.3 (concrete equality under explicit halting schedule):** whenever
`adversary` halts in step schedule `T` and `(T n n + n / 2) / n + 1 < 2 ^ (n / 2)`, `adversary`
collides on unrestricted messages in `lengthStrengthenedMD h` with the exact same probability that
`lengthStrengthenedWrapper h (fun _ _ => true) adversary` collides on `h`. -/
theorem succProbability_collisionGame_lengthStrengthenedMD_eq_of_computesInTime
    {h : List Bool → List Bool → List Bool} {n : ℕ}
    (hlen : ∀ k x, k.length = n → x.length = 2 * n → (h k x).length = n)
    {T : ℕ → ℕ → ℕ} {adversary : CollisionFinder}
    (hcomp : ComputesInTime (encProd encBits encBits) T adversary)
    (hblock : (T n n + n / 2) / n + 1 < 2 ^ (n / 2)) :
    Game.succProbability
        (ProbComp.eval (collisionGame (lengthStrengthenedMD h) (fun _ _ => true) adversary n)) =
      Game.succProbability
        (ProbComp.eval (collisionGame h validCompressionInput
          (lengthStrengthenedWrapper h (fun _ _ => true) adversary) n)) := by
  let validT : ℕ → List Bool → Bool := fun _ m => decide (m.length ≤ T n n)
  have hsupport : ∀ k, k.length = n → ∀ pair ∈ (ProbComp.eval (adversary n k)).support,
      pair.1.length ≤ T n n ∧ pair.2.length ≤ T n n := by
    intro k hk pair hpair
    have hle := hk ▸ hcomp.length_le n k hpair
    exact ⟨(length_le_encProd_left encBits encBits pair).trans hle,
      (length_le_encProd_right encBits encBits pair).trans hle⟩
  have hleft : ProbComp.eval
      (collisionGame (lengthStrengthenedMD h) (fun _ _ => true) adversary n) =
      ProbComp.eval (collisionGame (lengthStrengthenedMD h) validT adversary n) := by
    simp only [collisionGame, ProbComp.eval_bind, ProbComp.eval_pure]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun k hk => ?_
    have hk_len : k.length = n :=
      BitString.length_of_mem_support_uniformList (BitString.eval_sampleList n ▸ hk)
    refine Probability.PMF.bind_congr_on_support _ _ _ fun pair hpair => ?_
    have hp := hsupport k hk_len pair hpair
    simp only [isCollision, validT, hp.1, hp.2, decide_true, Bool.true_and]
  have hright : ProbComp.eval (collisionGame h validCompressionInput
      (lengthStrengthenedWrapper h validT adversary) n) =
      ProbComp.eval (collisionGame h validCompressionInput
        (lengthStrengthenedWrapper h (fun _ _ => true) adversary) n) := by
    simp only [collisionGame, lengthStrengthenedWrapper, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.bind_bind, PMF.pure_bind]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun k hk => ?_
    have hk_len : k.length = n :=
      BitString.length_of_mem_support_uniformList (BitString.eval_sampleList n ▸ hk)
    refine Probability.PMF.bind_congr_on_support _ _ _ fun pair hpair => ?_
    have hp := hsupport k hk_len pair hpair
    simp only [isCollision, validT, hp.1, hp.2, decide_true, Bool.true_and]
  rw [hleft, ← hright]
  refine succProbability_collisionGame_lengthStrengthenedMD_eq h validT adversary n
    hlen fun m hm => ?_
  have hmle : m.length ≤ T n n := of_decide_eq_true hm
  have hdiv : (m.length + n / 2) / n ≤ (T n n + n / 2) / n := Nat.div_le_div_right (by omega)
  unfold mdLengthBlockCount
  omega

/-- Explicit polynomial `ComputesInTime` overhead bound for
`Cslib.Crypto.lengthStrengthenedWrapper h (fun _ _ => true)`. -/
theorem exists_computesInTime_lengthStrengthenedWrapper {h : List Bool → List Bool → List Bool}
    (hh : ComputableInPolyTime (fun p : List Bool × List Bool => h p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ k x, x.length = 2 * k.length → (h k x).length = k.length) :
    ∃ c₀ d₀ c₁ d₁ : ℕ,
      let Φ : ℕ → ℕ → ℕ := fun n t =>
        2 * (c₀ * (3 * n + 3) ^ d₀ + t) +
          c₁ * (c₀ * (3 * n + 3) ^ d₀ + t + 1) ^ d₁ + 4
      (∀ n, Monotone (Φ n)) ∧
      (∀ T : ℕ → ℕ, PolynomiallyBounded T → PolynomiallyBounded (fun n => Φ n (T n))) ∧
      (∀ (T : ℕ → ℕ → ℕ) (adversary : CollisionFinder),
        ComputesInTime (encProd encBits encBits) T adversary →
        ComputesInTime (encProd encBits encBits) (fun n m => Φ (max n m) (T n m))
          (lengthStrengthenedWrapper h (fun _ _ => true) adversary)) := by
  let post : ℕ × List Bool → List Bool × List Bool → List Bool × List Bool := fun nk pair =>
    if isCollision (lengthStrengthenedMD h) (fun _ _ => true) nk.1 nk.2 pair.1 pair.2 then
      extractChainCollision h nk.2 (List.replicate nk.2.length false)
        (mdLengthBlocks nk.2.length pair.1) (mdLengthBlocks nk.2.length pair.2)
    else ([], [])
  have hMD := computableInPolyTime_lengthStrengthenedMD hh hlen
  have hValid : ComputableInPolyTime
      (fun p : ℕ × List Bool => (fun (_ : ℕ) (_ : List Bool) => true) p.1 p.2)
      (encProd encUnary encBits) encBool := by
    polytime
  have hCol := computableInPolyTime_isCollision (valid := fun _ _ => true) hMD hValid
  have hExt := computableInPolyTime_extractChainCollision hh hlen
  have hBlk := computableInPolyTime_mdLengthBlocks
  have hpost : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × (List Bool × List Bool) => post p.1 p.2)
      (encProd (encProd encUnary encBits) (encProd encBits encBits))
      (encProd encBits encBits) := by
    dsimp only [post]
    polytime
  exact exists_computesInTime_post post hpost

end LengthStrengthenedConcrete

end Cslib.Crypto
