/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.CollisionResistant
public import CslibFrontier.Crypto.Computational.CollisionResistant.GenericAttacks
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF.Bind

/-!
# Concrete security bounds and separations for collision-resistant hashing

Provides resource-indexed `Game.SuccWithin` reduction steps, concrete-to-asymptotic recovery
bridges, explicit single-parameter brute-force and birthday collision lower bounds
([BonehShoup2023], §8.3, pp. 293–295), and an explicit uniform PPT constant-pair structural attack
for keyed collision resistance (`CslibFrontier/Crypto/Computational/CollisionResistant.lean` and
`CslibFrontier/Crypto/Computational/CollisionResistant/GenericAttacks.lean`).

## Cost models and scope

* **Parameterized `Game.SuccWithin` reduction steps and bridges:** Sections 1–2 quantify over
  caller-supplied resource predicates `Within : ℕ → Resource → CollisionFinderFor Param → Prop`.
  `succWithin_collisionGameFor_of_map` and `succWithin_collisionGame_of_extract` are conditional
  concrete transfer steps taking a caller-supplied resource map `mapRes` and admissibility
  assumption `hwithin` rather than self-contained concrete security reductions (`#4088`, `#5285`).
  Subject to `#5285`, predicates omitting finite-control state count, work-tape count,
  transition-table size, or description-size bounds permit per-parameter table-lookup witnesses,
  so computational instantiations must restrict machine/circuit descriptions as well as transition
  steps.
* **Single-parameter brute-force and birthday refutations:**
  `not_succWithin_collisionGame_of_bruteForce`, `not_succWithin_collisionGame_twoPow`, and
  `not_succWithin_collisionGame_of_birthday` lift the explicit keyed `CollisionFinder` attacks from
  `CslibFrontier/Crypto/Computational/CollisionResistant/GenericAttacks.lean` (`= 1` and `≥ 1/2`)
  at any single security parameter `n` under any `(Within, r)` admitting those finders.
  Asymptotic refutations (`not_collisionResistantOn_of_bruteForce`,
  `not_collisionResistantOn_of_birthday`) already reside in `GenericAttacks.lean`, and registered
  query-model bounds (`brute-force-collision-search`, `birthday-collision-finder`) reside in
  `BruteForce.lean` and `Birthday.lean`.

## Main definitions

* `Cslib.Crypto.constPairCollisionFinder`: explicit constant-pair keyed collision finder.
* `Cslib.Crypto.WithinCollisionControl`: finite-control resource predicate
  (`ControlTime.WithinControlProfile`) for parameterized collision finders.

## Main results

* `Cslib.Crypto.succWithin_collisionGameFor_of_map`,
  `Cslib.Crypto.succWithin_collisionGameFor_mono`,
  `Cslib.Crypto.CollisionResistantForOn.of_succWithin`: concrete parameter-map / domain-monotone
  `Game.SuccWithin` transfer steps and asymptotic `CollisionResistantForOn` recovery.
* `Cslib.Crypto.succWithin_collisionGame_of_extract`, `Cslib.Crypto.succWithin_collisionGame_mono`,
  `Cslib.Crypto.CollisionResistantOn.of_succWithin`: concrete deterministic extraction /
  domain-monotone `Game.SuccWithin` transfer steps and asymptotic `CollisionResistantOn` recovery.
* `Cslib.Crypto.not_succWithin_collisionGame_of_bruteForce`,
  `Cslib.Crypto.not_succWithin_collisionGame_twoPow`,
  `Cslib.Crypto.not_succWithin_collisionGame_of_birthday`: single-parameter concrete
  `Game.SuccWithin` impossibility witnesses wrapping the brute-force and birthday finders in
  `GenericAttacks.lean`.
* `Cslib.Crypto.isPPT_constPairCollisionFinder`,
  `Cslib.Crypto.succProbability_collisionGame_constPairCollisionFinder_eq_one`,
  `Cslib.Crypto.not_succWithin_collisionGame_of_constPair`: explicit uniform PPT structural attack
  achieving exact success probability `1` whenever two valid distinct inputs collide across all
  keys of a given length.
* `Cslib.Crypto.collisionResistantForOn_of_controlWithin`: asymptotic `CollisionResistantForOn`
  recovery from negligible finite-control `WithinCollisionControl` bounds.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 8.1–8.3 (pp. 290–295).
* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*][KatzLindell2020], Section 6.1.
-/

public section

namespace Cslib.Crypto

open Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

section ParameterizedConcrete

/-! ### Setup-parameterized `Game.SuccWithin` transfer steps and asymptotic recovery -/

/-- Conditional concrete `Game.SuccWithin` parameter-map and injective-digest transfer step for
`collisionGameFor`: lifts `Game.SuccWithin` from `(setup₁, H₁, valid₁)` to
`(fun m => (setup₁ m).map (f m), H₂, valid₂)` along caller-supplied `mapRes` and `hwithin`
(`#4088`, `#5285`). -/
theorem succWithin_collisionGameFor_of_map
    {Param₁ Param₂ : Type} {Resource₁ Resource₂ : Type*}
    {Digest₁ : Param₁ → Type} {Digest₂ : Param₂ → Type}
    [∀ p₁, DecidableEq (Digest₁ p₁)] [∀ p₂, DecidableEq (Digest₂ p₂)]
    {setup₁ : ℕ → PMF Param₁} (f : ℕ → Param₁ → Param₂)
    {H₁ : (p₁ : Param₁) → List Bool → Digest₁ p₁}
    {H₂ : (p₂ : Param₂) → List Bool → Digest₂ p₂}
    {valid₁ : ℕ → Param₁ → List Bool → Bool}
    {valid₂ : ℕ → Param₂ → List Bool → Bool}
    {Within₁ : ℕ → Resource₁ → CollisionFinderFor Param₁ → Prop}
    {Within₂ : ℕ → Resource₂ → CollisionFinderFor Param₂ → Prop}
    (mapRes : ℕ → Resource₂ → Resource₁) {ε : ℕ → Resource₁ → ℝ≥0}
    (hCR : Game.SuccWithin (collisionGameFor setup₁ H₁ valid₁) Within₁ ε)
    (hwithin : ∀ n r adversary, Within₂ n r adversary →
      Within₁ n (mapRes n r) (fun m p₁ => adversary m (f m p₁)))
    (hinj : ∀ n, ∀ p₁ ∈ (setup₁ n).support, ∀ m₁ m₂,
      valid₂ n (f n p₁) m₁ = true → valid₂ n (f n p₁) m₂ = true →
      H₂ (f n p₁) m₁ = H₂ (f n p₁) m₂ →
      valid₁ n p₁ m₁ = true ∧ valid₁ n p₁ m₂ = true ∧ H₁ p₁ m₁ = H₁ p₁ m₂) :
    Game.SuccWithin (collisionGameFor (fun m => (setup₁ m).map (f m)) H₂ valid₂)
      Within₂ (fun n r => ε n (mapRes n r)) := by
  simpa using Game.SuccWithin.of_reduction hCR
    (fun adversary m p₁ => adversary m (f m p₁)) mapRes (fun _ _ => 1) (fun _ _ => 0) hwithin
    fun n r adversary _ => by
      simpa using succProbability_collisionGameFor_map_le setup₁ f H₁ H₂ valid₁ valid₂
        adversary n (hinj n)

/-- Concrete domain monotonicity for `collisionGameFor`: restricting the valid input predicate from
`valid₂` to `valid₁` preserves any `Game.SuccWithin` bound. -/
theorem succWithin_collisionGameFor_mono {Param : Type} {Resource : Type*} {Digest : Param → Type}
    [∀ d, DecidableEq (Digest d)] {setup : ℕ → PMF Param}
    {H : (d : Param) → List Bool → Digest d}
    {valid₁ valid₂ : ℕ → Param → List Bool → Bool}
    {Within : ℕ → Resource → CollisionFinderFor Param → Prop} {ε : ℕ → Resource → ℝ≥0}
    (hCR : Game.SuccWithin (collisionGameFor setup H valid₂) Within ε)
    (hsub : ∀ n, ∀ d ∈ (setup n).support, ∀ m, valid₁ n d m = true → valid₂ n d m = true) :
    Game.SuccWithin (collisionGameFor setup H valid₁) Within ε := by
  simpa only [PMF.map_id, id_eq] using succWithin_collisionGameFor_of_map (fun _ => id)
    (H₂ := H) (valid₂ := valid₁) (fun _ r => r) hCR (fun _ _ _ h => h)
    fun n d hd m₁ m₂ hv₁ hv₂ hH => ⟨hsub n d hd m₁ hv₁, hsub n d hd m₂ hv₂, hH⟩

/-- Concrete-to-asymptotic recovery for `CollisionResistantForOn` from `Game.SuccWithin` along
any polynomial schedule class `PolyResource` admitting every uniform strict PPT finder with
negligible error. -/
theorem CollisionResistantForOn.of_succWithin {Param : Type} {Resource : Type*}
    {Digest : Param → Type} [∀ d, DecidableEq (Digest d)] {encParam : Param ↪ List Bool}
    {setup : ℕ → PMF Param} {H : (d : Param) → List Bool → Digest d}
    {valid : ℕ → Param → List Bool → Bool}
    {Within : ℕ → Resource → CollisionFinderFor Param → Prop} {ε : ℕ → Resource → ℝ≥0}
    (PolyResource : (ℕ → Resource) → Prop)
    (hCR : Game.SuccWithin (collisionGameFor setup H valid) Within ε)
    (hsched : ∀ adversary : CollisionFinderFor Param,
      IsPPTOn (encProd encUnary encParam) (encProd encBits encBits)
        (fun p => adversary p.1 p.2) →
      ∃ r : ℕ → Resource, PolyResource r ∧ ∀ n, Within n (r n) adversary)
    (hneg : ∀ r : ℕ → Resource, PolyResource r → Negligible (fun n => ε n (r n))) :
    CollisionResistantForOn encParam setup H valid :=
  Game.SuccWithin.indistinguishable_pure_false PolyResource hCR hsched hneg

end ParameterizedConcrete

section WordLevelConcrete

/-! ### Word-level `Game.SuccWithin` transfer steps, recovery, and single-`n` attacks -/

/-- Conditional concrete deterministic extraction transfer step for keyed `collisionGame`: if
`extract` turns every valid `H₁`-collision under an `n`-bit key into a valid `H₂`-collision, then
`Game.SuccWithin` for `H₂` transfers to `H₁` along caller-supplied `mapRes` and `hwithin`
(`#4088`, `#5285`). -/
theorem succWithin_collisionGame_of_extract {Resource₁ Resource₂ : Type*}
    {H₁ H₂ : List Bool → List Bool → List Bool} {valid₁ valid₂ : ℕ → List Bool → Bool}
    {Within₁ : ℕ → Resource₁ → CollisionFinder → Prop}
    {Within₂ : ℕ → Resource₂ → CollisionFinder → Prop}
    (extract : ℕ → List Bool → List Bool → List Bool → List Bool × List Bool)
    (mapRes : ℕ → Resource₂ → Resource₁) {ε : ℕ → Resource₁ → ℝ≥0}
    (hCR : Game.SuccWithin (fun A n => ProbComp.eval (collisionGame H₂ valid₂ A n)) Within₁ ε)
    (hwithin : ∀ n r adversary, Within₂ n r adversary →
      Within₁ n (mapRes n r) fun m k => do
        let pair ← adversary m k
        return extract m k pair.1 pair.2)
    (himp : ∀ n, ∀ k, k.length = n → ∀ m₁ m₂,
      isCollision H₁ valid₁ n k m₁ m₂ = true →
      isCollision H₂ valid₂ n k (extract n k m₁ m₂).1 (extract n k m₁ m₂).2 = true) :
    Game.SuccWithin (fun A n => ProbComp.eval (collisionGame H₁ valid₁ A n))
      Within₂ (fun n r => ε n (mapRes n r)) := by
  simpa using Game.SuccWithin.of_reduction hCR
    (fun adversary m k => do
      let pair ← adversary m k
      return extract m k pair.1 pair.2)
    mapRes (fun _ _ => 1) (fun _ _ => 0) hwithin fun n r adversary _ => by
      simpa using succProbability_collisionGame_le_of_extract extract adversary n (himp n)

/-- Concrete domain monotonicity for word-level `collisionGame`. -/
theorem succWithin_collisionGame_mono {Resource : Type*}
    {H : List Bool → List Bool → List Bool} {valid₁ valid₂ : ℕ → List Bool → Bool}
    {Within : ℕ → Resource → CollisionFinder → Prop} {ε : ℕ → Resource → ℝ≥0}
    (hCR : Game.SuccWithin (fun A n => ProbComp.eval (collisionGame H valid₂ A n)) Within ε)
    (hsub : ∀ n m, valid₁ n m = true → valid₂ n m = true) :
    Game.SuccWithin (fun A n => ProbComp.eval (collisionGame H valid₁ A n)) Within ε :=
  succWithin_collisionGame_of_extract (fun _ _ m₁ m₂ => (m₁, m₂)) (fun _ r => r) hCR
    (fun _ _ _ h => by simpa using h) fun n k _ m₁ m₂ hc => by
      rw [isCollision_eq_true_iff] at hc ⊢
      exact ⟨hsub n m₁ hc.1, hsub n m₂ hc.2.1, hc.2.2⟩

/-- Concrete-to-asymptotic recovery for keyed word-level `CollisionResistantOn` along any
polynomial resource schedule class `PolyResource`. -/
theorem CollisionResistantOn.of_succWithin {Resource : Type*}
    {H : List Bool → List Bool → List Bool} {valid : ℕ → List Bool → Bool}
    {Within : ℕ → Resource → CollisionFinder → Prop} {ε : ℕ → Resource → ℝ≥0}
    (PolyResource : (ℕ → Resource) → Prop)
    (hCR : Game.SuccWithin (fun A n => ProbComp.eval (collisionGame H valid A n)) Within ε)
    (hsched : ∀ adversary : CollisionFinder, IsPPT (encProd encBits encBits) adversary →
      ∃ r : ℕ → Resource, PolyResource r ∧ ∀ n, Within n (r n) adversary)
    (hneg : ∀ r : ℕ → Resource, PolyResource r → Negligible (fun n => ε n (r n))) :
    CollisionResistantOn H valid :=
  CollisionResistantForOn.of_succWithin PolyResource
    (by
      intro n r adversary hw
      simpa only [collisionGameFor_sampleList_eq] using hCR n r adversary hw)
    hsched hneg

/-- Single-parameter brute-force impossibility lifting
`succProbability_bruteForceCollisionFinder` ([BonehShoup2023], §8.3, pp. 293–294): no
`Game.SuccWithin` bound `ε n r < 1` can hold when `(Within, r)` admits
`bruteForceCollisionFinder H msgs` at parameter `n`, `msgs n` has more than `2 ^ ℓ n` distinct
valid messages, and every `n`-bit key maps `msgs n` to `ℓ n`-bit digests. -/
theorem not_succWithin_collisionGame_of_bruteForce {Resource : Type*}
    {H : List Bool → List Bool → List Bool} {valid : ℕ → List Bool → Bool}
    {ℓ : ℕ → ℕ} {msgs : ℕ → List (List Bool)}
    {Within : ℕ → Resource → CollisionFinder → Prop} {ε : ℕ → Resource → ℝ≥0}
    (n : ℕ)
    (hlen : ∀ k, k.length = n → ∀ m ∈ msgs n, (H k m).length = ℓ n)
    (hnd : (msgs n).Nodup) (hlt : 2 ^ ℓ n < (msgs n).length)
    (hvalid : ∀ m ∈ msgs n, valid n m = true)
    (r : Resource)
    (hadmit : Within n r (bruteForceCollisionFinder H msgs))
    (hlt1 : ε n r < 1) :
    ¬ Game.SuccWithin (fun A m => ProbComp.eval (collisionGame H valid A m)) Within ε := by
  intro hCR
  have h1 := succProbability_bruteForceCollisionFinder n hlen hnd hlt hvalid
  have hle := hCR n r (bruteForceCollisionFinder H msgs) hadmit
  rw [h1] at hle
  exact (not_le_of_gt hlt1) hle

/-- Specialization of `not_succWithin_collisionGame_of_bruteForce` to the `2 ^ ℓ n + 1`
zero-padded messages `List.replicate i false` (`0 ≤ i ≤ 2 ^ ℓ n`) under `n`-bit keys. -/
theorem not_succWithin_collisionGame_twoPow {Resource : Type*}
    {H : List Bool → List Bool → List Bool} {ℓ : ℕ → ℕ}
    {Within : ℕ → Resource → CollisionFinder → Prop} {ε : ℕ → Resource → ℝ≥0}
    (n : ℕ)
    (hlen : ∀ k, k.length = n → ∀ i ≤ 2 ^ ℓ n, (H k (List.replicate i false)).length = ℓ n)
    (r : Resource)
    (hadmit : Within n r (bruteForceCollisionFinder H
      fun m => (List.range (2 ^ ℓ m + 1)).map fun i => List.replicate i false))
    (hlt1 : ε n r < 1) :
    ¬ Game.SuccWithin (fun A m => ProbComp.eval (collisionGame H (fun _ _ => true) A m))
        Within ε :=
  not_succWithin_collisionGame_of_bruteForce n
    (fun k hk m hm => by
      simp only [List.mem_map, List.mem_range] at hm
      obtain ⟨i, hi, rfl⟩ := hm
      exact hlen k hk i (Nat.lt_succ_iff.mp hi))
    (List.nodup_range.map fun _ _ h => by simpa using congrArg List.length h)
    (by simp) (fun _ _ => rfl) r hadmit hlt1

/-- Single-parameter birthday impossibility lifting
`half_le_succProbability_birthdayCollisionFinder` ([BonehShoup2023], §8.3, Lemma 8.2, p. 294):
no `Game.SuccWithin` bound `ε n r < 1 / 2` can hold when `(Within, r)` admits
`birthdayCollisionFinder H msgLen (fun m => ⌈2 * √(2 ^ ℓ m)⌉₊ + 1)` at parameter `n`,
`100 * 2 ^ ℓ n ≤ 2 ^ msgLen n`, `valid n` accepts every `msgLen n`-bit input, and `n`-bit keys
map them to `ℓ n`-bit digests. -/
theorem not_succWithin_collisionGame_of_birthday {Resource : Type*}
    {H : List Bool → List Bool → List Bool} {valid : ℕ → List Bool → Bool} {ℓ msgLen : ℕ → ℕ}
    {Within : ℕ → Resource → CollisionFinder → Prop} {ε : ℕ → Resource → ℝ≥0}
    (n : ℕ)
    (hlen : ∀ k, k.length = n → ∀ m, m.length = msgLen n → (H k m).length = ℓ n)
    (hvalid : ∀ m, m.length = msgLen n → valid n m = true)
    (hM : 100 * 2 ^ ℓ n ≤ 2 ^ msgLen n)
    (r : Resource)
    (hadmit : Within n r (birthdayCollisionFinder H msgLen
      fun m => ⌈2 * Real.sqrt ((2 ^ ℓ m : ℕ) : ℝ)⌉₊ + 1))
    (hlthalf : ε n r < 1 / 2) :
    ¬ Game.SuccWithin
        (fun A m => ProbComp.eval (collisionGame H valid A m)) Within ε := by
  intro hCR
  have hhalf := half_le_succProbability_birthdayCollisionFinder n hlen hvalid hM
  have hle := hCR n r (birthdayCollisionFinder H msgLen
    fun m => ⌈2 * Real.sqrt ((2 ^ ℓ m : ℕ) : ℝ)⌉₊ + 1) hadmit
  exact (not_le_of_gt hlthalf) (le_trans hhalf hle)

end WordLevelConcrete

section StructuralAttacks

/-! ### Explicit PPT structural collision attacks -/

/-- Uniform collision finder that outputs a fixed pair `(m₁, m₂)`. -/
@[expose] def constPairCollisionFinder (m₁ m₂ : List Bool) : CollisionFinder :=
  fun _ _ => pure (m₁, m₂)

/-- `constPairCollisionFinder m₁ m₂` is uniform strict PPT. -/
theorem isPPT_constPairCollisionFinder (m₁ m₂ : List Bool) :
    IsPPT (encProd encBits encBits) (constPairCollisionFinder m₁ m₂) := by
  change IsPPTOn (encProd encUnary encBits) (encProd encBits encBits) fun _ => pure (m₁, m₂)
  exact (ComputableInPolyTime.const (m₁, m₂)).isPPTOn

/-- Whenever two distinct valid inputs `m₁ ≠ m₂` collide under every `n`-bit key `k`,
`constPairCollisionFinder m₁ m₂` succeeds in `collisionGame H valid` with probability `1`. -/
theorem succProbability_collisionGame_constPairCollisionFinder_eq_one
    (H : List Bool → List Bool → List Bool) (valid : ℕ → List Bool → Bool)
    {m₁ m₂ : List Bool} (hne : m₁ ≠ m₂) {n : ℕ}
    (hv₁ : valid n m₁ = true) (hv₂ : valid n m₂ = true)
    (hcol : ∀ k : List Bool, k.length = n → H k m₁ = H k m₂) :
    Game.succProbability
      (ProbComp.eval (collisionGame H valid (constPairCollisionFinder m₁ m₂) n)) = 1 := by
  have h1 : (1 : ℝ≥0∞) ≤ ProbComp.eval
      (collisionGame H valid (constPairCollisionFinder m₁ m₂) n) true := by
    simp only [collisionGame, constPairCollisionFinder, ProbComp.eval_bind, ProbComp.eval_pure,
      BitString.eval_sampleList]
    refine PMF.le_bind_apply_on_support _ fun k hk => ?_
    have hc : isCollision H valid n k m₁ m₂ = true := by
      rw [isCollision_eq_true_iff]
      exact ⟨hv₁, hv₂, hne, hcol k (BitString.length_of_mem_support_uniformList hk)⟩
    simp [hc]
  rw [Game.succProbability, le_antisymm (PMF.coe_le_one _ _) h1, ENNReal.toNNReal_one]

/-- Concrete structural impossibility: no `Game.SuccWithin` bound `ε n r < 1` can hold for any
resource class admitting `constPairCollisionFinder m₁ m₂` when `(m₁, m₂)` is a valid collision
under every `n`-bit key. -/
theorem not_succWithin_collisionGame_of_constPair {Resource : Type*}
    {H : List Bool → List Bool → List Bool} {valid : ℕ → List Bool → Bool}
    {Within : ℕ → Resource → CollisionFinder → Prop} {ε : ℕ → Resource → ℝ≥0}
    {m₁ m₂ : List Bool} (hne : m₁ ≠ m₂) {n : ℕ} {r : Resource}
    (hv₁ : valid n m₁ = true) (hv₂ : valid n m₂ = true)
    (hcol : ∀ k : List Bool, k.length = n → H k m₁ = H k m₂)
    (hadmit : Within n r (constPairCollisionFinder m₁ m₂)) (hlt1 : ε n r < 1) :
    ¬ Game.SuccWithin (fun A m => ProbComp.eval (collisionGame H valid A m)) Within ε := by
  intro hCR
  have h1 := succProbability_collisionGame_constPairCollisionFinder_eq_one H valid hne hv₁ hv₂ hcol
  have hle := hCR n r (constPairCollisionFinder m₁ m₂) hadmit
  rw [h1] at hle
  exact (not_le_of_gt hlt1) hle

end StructuralAttacks

/-! ### Finite-control concrete collision resistance and asymptotic recovery -/

/-- A collision finder for parameter type `Param` runs within finite-control profile `B`
(`B.tapes`, `B.states`, `B.profile`) on encoded inputs `encProd encUnary encParam (n, param)`. -/
abbrev WithinCollisionControl {Param : Type} (encParam : Param ↪ List Bool) (n : ℕ)
    (B : ControlTime.ControlProfile) (finder : CollisionFinderFor Param) : Prop :=
  ControlTime.WithinControlProfile (encProd encUnary encParam) (encProd encBits encBits) n B
    fun p => finder p.1 p.2

/-- Recover `CollisionResistantForOn` from finite-control `WithinCollisionControl` bounds whose
error surface is negligible for every polynomially bounded step profile (`#11120`). -/
theorem collisionResistantForOn_of_controlWithin {Param : Type} {Digest : Param → Type}
    [∀ d, DecidableEq (Digest d)] {encParam : Param ↪ List Bool} {setup : ℕ → PMF Param}
    {H : (d : Param) → List Bool → Digest d} {valid : ℕ → Param → List Bool → Bool}
    {ε : ℕ → ControlTime.ControlProfile → ℝ≥0}
    (hCR : Game.SuccWithin (collisionGameFor setup H valid) (WithinCollisionControl encParam) ε)
    (hneg : ∀ b : ControlTime.ControlProfile,
      PolynomiallyBounded b.profile → Negligible fun n => ε n b) :
    CollisionResistantForOn encParam setup H valid := by
  refine CollisionResistantForOn.of_negligible fun finder hF => ?_
  obtain ⟨b, hb, hw⟩ := ControlTime.exists_withinControlProfile_of_isPPTOn hF
  exact negligible_of_le (hneg b hb) fun n => hCR n b finder (hw n)

end Cslib.Crypto
