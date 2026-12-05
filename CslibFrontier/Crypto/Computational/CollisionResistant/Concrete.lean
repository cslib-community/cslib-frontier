/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.CollisionResistant
public import CslibFrontier.Crypto.Computational.CollisionResistant.Birthday
public import CslibFrontier.Crypto.Computational.CollisionResistant.GenericAttacks
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Foundations.Data.BitString.WordsOfLength
import CslibFrontier.Languages.Probabilistic.Repeat
import CslibFrontier.Probability.IID.FunctionCollision
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.PPT

/-!
# Concrete security bounds and separations for collision-resistant hashing

Provides resource-indexed `Game.SuccWithin` reductions, concrete-to-asymptotic recovery bridges,
explicit finite brute-force and birthday collision lower bounds ([BonehShoup2023], §8.3,
pp. 293–295), and query-bounded oracle impossibility witnesses for keyed and oracle-mode
collision resistance (`CslibFrontier/Crypto/Computational/CollisionResistant.lean`,
`CslibFrontier/Crypto/Computational/CollisionResistant/BruteForce.lean`,
`CslibFrontier/Crypto/Computational/CollisionResistant/Birthday.lean`, and
`CslibFrontier/Crypto/Computational/CollisionResistant/GenericAttacks.lean`).

## Cost models and scope

* **Parameterized `Game.SuccWithin` transfers:** Sections 1–2 quantify over caller-supplied
  resource predicates `Within : ℕ → Resource → CollisionFinderFor Param → Prop`. Predicates that
  omit finite-control or description-size bounds permit per-parameter table-lookup witnesses, so
  coherent computational instantiations must restrict machine/circuit descriptions as well as
  transition steps.
* **Word-level brute-force and birthday lower bounds:**
  `not_succWithin_collisionGame_of_bruteForce`, `not_succWithin_collisionGame_twoPow`, and
  `not_succWithin_collisionGame_of_birthday` evaluate the concrete `collisionGame` success
  probability of explicit `CollisionFinder` programs (`1` and `≥ 1/2`) under any `(Within, r)`
  admitting those finders.
* **Oracle-query concrete separations (`Game.WithinQueries`):** `oracleCollisionGame` models an
  oracle-querying finder against deterministic oracle `fun m => pure (H m)` and counts only
  external hash oracle calls (`Game.WithinQueries`), separating `2 ^ ℓ + 1` brute-force search
  (`= 1`) from `⌈2 √|D|⌉ + 1` birthday search (`≥ 1/2`) without claiming machine running times.

## Main definitions

* `Cslib.Crypto.OracleCollisionFinder`, `Cslib.Crypto.oracleCollisionGame`,
  `Cslib.Crypto.birthdayOracleFinder`, `Cslib.Crypto.constPairCollisionFinder`: concrete
  oracle-mode collision experiment and explicit brute-force / birthday / constant-pair finders.

## Main results

* `Cslib.Crypto.succWithin_collisionGameFor_of_map`,
  `Cslib.Crypto.succWithin_collisionGameFor_mono`,
  `Cslib.Crypto.CollisionResistantForOn.of_succWithin`: concrete parameter-map / domain-monotone
  `Game.SuccWithin` transfers and asymptotic `CollisionResistantForOn` recovery.
* `Cslib.Crypto.succWithin_collisionGame_of_extract`, `Cslib.Crypto.succWithin_collisionGame_mono`,
  `Cslib.Crypto.CollisionResistantOn.of_succWithin`: concrete deterministic extraction /
  domain-monotone `Game.SuccWithin` transfers and asymptotic `CollisionResistantOn` recovery.
* `Cslib.Crypto.not_succWithin_collisionGame_of_bruteForce`,
  `Cslib.Crypto.not_succWithin_collisionGame_twoPow`,
  `Cslib.Crypto.not_succWithin_collisionGame_of_birthday`: concrete `Game.SuccWithin` impossibility
  witnesses for brute-force and birthday finders.
* `Cslib.Crypto.succProbability_oracleCollisionGame_bruteForceHashFinder`,
  `Cslib.Crypto.not_succWithin_oracleCollision_withinQueries_bruteForce`,
  `Cslib.Crypto.birthdayOracleFinder_success_ge`,
  `Cslib.Crypto.not_succWithin_oracleCollision_withinQueries_birthday`: concrete
  `Game.WithinQueries` separations for brute force (`2 ^ ℓ + 1` queries) and birthday search
  (`⌈2 √|D|⌉ + 1` queries).
* `Cslib.Crypto.isPPT_constPairCollisionFinder`,
  `Cslib.Crypto.succProbability_collisionGame_constPairCollisionFinder_eq_one`,
  `Cslib.Crypto.not_succWithin_collisionGame_of_constPair`: explicit uniform PPT structural attack
  achieving exact success probability `1` whenever two valid distinct inputs collide across all
  keys.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 8.1–8.3 (pp. 290–295).
* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*][KatzLindell2020], Section 6.1.
-/

@[expose] public section

namespace Cslib.Crypto

open Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

section ParameterizedConcrete

/-! ### Setup-parameterized `Game.SuccWithin` transfers and asymptotic recovery -/

/-- Concrete `Game.SuccWithin` parameter-map and injective-digest transfer for
`collisionGameFor`: pushes concrete collision resistance from `(setup₁, H₁, valid₁)` to
`(fun m => (setup₁ m).map (f m), H₂, valid₂)` along `mapRes`. -/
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
theorem CollisionResistantForOn.of_succWithin {Param Resource : Type} {Digest : Param → Type}
    [∀ d, DecidableEq (Digest d)] {encParam : Param ↪ List Bool}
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

/-! ### Word-level `Game.SuccWithin` transfers, recovery, and birthday/brute-force separations -/

/-- Concrete deterministic extraction transfer for keyed `collisionGame`: if `extract` turns every
valid `H₁`-collision under an `n`-bit key into a valid `H₂`-collision, then `Game.SuccWithin` for
`H₂` transfers to `H₁` along `mapRes`. -/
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
theorem CollisionResistantOn.of_succWithin {Resource : Type}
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

/-- Concrete impossibility for brute force: no `Game.SuccWithin` bound `ε n r < 1` can hold for
any resource predicate admitting `bruteForceCollisionFinder H msgs` when `msgs n` contains more
than `2 ^ ℓ n` distinct valid messages with `ℓ n`-bit digests. -/
theorem not_succWithin_collisionGame_of_bruteForce {Resource : Type*}
    {H : List Bool → List Bool → List Bool} {valid : ℕ → List Bool → Bool}
    {ℓ : ℕ → ℕ} {msgs : ℕ → List (List Bool)}
    {Within : ℕ → Resource → CollisionFinder → Prop} {ε : ℕ → Resource → ℝ≥0}
    (hlen : ∀ k, ∀ m ∈ msgs k.length, (H k m).length = ℓ k.length)
    (hnd : ∀ n, (msgs n).Nodup) (hlt : ∀ n, 2 ^ ℓ n < (msgs n).length)
    (hvalid : ∀ n, ∀ m ∈ msgs n, valid n m = true)
    (n : ℕ) (r : Resource)
    (hadmit : Within n r (bruteForceCollisionFinder H msgs))
    (hlt1 : ε n r < 1) :
    ¬ Game.SuccWithin (fun A m => ProbComp.eval (collisionGame H valid A m)) Within ε := by
  intro hCR
  have h1 := succProbability_bruteForceCollisionFinder hlen hnd hlt hvalid n
  have hle := hCR n r (bruteForceCollisionFinder H msgs) hadmit
  rw [h1] at hle
  exact (not_le_of_gt hlt1) hle

/-- Specialization of `not_succWithin_collisionGame_of_bruteForce` to the canonical `2 ^ ℓ n + 1`
zero-padded messages `List.replicate i false` (`0 ≤ i ≤ 2 ^ ℓ n`). -/
theorem not_succWithin_collisionGame_twoPow {Resource : Type*}
    {H : List Bool → List Bool → List Bool} {ℓ : ℕ → ℕ}
    {Within : ℕ → Resource → CollisionFinder → Prop} {ε : ℕ → Resource → ℝ≥0}
    (hlen : ∀ k m, (H k m).length = ℓ k.length)
    (n : ℕ) (r : Resource)
    (hadmit : Within n r (bruteForceCollisionFinder H
      fun m => (List.range (2 ^ ℓ m + 1)).map fun i => List.replicate i false))
    (hlt1 : ε n r < 1) :
    ¬ Game.SuccWithin (fun A m => ProbComp.eval (collisionGame H (fun _ _ => true) A m))
        Within ε :=
  not_succWithin_collisionGame_of_bruteForce (fun k m _ => hlen k m)
    (fun _ => List.nodup_range.map fun _ _ h => by simpa using congrArg List.length h)
    (fun _ => by simp) (fun _ _ _ => rfl) n r hadmit hlt1

/-- Concrete impossibility for the birthday attack ([BonehShoup2023], §8.3, Lemma 8.2, p. 294):
no `Game.SuccWithin` bound `ε n r < 1 / 2` can hold for any resource predicate admitting
`birthdayCollisionFinder H msgLen (fun m => ⌈2 * Real.sqrt ((2 ^ ℓ m : ℕ) : ℝ)⌉₊ + 1)` when
`100 * 2 ^ ℓ n ≤ 2 ^ msgLen n`. -/
theorem not_succWithin_collisionGame_of_birthday {Resource : Type*}
    {H : List Bool → List Bool → List Bool} {valid : ℕ → List Bool → Bool} {ℓ msgLen : ℕ → ℕ}
    {Within : ℕ → Resource → CollisionFinder → Prop} {ε : ℕ → Resource → ℝ≥0}
    (hlen : ∀ k m, m.length = msgLen k.length → (H k m).length = ℓ k.length)
    (hvalid : ∀ n m, m.length = msgLen n → valid n m = true)
    (hM : ∀ n, 100 * 2 ^ ℓ n ≤ 2 ^ msgLen n)
    (n : ℕ) (r : Resource)
    (hadmit : Within n r (birthdayCollisionFinder H msgLen
      fun m => ⌈2 * Real.sqrt ((2 ^ ℓ m : ℕ) : ℝ)⌉₊ + 1))
    (hlthalf : ε n r < 1 / 2) :
    ¬ Game.SuccWithin (fun A m => ProbComp.eval (collisionGame H valid A m)) Within ε := by
  intro hCR
  have hhalf := half_le_succProbability_birthdayCollisionFinder hlen hvalid hM n
  have hle := hCR n r (birthdayCollisionFinder H msgLen
    fun m => ⌈2 * Real.sqrt ((2 ^ ℓ m : ℕ) : ℝ)⌉₊ + 1) hadmit
  exact (not_le_of_gt hlthalf) (le_trans hhalf hle)

end WordLevelConcrete

section OracleQueriesConcrete

/-! ### Oracle-query `Game.WithinQueries` concrete bounds and separations -/

/-- Oracle-querying collision finder returning an optional pair of colliding messages and their
common digest. -/
abbrev OracleCollisionFinder :=
  ℕ → List Bool → ProbOracleComp (fun _ : List Bool => List Bool)
    (Option (List Bool × List Bool × List Bool))

/-- Oracle collision-finding game against a deterministic hash `H : List Bool → List Bool`: run
`adversary n []` with oracle `fun m => pure (H m)` and test whether the output lies in
`collisionOutputs H`. -/
noncomputable def oracleCollisionGame (H : List Bool → List Bool)
    (adversary : OracleCollisionFinder) (n : ℕ) : Game :=
  open Classical in
  (ProbComp.eval ((adversary n []).run fun m => pure (H m))).map
    fun o => decide (o ∈ collisionOutputs H)

private theorem succProbability_oracleCollisionGame (H : List Bool → List Bool)
    (adversary : OracleCollisionFinder) (n : ℕ) :
    Game.succProbability (oracleCollisionGame H adversary n) =
      ((ProbComp.eval ((adversary n []).run fun m => pure (H m))).toOuterMeasure
        (collisionOutputs H)).toNNReal := by
  classical
  rw [Game.succProbability, oracleCollisionGame]
  congr 1
  rw [← PMF.bind_pure_comp]
  exact PMF.bind_pure_decide_apply_true _ _

/-- **Brute-force query-model witness** ([BonehShoup2023], §8.3, pp. 293–294):
`fun _ _ => bruteForceHashFinder ℓ` satisfies `Game.WithinQueries n (2 ^ ℓ + 1)` and achieves
`oracleCollisionGame H` success probability `1` for every hash `H` mapping `(ℓ + 1)`-bit words to
`ℓ`-bit digests. -/
theorem succProbability_oracleCollisionGame_bruteForceHashFinder
    (H : List Bool → List Bool) {ℓ : ℕ}
    (hlen : ∀ m, m.length = ℓ + 1 → (H m).length = ℓ) (n : ℕ) :
    Game.WithinQueries n (2 ^ ℓ + 1) (fun _ _ => bruteForceHashFinder ℓ) ∧
      Game.succProbability (oracleCollisionGame H (fun _ _ => bruteForceHashFinder ℓ) n) = 1 := by
  refine ⟨isQueryBounded_bruteForceHashFinder ℓ, ?_⟩
  rw [succProbability_oracleCollisionGame, bruteForceHashFinder_success ℓ H hlen,
    ENNReal.toNNReal_one]

/-- **Brute-force `Game.WithinQueries` impossibility**: if `2 ^ ℓ + 1 ≤ q` and `H` maps
`(ℓ + 1)`-bit words to `ℓ`-bit digests, then no `Game.SuccWithin` bound under `Game.WithinQueries`
can satisfy `ε n q < 1`. -/
theorem not_succWithin_oracleCollision_withinQueries_bruteForce
    (H : List Bool → List Bool) {ℓ n q : ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hlen : ∀ m, m.length = ℓ + 1 → (H m).length = ℓ)
    (hq : 2 ^ ℓ + 1 ≤ q) (hlt1 : ε n q < 1) :
    ¬ Game.SuccWithin (oracleCollisionGame H) Game.WithinQueries ε := by
  intro hCR
  obtain ⟨hw, h1⟩ := succProbability_oracleCollisionGame_bruteForceHashFinder H hlen n
  have hle := hCR n q (fun _ _ => bruteForceHashFinder ℓ) (hw.mono hq)
  rw [h1] at hle
  exact (not_le_of_gt hlt1) hle

/-- Birthday oracle finder sampling `s n` uniform `msgLen n`-bit words (`BitString (msgLen n)`)
and querying `H` once per sample (`s n` queries total). -/
noncomputable def birthdayOracleFinder (msgLen s : ℕ → ℕ) : OracleCollisionFinder := fun n _ => do
  let res ← birthdayFinder (fun m : BitString (msgLen n) => ProbOracleComp.query (List.ofFn m))
    (ProbComp.uniform (BitString (msgLen n))) (s n)
  return res.map fun (m₁, m₂, h) => (List.ofFn m₁, List.ofFn m₂, h)

/-- `birthdayOracleFinder msgLen s` makes at most `s n` external oracle queries at parameter `n`. -/
theorem withinQueries_birthdayOracleFinder (msgLen s : ℕ → ℕ) (n : ℕ) :
    Game.WithinQueries n (s n) (birthdayOracleFinder msgLen s) := by
  have h := (isQueryBounded_birthdayFinder
    (spec := fun _ : List Bool => List Bool) (c := 1)
    (digest := fun m : BitString (msgLen n) => ProbOracleComp.query (List.ofFn m))
    (fun _ => ProbOracleComp.IsQueryBounded.query _)
    (ProbComp.uniform (BitString (msgLen n))) (s n)).bind (m := 0) fun res =>
      OracleComp.IsCostBounded.pure
        (res.map fun (m₁, m₂, h) => (List.ofFn m₁, List.ofFn m₂, h)) 0
  rw [Nat.mul_one, Nat.add_zero] at h
  exact h

/-- **Quantitative birthday query-model lower bound** ([BonehShoup2023], §8.3, Lemma 8.2, p. 294):
against a deterministic hash oracle `H` taking values in `D`, `birthdayOracleFinder msgLen s`
uses at most `s n` queries and solves `oracleCollisionGame H` with probability at least
`Real.toNNReal (1 - Real.exp (-s(n)(s(n)-1)/(2|D|)) - C(s(n), 2) / 2^msgLen(n))`. -/
theorem birthdayOracleFinder_success_ge (H : List Bool → List Bool) {msgLen s : ℕ → ℕ}
    {n : ℕ} (D : Finset (List Bool)) (hf : ∀ m : BitString (msgLen n), H (List.ofFn m) ∈ D) :
    Real.toNNReal (1 - Real.exp (-(s n * (s n - 1) / (2 * D.card))) -
      (s n).choose 2 * (2 ^ msgLen n : ℝ)⁻¹) ≤
      Game.succProbability (oracleCollisionGame H (birthdayOracleFinder msgLen s) n) := by
  let f : BitString (msgLen n) → List Bool := fun m => H (List.ofFn m)
  let lift : Option (BitString (msgLen n) × BitString (msgLen n) × List Bool) →
      Option (List Bool × List Bool × List Bool) :=
    Option.map fun (m₁, m₂, h) => (List.ofFn m₁, List.ofFn m₂, h)
  have hbase := birthdayFinder_success (spec := fun _ : List Bool => List Bool)
    (digest := fun m : BitString (msgLen n) => ProbOracleComp.query (List.ofFn m))
    H f (fun _ => rfl) D hf (s n)
  have hcard : (Fintype.card (BitString (msgLen n)) : ℝ) = 2 ^ msgLen n := by simp
  rw [hcard] at hbase
  have hsub : lift ⁻¹' collisionOutputs H ⊇ collisionOutputs f := by
    rintro _ ⟨m₁, m₂, hne, heq, rfl⟩
    exact ⟨List.ofFn m₁, List.ofFn m₂, fun h => hne (List.ofFn_injective h), heq, rfl⟩
  have hreal : (1 - Real.exp (-(s n * (s n - 1) / (2 * D.card))) -
      (s n).choose 2 * (2 ^ msgLen n : ℝ)⁻¹) ≤
      ((ProbComp.eval ((birthdayOracleFinder msgLen s n []).run
        fun m => pure (H m))).toOuterMeasure (collisionOutputs H)).toReal := by
    refine hbase.trans ?_
    simp only [birthdayOracleFinder, ProbOracleComp.run_bind, ProbOracleComp.run_pure,
      ProbComp.eval_bind, ProbComp.eval_pure]
    change _ ≤
      (((ProbComp.eval _).bind (PMF.pure ∘ lift)).toOuterMeasure (collisionOutputs H)).toReal
    rw [PMF.bind_pure_comp, PMF.toOuterMeasure_map_apply]
    exact ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) (MeasureTheory.measure_mono hsub)
  rw [succProbability_oracleCollisionGame]
  have hof : ENNReal.ofReal (1 - Real.exp (-(s n * (s n - 1) / (2 * D.card))) -
      (s n).choose 2 * (2 ^ msgLen n : ℝ)⁻¹) ≤
      (ProbComp.eval ((birthdayOracleFinder msgLen s n []).run
        fun m => pure (H m))).toOuterMeasure (collisionOutputs H) :=
    ENNReal.ofReal_le_of_le_toReal hreal
  simpa [ENNReal.ofReal] using ENNReal.toNNReal_mono (PMF.toOuterMeasure_ne_top _ _) hof

/-- **Birthday `Game.WithinQueries` impossibility** ([BonehShoup2023], §8.3, Lemma 8.2, p. 294):
if `100 * D.card ≤ 2 ^ msgLen`, `∀ m : BitString msgLen, H (List.ofFn m) ∈ D`, and
`⌈2 * Real.sqrt (D.card : ℝ)⌉₊ + 1 ≤ q`, then no `Game.SuccWithin` bound under `Game.WithinQueries`
can satisfy `ε n q < 1 / 2`. -/
theorem not_succWithin_oracleCollision_withinQueries_birthday
    (H : List Bool → List Bool) {msgLen n q : ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (D : Finset (List Bool)) (hf : ∀ m : BitString msgLen, H (List.ofFn m) ∈ D)
    (hM : 100 * D.card ≤ 2 ^ msgLen)
    (hq : ⌈2 * Real.sqrt (D.card : ℝ)⌉₊ + 1 ≤ q) (hlthalf : ε n q < 1 / 2) :
    ¬ Game.SuccWithin (oracleCollisionGame H) Game.WithinQueries ε := by
  intro hCR
  let s : ℕ → ℕ := fun _ => ⌈2 * Real.sqrt (D.card : ℝ)⌉₊ + 1
  have hadmit : Game.WithinQueries n q (birthdayOracleFinder (fun _ => msgLen) s) :=
    (withinQueries_birthdayOracleFinder (fun _ => msgLen) s n).mono hq
  have hbook :=
    birthdayOracleFinder_success_ge H (msgLen := fun _ => msgLen) (s := s) (n := n) D hf
  have h12 : (1 / 2 : ℝ≥0) ≤
      Real.toNNReal (1 - Real.exp (-(s n * (s n - 1) / (2 * D.card))) -
        (s n).choose 2 * (2 ^ msgLen : ℝ)⁻¹) := by
    have hcard : 100 * D.card ≤ Fintype.card (BitString msgLen) := by simpa using hM
    have hr := PMF.half_le_one_sub_exp_neg_sub_choose_of_hundred_mul_le
      (Finset.card_pos.mpr ⟨_, hf (Classical.arbitrary _)⟩) hcard
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
      Nat.cast_ofNat] at hr
    have htwo : ((1 / 2 : ℝ).toNNReal) = (1 / 2 : ℝ≥0) := by
      rw [Real.toNNReal_div (by norm_num)]
      norm_num
    exact htwo ▸ Real.toNNReal_mono hr
  exact (not_le_of_gt hlthalf)
    (h12.trans (hbook.trans (hCR n q (birthdayOracleFinder (fun _ => msgLen) s) hadmit)))

end OracleQueriesConcrete

section StructuralAttacks

/-! ### Explicit PPT structural collision attacks -/

/-- Uniform collision finder that outputs a fixed pair `(m₁, m₂)`. -/
def constPairCollisionFinder (m₁ m₂ : List Bool) : CollisionFinder := fun _ _ => pure (m₁, m₂)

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
    (hcol : ∀ k : List Bool, k.length = n →
      valid n m₁ = true ∧ valid n m₂ = true ∧ H k m₁ = H k m₂) :
    Game.succProbability
      (ProbComp.eval (collisionGame H valid (constPairCollisionFinder m₁ m₂) n)) = 1 := by
  have h1 : (1 : ℝ≥0∞) ≤ ProbComp.eval
      (collisionGame H valid (constPairCollisionFinder m₁ m₂) n) true := by
    simp only [collisionGame, constPairCollisionFinder, ProbComp.eval_bind, ProbComp.eval_pure,
      BitString.eval_sampleList]
    refine PMF.le_bind_apply_on_support _ fun k hk => ?_
    obtain ⟨hv₁, hv₂, heq⟩ := hcol k (BitString.length_of_mem_support_uniformList hk)
    have hc : isCollision H valid n k m₁ m₂ = true := by
      rw [isCollision_eq_true_iff]
      exact ⟨hv₁, hv₂, hne, heq⟩
    simp [hc]
  rw [Game.succProbability, le_antisymm (PMF.coe_le_one _ _) h1, ENNReal.toNNReal_one]

/-- Concrete structural impossibility: no `Game.SuccWithin` bound `ε n r < 1` can hold for any
resource class admitting `constPairCollisionFinder m₁ m₂` when `(m₁, m₂)` is a valid collision
under every `n`-bit key. -/
theorem not_succWithin_collisionGame_of_constPair {Resource : Type*}
    {H : List Bool → List Bool → List Bool} {valid : ℕ → List Bool → Bool}
    {Within : ℕ → Resource → CollisionFinder → Prop} {ε : ℕ → Resource → ℝ≥0}
    {m₁ m₂ : List Bool} (hne : m₁ ≠ m₂) {n : ℕ} {r : Resource}
    (hcol : ∀ k : List Bool, k.length = n →
      valid n m₁ = true ∧ valid n m₂ = true ∧ H k m₁ = H k m₂)
    (hadmit : Within n r (constPairCollisionFinder m₁ m₂)) (hlt1 : ε n r < 1) :
    ¬ Game.SuccWithin (fun A m => ProbComp.eval (collisionGame H valid A m)) Within ε := by
  intro hCR
  have h1 := succProbability_collisionGame_constPairCollisionFinder_eq_one H valid hne hcol
  have hle := hCR n r (constPairCollisionFinder m₁ m₂) hadmit
  rw [h1] at hle
  exact (not_le_of_gt hlt1) hle

end StructuralAttacks

end Cslib.Crypto
